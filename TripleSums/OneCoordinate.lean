/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.HeavyCoordinates

/-!
With one occupied coordinate, successive captures of the sum and its two letters give a cover
or a split. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- When both `firstLetter` and `nextLetter` are determined by the same
coordinate `tripleCoord i ω` up to `s ^ 0.02` candidates, one application of
`insertion_capture_of_unif_subset` covers `(c₁ / 144) * |rest|` elements of `rest` inside
`letters + letters + ballOn F₁ r₁`. -/
private lemma capture_same_coordinate (c₁ c_rel : ℝ) (hc₁ : 0 < c₁) (hcrel : 0 < c_rel) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R₀ rest letters marks : Finset G} {radius : ℕ} {s : ℝ},
        S₀ ≤ s → R₀.Nonempty → rest.Nonempty → rest ⊆ R₀ → (0 : G) ∈ letters →
          1 ≤ radius →
        s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R₀.card : ℝ) →
        (R₀.card : ℝ) ≤ s ^ (2 : ℝ) →
        c_rel * (R₀.card : ℝ) ≤ (rest.card : ℝ) →
        ∀ (i : Fin 3) {pairs : Finset (G × G × G)} (C₁ C₂ : G → Finset G)
          (firstLetter nextLetter nextPoint lastPoint : G × G × G → G),
          (∀ ω ∈ pairs, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest) →
          (c₁ / 36) * (rest.card : ℝ) ^ 3 ≤ (pairs.card : ℝ) →
          (∀ x ∈ rest, C₁ x ⊆ letters ∧ ((C₁ x).card : ℝ) ≤ s ^ (0.02 : ℝ)) →
          (∀ x ∈ rest, C₂ x ⊆ letters ∧ ((C₂ x).card : ℝ) ≤ s ^ (0.02 : ℝ)) →
          (∀ ω ∈ pairs, firstLetter ω ∈ C₁ (tripleCoord i ω) ∧
            nextLetter ω ∈ C₂ (tripleCoord i ω) ∧
            nextPoint ω ∈ rest ∧ lastPoint ω ∈ rest) →
          (∀ ω ∈
            pairs, (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
              lastPoint ω) ∈
            ballOn marks (2 * radius)) →
          (∀ a b c d : G,
            (pairs.filter fun ω =>
              firstLetter ω = a ∧ nextLetter ω = b ∧ nextPoint ω = c ∧
                lastPoint ω = d).card ≤ 12) →
          ∃ (F₁ : Finset G) (r₁ : ℕ) (captured : Finset G),
            marks ⊆ F₁ ∧ radius ≤ r₁ ∧
            ((F₁ \ marks).card : ℝ) ≤ s ^ (0.92 : ℝ) ∧
            (r₁ : ℝ) ≤ s ^ (4 : ℝ) * (radius : ℝ) ∧
            captured ⊆ rest ∧
            (c₁ / 144) * (rest.card : ℝ) ≤ (captured.card : ℝ) ∧
            ∀ x ∈ captured, x ∈ letters + letters + ballOn F₁ r₁ := by
  let C_cap : ℝ := 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (1 / 2 : ℝ)) * 135
  let C_big : ℝ := max (max C_cap (864 / (c₁ * c_rel ^ 2) + 2)) 100
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let U_e : ℝ := max 2 ((Real.log (max C_big 1) + 2004 + 1) / (0.02 : ℝ))
  let L_l : ℝ := (Real.log (C_big + 2) + Real.log (2 / 0.02 + 2) + 4) / (0.02 / 2)
  let S₀ : ℝ := Real.exp (max (max (U_e ^ 5) L_l) 1000) + 2
  refine ⟨S₀, ?_, ?_⟩
  · have := Real.exp_pos (max (max (U_e ^ 5) L_l) 1000)
    dsimp only [S₀]; linarith
  intro G _ _ R₀ rest letters marks radius s hs hR₀ hRne hRsub hV0 hradius
    hR₀_ge hR₀_le hRrel
    i pairs C₁ C₂ firstLetter nextLetter nextPoint lastPoint hWsub hWdens
      hC₁ hC₂ hcz hsumW hfib
  classical
  have hs_exp : Real.exp (max (max (U_e ^ 5) L_l) 1000) ≤ s := by
      dsimp only [S₀] at hs; linarith
  have hs2 : 2 ≤ s := by
    have := Real.exp_pos (max (max (U_e ^ 5) L_l) 1000); dsimp only [S₀] at hs; linarith
  have hs0 : 0 < s := by linarith only [hs2]
  have hs1 : 1 < s := by linarith only [hs2]
  have hCbig_exp : C_big * Real.exp (2004 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ (0.02 : ℝ) :=
    mul_exp_s0_le_rpow (by norm_num)
      ((Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_left _ _))).trans hs_exp)
  have hCbig_log : C_big * (1 + Real.log s) ≤ s ^ (0.02 : ℝ) := by
    have hmax_le : max 10 (Real.exp L_l + 2) ≤ s := by
      refine max_le ?_ ?_
      · have hexp_le : Real.exp 1000 ≤ s := (Real.exp_le_exp.mpr (le_max_right _ _)).trans hs_exp
        have := Real.add_one_le_exp (1000 : ℝ); linarith only [hexp_le, this]
      · have hL : Real.exp L_l ≤ Real.exp (max (max (U_e ^ 5) L_l) 1000) :=
          Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_left _ _))
        dsimp only [S₀] at hs; linarith only [hL, hs]
    exact const_mul_one_add_log_le_rpow hCbig_pos (by norm_num) hmax_le
  have hR_le : (rest.card : ℝ) ≤ s ^ (2 : ℝ) :=
    (by exact_mod_cast Finset.card_le_card hRsub : (rest.card : ℝ) ≤
      (R₀.card : ℝ)).trans hR₀_le
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  have hWne : pairs.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (pairs.card : ℝ) := lt_of_lt_of_le (by positivity) hWdens
    exact_mod_cast hpos)
  -- Prune `(x_i, c₁, c₂)`-fibres below `thresh := (c₁ / 72) * |rest|^2 / s^0.04`.
  let p_map (ω : G × G × G) : G × G × G := (tripleCoord i ω, firstLetter ω, nextLetter ω)
  let P_all : Finset (G × G × G) := pairs.image p_map
  have hPall_le : (P_all.card : ℝ) ≤ (rest.card : ℝ) * s ^ (0.04 : ℝ) := by
    have hsub : P_all ⊆ rest.biUnion fun x => (C₁ x ×ˢ C₂ x).image fun q =>
        (x, q.1, q.2) := by
      intro p hp; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
      have hx : tripleCoord i ω ∈ rest := tripleCoord_mem (hWsub ω hω) i
      exact Finset.mem_biUnion.mpr ⟨tripleCoord i ω, hx, Finset.mem_image.mpr
        ⟨(firstLetter ω, nextLetter ω), Finset.mem_product.mpr ⟨(hcz ω hω).1,
          (hcz ω hω).2.1⟩,
          rfl⟩⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h1R : (P_all.card : ℝ) ≤ ∑ x ∈ rest,
        (((C₁ x ×ˢ C₂ x).image fun q => (x, q.1, q.2)).card : ℝ) := by exact_mod_cast hcard
    refine h1R.trans ?_
    calc ∑ x ∈ rest, (((C₁ x ×ˢ C₂ x).image fun q => (x, q.1, q.2)).card : ℝ)
        ≤ ∑ _x ∈ rest, s ^ (0.04 : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hc : (((C₁ x ×ˢ C₂ x).image fun q => (x, q.1, q.2)).card : ℝ) ≤
              ((C₁ x).card : ℝ) * ((C₂ x).card : ℝ) := by
            exact_mod_cast Finset.card_image_le.trans (by rw [Finset.card_product])
          calc _ ≤ s ^ (0.02 : ℝ) * s ^ (0.02 : ℝ) :=
                hc.trans
                  (mul_le_mul (hC₁ x hx).2 (hC₂ x hx).2 (Nat.cast_nonneg _) (by positivity))
            _ = s ^ (0.04 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      _ = (rest.card : ℝ) * s ^ (0.04 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  let thresh : ℝ := (1 / 2 : ℝ) * (pairs.card : ℝ) / ((rest.card : ℝ) * s ^ (0.04 : ℝ))
  let W_p :=
      pairs.filter fun ω => thresh ≤ ((pairs.filter fun t => p_map t = p_map ω).card : ℝ)
  have hWp_ge : (1 / 2 : ℝ) * (pairs.card : ℝ) ≤ (W_p.card : ℝ) := by
    let W_sm := pairs \ W_p
    have hfib_sm := Finset.card_eq_sum_card_fiberwise (f := p_map) (s := W_sm) (t := P_all)
      (fun ω hω => Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hω).1)
    have hsm_le : (W_sm.card : ℝ) ≤ (1 / 2 : ℝ) * (pairs.card : ℝ) := by
      rw [hfib_sm, Nat.cast_sum]
      calc ∑ q ∈ P_all, ((W_sm.filter fun ω => p_map ω = q).card : ℝ)
          ≤ ∑ _q ∈ P_all, thresh := by
            refine Finset.sum_le_sum fun q _ => ?_
            rcases (W_sm.filter fun ω =>
              p_map ω = q).eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
            · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
            · have hω₀_s := (Finset.mem_filter.mp hω₀).1
              have hω₀_q := (Finset.mem_filter.mp hω₀).2
              have hlt : ((pairs.filter fun t => p_map t = p_map ω₀).card : ℝ) < thresh := by
                by_contra hge; push Not at hge
                exact (Finset.mem_sdiff.mp hω₀_s).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hω₀_s).1, hge⟩)
              have hsub : W_sm.filter (fun ω => p_map ω = q) ⊆
                  pairs.filter fun t => p_map t = p_map ω₀ := fun t ht =>
                Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1,
                  (Finset.mem_filter.mp ht).2.trans hω₀_q.symm⟩
              exact (by exact_mod_cast Finset.card_le_card hsub :
                ((W_sm.filter fun ω => p_map ω = q).card : ℝ) ≤
                  ((pairs.filter fun t => p_map t = p_map ω₀).card : ℝ)).trans hlt.le
        _ = (P_all.card : ℝ) * thresh := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((rest.card : ℝ) * s ^ (0.04 : ℝ)) * thresh :=
            mul_le_mul_of_nonneg_right hPall_le (by positivity)
        _ = (1 / 2 : ℝ) * (pairs.card : ℝ) := by
            dsimp only [thresh]; exact mul_div_cancel₀ _ (by positivity)
    have hsum : (W_p.card : ℝ) + (W_sm.card : ℝ) = (pairs.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)] : W_p.card + W_sm.card =
          pairs.card)
    linarith only [hsum, hsm_le]
  -- Lower bound `thresh ≥ s ^ 3.9` and run `insertion_capture_of_unif_subset` at `K =
  -- ⌈s^0.9⌉`.
  have hthresh_ge : s ^ (3.9 : ℝ) ≤ thresh := by
    have hR_lb : c_rel * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        (rest.card : ℝ) := by
      calc _ = c_rel * (s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) := by
            ring
        _ ≤ c_rel * (R₀.card : ℝ) := mul_le_mul_of_nonneg_left hR₀_ge hcrel.le
        _ ≤ (rest.card : ℝ) := hRrel
    have hR2 : c_rel ^ 2 * s ^ (4 : ℝ) * Real.exp (-2004 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        (rest.card : ℝ) ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hR_lb 2
      calc _ = (c_rel * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (s ^ (2 : ℝ)), ← Real.rpow_mul hs0.le,
              ← Real.exp_nat_mul]; congr 2 <;> norm_num; ring
        _ ≤ (rest.card : ℝ) ^ 2 := hp
    have hfac : (72 / (c₁ * c_rel ^ 2)) * Real.exp (2004 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        s ^ (0.02 : ℝ) := by
      have hC : 72 / (c₁ * c_rel ^ 2) ≤ C_big :=
        (by have hc₁_le : 72 / (c₁ * c_rel ^ 2) ≤ 864 / (c₁ * c_rel ^ 2) :=
              div_le_div_of_nonneg_right (by norm_num) (by positivity)
            linarith only [hc₁_le] : 72 / (c₁ * c_rel ^ 2) ≤ 864 / (c₁ *
              c_rel ^ 2) + 2).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      exact (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le).trans hCbig_exp
    have hexp_c : Real.exp (2004 * (Real.log s) ^ ((3 : ℝ) / 5)) *
        Real.exp (-2004 * (Real.log s) ^ ((3 : ℝ) / 5)) = 1 := by rw [← Real.exp_add]; simp
    have hR2_lb : (72 / c₁) * s ^ (3.94 : ℝ) ≤ (rest.card : ℝ) ^ 2 := by
      have hmax_le : s ^ (3.94 : ℝ) * ((72 / (c₁ * c_rel ^ 2)) *
          Real.exp (2004 * (Real.log s) ^ ((3 : ℝ) / 5))) ≤ s ^ (4 : ℝ) := by
        calc _ ≤ s ^ (3.94 : ℝ) * s ^ (0.02 : ℝ) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = s ^ (3.96 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
          _ ≤ s ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      have hright := mul_le_mul_of_nonneg_right hmax_le
        (by positivity : 0 ≤ c_rel ^ 2 * Real.exp (-2004 * (Real.log s) ^ ((3 : ℝ) / 5)))
      have hlhs : s ^ (3.94 : ℝ) * ((72 / (c₁ * c_rel ^ 2)) *
            Real.exp (2004 * (Real.log s) ^ ((3 : ℝ) / 5))) *
          (c_rel ^ 2 * Real.exp (-2004 * (Real.log s) ^ ((3 : ℝ) / 5))) =
          (72 / c₁) * s ^ (3.94 : ℝ) := by
        have hc2 : c_rel ^ 2 ≠ 0 := (pow_pos hcrel 2).ne'
        calc _ = (72 / (c₁ * c_rel ^ 2) * c_rel ^ 2) *
              (Real.exp (2004 * (Real.log s) ^ ((3 : ℝ) / 5)) *
                Real.exp (-2004 * (Real.log s) ^ ((3 : ℝ) / 5))) * s ^ (3.94 : ℝ) := by ring
          _ = (72 / c₁) * s ^ (3.94 : ℝ) := by rw [hexp_c]; field_simp [hc₁.ne', hc2]
      rw [hlhs] at hright; exact hright.trans (by linarith only [hR2])
    have hW_lb : (1 / 2 : ℝ) * (pairs.card : ℝ) ≥ (c₁ / 72) * (rest.card : ℝ) ^ 3 := by
      linarith only [hWdens]
    have hnum_ge : s ^ (3.9 : ℝ) * ((rest.card : ℝ) * s ^ (0.04 : ℝ)) ≤
        (1 / 2 : ℝ) * (pairs.card : ℝ) := by
      calc s ^ (3.9 : ℝ) * ((rest.card : ℝ) * s ^ (0.04 : ℝ))
          = (c₁ / 72) * ((72 / c₁) * s ^ (3.94 : ℝ)) * (rest.card : ℝ) := by
            rw [mul_comm (rest.card : ℝ), ← mul_assoc, ← Real.rpow_add hs0,
              show (3.9 : ℝ) + 0.04 = 3.94 by norm_num]; field_simp [hc₁.ne']
        _ ≤ (c₁ / 72) * (rest.card : ℝ) ^ 2 * (rest.card : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2_lb (by positivity)) hRpos.le
        _ = (c₁ / 72) * (rest.card : ℝ) ^ 3 := by ring
        _ ≤ (1 / 2 : ℝ) * (pairs.card : ℝ) := hW_lb
    exact (le_div_iff₀ (by positivity)).mpr hnum_ge
  let K : ℕ := Nat.ceil (s ^ (0.9 : ℝ))
  have hK1 : 1 ≤ K := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hs0 _)
  have hK_ge : s ^ (0.9 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * s ^ (0.9 : ℝ) := by
    have hpow' := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs0 (0.9 : ℝ)).le
    have hright : (1 : ℝ) ≤ s ^ (0.9 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    dsimp only [K]; linarith only [hpow', hright]
  let R_a : Fin 4 → Finset G := fun _ => rest
  have hRa_ne : ∀ j : Fin 4, (R_a j).Nonempty := fun _ => hRne
  have hRa_le3 : ∀ j : Fin 4, ((R_a j).card : ℝ) ≤ s ^ (3 : ℝ) := fun _ =>
    hR_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
  let side : Fin 4 → Bool := fun j => decide (2 ≤ j.val)
  let r_d : ↥rest := ⟨hRne.choose, hRne.choose_spec⟩
  let a_map (ω : G × G × G) (j : Fin 4) : ↥(R_a j) :=
    match j with
    | ⟨0, _⟩ => ⟨if h : ω ∈ pairs then tripleCoord (otherCoords i).1 ω else r_d.val, by
        split_ifs with h
        · exact tripleCoord_mem (hWsub ω h) _
        · exact r_d.prop⟩
    | ⟨1, _⟩ => ⟨if h : ω ∈ pairs then tripleCoord (otherCoords i).2 ω else r_d.val, by
        split_ifs with h
        · exact tripleCoord_mem (hWsub ω h) _
        · exact r_d.prop⟩
    | ⟨2, _⟩ => ⟨if h : ω ∈ pairs then nextPoint ω else r_d.val, by
        split_ifs with h
        · exact (hcz ω h).2.2.1
        · exact r_d.prop⟩
    | ⟨3, _⟩ => ⟨if h : ω ∈ pairs then lastPoint ω else r_d.val, by
        split_ifs with h
        · exact (hcz ω h).2.2.2
        · exact r_d.prop⟩
  let z_map (q : G × G × G) : G := q.1 - (q.2.1 + q.2.2)
  have hsum_id : ∀ ω ∈ W_p,
      z_map (p_map ω) -
        ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a_map ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a_map ω j).val)) ∈
        ballOn marks (2 * radius) := by
    intro ω hω
    have hωW : ω ∈ pairs := (Finset.mem_filter.mp hω).1
    have ht : (Finset.univ.filter fun j : Fin 4 => side j = true) = {2, 3} := by
      ext j; fin_cases j <;> decide
    have hf : (Finset.univ.filter fun j : Fin 4 => side j = false) = {0, 1} := by
      ext j; fin_cases j <;> decide
    rw [ht, hf, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [a_map, z_map, p_map, hωW, ↓reduceDIte]
    have halg : tripleCoord i ω - (firstLetter ω + nextLetter ω) -
      ((nextPoint ω + lastPoint ω) -
        (tripleCoord (otherCoords i).1 ω + tripleCoord (otherCoords i).2 ω)) =
        (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
          lastPoint ω) := by
      rw [← tripleCoord_sum_eq i ω]; abel
    rw [halg]; exact hsumW ω hωW
  have hrat : ∀ ω ∈ W_p, ∀ (b : Bool) (J : Finset (Fin 4)), J.Nonempty →
      (∀ j ∈ J, side j = b) →
      ((pairs.filter fun t => p_map t = p_map ω ∧
          ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) /
        ((pairs.filter fun t => p_map t = p_map ω).card : ℝ) ≤
        1 * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R_a j).card : ℝ) := by
    intro ω hω b J hJne hJside
    have hωW : ω ∈ pairs := (Finset.mem_filter.mp hω).1
    have hden_ge : s ^ (3.9 : ℝ) ≤ ((pairs.filter fun t => p_map t = p_map ω).card : ℝ) :=
      hthresh_ge.trans (Finset.mem_filter.mp hω).2
    have hprod_R : ∏ j ∈ J, ((R_a j).card : ℝ) = (rest.card : ℝ) ^ J.card := by simp [R_a]
    rw [one_mul, hprod_R]
    have h12_s : (12 : ℝ) ≤ s ^ (0.02 : ℝ) :=
      (by norm_num : (12 : ℝ) ≤ 100).trans
        ((le_max_right _ _).trans ((le_mul_of_one_le_right hCbig_pos.le
          (Real.one_le_exp (mul_nonneg (by norm_num)
            (Real.rpow_nonneg (Real.log_nonneg hs1.le) _)))).trans hCbig_exp))
    have hRHS_lb : s ^ (-(J.card : ℝ) * 1.1) ≤
        (K : ℝ) ^ J.card / (rest.card : ℝ) ^ J.card := by
      calc s ^ (-(J.card : ℝ) * 1.1)
          = (s ^ (0.9 : ℝ)) ^ J.card / (s ^ (2 : ℝ)) ^ J.card := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
              ← Real.rpow_mul hs0.le, ← Real.rpow_sub hs0]; congr 1; ring
        _ ≤ (K : ℝ) ^ J.card / (rest.card : ℝ) ^ J.card :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hK_ge _)
              (pow_pos hRpos _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le _)
    have hnum_bd : ((pairs.filter fun t => p_map t = p_map ω ∧
        ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) ≤
        12 * (rest.card : ℝ) ^ (2 - J.card) ∧ J.card ≤ 2 := by
      cases b
      · have hJsub : J ⊆ {0, 1} := fun j hj => by
          have := hJside j hj; fin_cases j <;> simp_all [side]
        have hJc : J.card ≤ 2 := (Finset.card_le_card hJsub).trans (by decide)
        refine ⟨?_, hJc⟩
        have h1_pos := Finset.card_pos.mpr hJne
        rcases (show J.card = 1 ∨ J.card = 2 by omega) with hmax_le | hright
        · rw [hmax_le, show 2 - 1 = 1 by rfl, pow_one]
          obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hmax_le
          have hj0 : j₀ = 0 ∨ j₀ = 1 := by
            have := hJsub (Finset.mem_singleton_self j₀); simpa using this
          have hle_R : (pairs.filter fun t => p_map t = p_map ω ∧
              ∀ j : ↥({j₀} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card ≤
                rest.card := by
            rcases hj0 with rfl | rfl
            · refine (Finset.card_le_card ?_).trans
                (card_filter_triple_two_coords_le hWsub i (tripleCoord i ω)
                  (tripleCoord (otherCoords i).1 ω) true)
              intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
              have hv := congrArg Subtype.val (ha ⟨0, Finset.mem_singleton_self 0⟩)
              simp only [a_map, htW, hωW, ↓reduceDIte] at hv
              exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).1, hv⟩
            · refine (Finset.card_le_card ?_).trans
                (card_filter_triple_two_coords_le hWsub i (tripleCoord i ω)
                  (tripleCoord (otherCoords i).2 ω) false)
              intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
              have hv := congrArg Subtype.val (ha ⟨1, Finset.mem_singleton_self 1⟩)
              simp only [a_map, htW, hωW, ↓reduceDIte] at hv
              exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).1, hv⟩
          have hleR : ((pairs.filter fun t => p_map t = p_map ω ∧
              ∀ j : ↥({j₀} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
              (rest.card : ℝ) := by exact_mod_cast hle_R
          linarith only [hleR, hRpos]
        · have hJeq : J = {0, 1} := Finset.eq_of_subset_of_card_le hJsub (by rw [hright]; decide)
          subst hJeq; rw [show ({0, 1} : Finset (Fin 4)).card =
            2 by decide]; simp only [Nat.sub_self, pow_zero, mul_one]
          have hle1 : (pairs.filter fun t => p_map t = p_map ω ∧
              ∀ j : ↥({0, 1} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card ≤ 1 := by
            refine (Finset.card_le_card ?_).trans (card_filter_triple_all_coords_le (W := pairs) i
              (tripleCoord i ω) (tripleCoord (otherCoords i).1 ω)
                (tripleCoord (otherCoords i).2 ω))
            intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
            have hcongr := congrArg Subtype.val (ha ⟨0, by simp⟩)
            have hcongr' := congrArg Subtype.val (ha ⟨1, by simp⟩)
            simp only [a_map, htW, hωW, ↓reduceDIte] at hcongr hcongr'
            exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).1, hcongr, hcongr'⟩
          have hle1R : ((pairs.filter fun t => p_map t = p_map ω ∧
              ∀ j : ↥({0, 1} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
                1 := by
            exact_mod_cast hle1
          linarith only [hle1R]
      · have hJsub : J ⊆ {2, 3} := fun j hj => by
          have := hJside j hj; fin_cases j <;> simp_all [side]
        have hJc : J.card ≤ 2 := (Finset.card_le_card hJsub).trans (by decide)
        refine ⟨?_, hJc⟩
        have h1_pos := Finset.card_pos.mpr hJne
        rcases (show J.card = 1 ∨ J.card = 2 by omega) with hmax_le | hright
        · rw [hmax_le, show 2 - 1 = 1 by rfl, pow_one]
          obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hmax_le
          have hj0 : j₀ = 2 ∨ j₀ = 3 := by
            have := hJsub (Finset.mem_singleton_self j₀); simpa using this
          let fibre := pairs.filter fun t => p_map t = p_map ω ∧
            ∀ j : ↥({j₀} : Finset (Fin 4)), a_map t j.val = a_map ω j.val
          let other_z : G × G × G → G := if j₀ = 2 then lastPoint else nextPoint
          have hfib_z : fibre.card ≤ 12 * rest.card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := other_z) (s := fibre) (t := rest)
              (fun t ht => by
                have htW := (Finset.mem_filter.mp ht).1
                dsimp only [other_z]; split_ifs
                · exact (hcz t htW).2.2.2
                · exact (hcz t htW).2.2.1)]
            calc ∑ z ∈ rest, (fibre.filter fun t => other_z t = z).card
                ≤ ∑ _z ∈ rest, 12 := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  rcases hj0 with rfl | rfl
                  · refine (Finset.card_le_card ?_).trans
                      (hfib (firstLetter ω) (nextLetter ω) (nextPoint ω) z)
                    intro t ht; obtain ⟨htS, hzt⟩ := Finset.mem_filter.mp ht
                    obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp htS
                    have hv := congrArg Subtype.val (ha ⟨2, Finset.mem_singleton_self 2⟩)
                    simp only [a_map, htW, hωW, ↓reduceDIte] at hv
                    exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj (Prod.mk.inj hp).2).1,
                      (Prod.mk.inj (Prod.mk.inj hp).2).2, hv, by simpa [other_z] using hzt⟩
                  · refine (Finset.card_le_card ?_).trans
                      (hfib (firstLetter ω) (nextLetter ω) z (lastPoint ω))
                    intro t ht; obtain ⟨htS, hzt⟩ := Finset.mem_filter.mp ht
                    obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp htS
                    have hv := congrArg Subtype.val (ha ⟨3, Finset.mem_singleton_self 3⟩)
                    simp only [a_map, htW, hωW, ↓reduceDIte] at hv
                    exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj (Prod.mk.inj hp).2).1,
                      (Prod.mk.inj (Prod.mk.inj hp).2).2, by simpa [other_z] using hzt, hv⟩
              _ = 12 * rest.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          exact_mod_cast hfib_z
        · have hJeq : J = {2, 3} := Finset.eq_of_subset_of_card_le hJsub (by rw [hright]; decide)
          subst hJeq; rw [show ({2, 3} : Finset (Fin 4)).card =
            2 by decide]; simp only [Nat.sub_self, pow_zero, mul_one]
          have hle12 : (pairs.filter fun t => p_map t = p_map ω ∧
              ∀ j : ↥({2, 3} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card ≤ 12 :=
                by
            refine (Finset.card_le_card ?_).trans
              (hfib (firstLetter ω) (nextLetter ω) (nextPoint ω) (lastPoint ω))
            intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
            have hright' := congrArg Subtype.val (ha ⟨2, by simp⟩)
            have hthird' := congrArg Subtype.val (ha ⟨3, by simp⟩)
            simp only [a_map, htW, hωW, ↓reduceDIte] at hright' hthird'
            exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj (Prod.mk.inj hp).2).1,
              (Prod.mk.inj (Prod.mk.inj hp).2).2, hright', hthird'⟩
          exact_mod_cast hle12
    have hnum_rpow : 12 * (rest.card : ℝ) ^ (2 - J.card) ≤
        s ^ (0.02 + 2 * (2 - (J.card : ℝ))) := by
      have hpow : (rest.card : ℝ) ^ (2 - J.card) ≤ s ^ (2 * (2 - (J.card : ℝ))) := by
        calc (rest.card : ℝ) ^ (2 - J.card)
            ≤ (s ^ (2 : ℝ)) ^ (2 - J.card) := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le _
          _ = s ^ (2 * ((2 - J.card : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
          _ = s ^ (2 * (2 - (J.card : ℝ))) := by rw [Nat.cast_sub hnum_bd.2]; push_cast; rfl
      calc 12 * (rest.card : ℝ) ^ (2 - J.card)
          ≤ s ^ (0.02 : ℝ) * s ^ (2 * (2 - (J.card : ℝ))) :=
            mul_le_mul h12_s hpow (by positivity) (by positivity)
        _ = s ^ (0.02 + 2 * (2 - (J.card : ℝ))) := (Real.rpow_add hs0 _ _).symm
    have hJc1 : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJne
    calc _ ≤ s ^ (0.02 + 2 * (2 - (J.card : ℝ))) / s ^ (3.9 : ℝ) :=
          div_le_div₀ (by positivity) (hnum_bd.1.trans hnum_rpow)
            (Real.rpow_pos_of_pos hs0 _) hden_ge
      _ = s ^ (0.02 + 2 * (2 - (J.card : ℝ)) - 3.9) := (Real.rpow_sub hs0 _ _).symm
      _ ≤ s ^ (-(J.card : ℝ) * 1.1) :=
          Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hJc1])
      _ ≤ (K : ℝ) ^ J.card / (rest.card : ℝ) ^ J.card := hRHS_lb
  obtain ⟨F', B, hF'sub, hF'dens, _, hBcard, hBcov⟩ :=
    insertion_capture_of_unif_subset (Finset.filter_subset _ _) (by norm_num : (0 : ℝ) < 1 / 2)
      hWp_ge p_map z_map hK1 hRa_ne side a_map
      (neg_ballOn marks _) (C_rat := 1) hsum_id hrat
  have hB_le : (B.card : ℝ) ≤ s ^ (0.92 : ℝ) := by
    have hbig : 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 * 1 / (1 / 2 : ℝ)) *
        (3 + 32 * (4 : ℝ) * Real.log s) ≤ s ^ ((0.92 : ℝ) - 0.9) := by
      have hmax_le : 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 * 1 / (1 / 2 : ℝ)) *
          (3 + 32 * (4 : ℝ) * Real.log s) ≤ C_cap * (1 + Real.log s) := by
        dsimp only [C_cap]
        have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
        have hlogs_le : (3 : ℝ) + 32 * (4 : ℝ) * Real.log s ≤ 135 * (1 +
          Real.log s) := by linarith
        rw [mul_one]
        calc _ ≤
            64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (1 / 2 : ℝ)) * (135 * (1 + Real.log s)) :=
              mul_le_mul_of_nonneg_left hlogs_le (by positivity)
          _ = _ := by ring
      have hC : C_cap ≤ C_big := (le_max_left _ _).trans (le_max_left _ _)
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
      calc _ ≤ C_big * (1 + Real.log s) :=
            hmax_le.trans (mul_le_mul_of_nonneg_right hC (by linarith))
        _ ≤ s ^ (0.02 : ℝ) := hCbig_log
        _ = s ^ ((0.92 : ℝ) - 0.9) := by norm_num
    exact hBcard.trans (capture_basis_le_rpow hs2 (by positivity) (by norm_num) hRa_ne hRa_le3
      hK_le hbig)
  let D := F'.image fun ω => z_map (p_map ω)
  have hD_le : (D.card : ℝ) ≤ s ^ (2.04 : ℝ) := by
    have hsub : D ⊆ P_all.image z_map := fun d hd => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨p_map ω,
        Finset.mem_image_of_mem _ ((Finset.filter_subset _ _) (hF'sub hω)), rfl⟩
    have hcardD_le : (D.card : ℝ) ≤ (P_all.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    calc (D.card : ℝ) ≤ (rest.card : ℝ) * s ^ (0.04 : ℝ) := hcardD_le.trans hPall_le
      _ ≤ s ^ (2 : ℝ) * s ^ (0.04 : ℝ) := mul_le_mul_of_nonneg_right hR_le (by positivity)
      _ = s ^ (2.04 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
  have hDcov : D ⊆ ballOn B B.card +
      ballOn (ballOn marks (2 * radius)) (2 * D.card) := fun d hd => by
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
    exact hBcov ω hω
  obtain ⟨hFsub, hr_le1, hFdiff, hDball⟩ := signedBall_absorb_capture hDcov
  let F₁ := marks ∪ B
  let r₁ := max (2 * radius) (B.card + 2 * D.card * (2 * radius))
  let captured := F'.image (tripleCoord i)
  refine ⟨F₁, r₁, captured, hFsub, by dsimp only [r₁]; omega,
    (by exact_mod_cast hFdiff : ((F₁ \ marks).card : ℝ) ≤ (B.card : ℝ)).trans hB_le, ?_,
    fun x hx => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
      exact tripleCoord_mem (hWsub ω ((Finset.filter_subset _ _) (hF'sub hω))) i,
    ?_, fun x hx => ?_⟩
  · have hrc1 : (1 : ℝ) ≤ (radius : ℝ) := by exact_mod_cast hradius
    have hB_D : (B.card : ℝ) ≤ s ^ (2.04 : ℝ) :=
      hB_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    have hs_ge1 : (1 : ℝ) ≤ s ^ (2.04 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    have hr1_le : (r₁ : ℝ) ≤ 5 * s ^ (2.04 : ℝ) * (radius : ℝ) := by
      dsimp only [r₁]; rw [Nat.cast_max]; refine max_le ?_ ?_
      · push_cast; nlinarith only [hs_ge1, hrc1]
      · have hBr : (B.card : ℝ) ≤ s ^ (2.04 : ℝ) * (radius : ℝ) :=
          hB_D.trans (le_mul_of_one_le_right (by positivity) hrc1)
        have hDr : (D.card : ℝ) * (radius : ℝ) ≤ s ^ (2.04 : ℝ) * (radius : ℝ) :=
          mul_le_mul_of_nonneg_right hD_le (by positivity)
        have hfourth : (2 : ℝ) * (D.card : ℝ) * (2 * (radius : ℝ)) =
            4 * ((D.card : ℝ) * (radius : ℝ)) := by
          ring
        have hfifth : 5 * s ^ (2.04 : ℝ) * (radius : ℝ) =
            s ^ (2.04 : ℝ) * (radius : ℝ) + 4 * (s ^ (2.04 : ℝ) * (radius : ℝ)) := by ring
        push_cast; linarith only [hBr, hDr, hfourth, hfifth]
    have hs_le : (5 : ℝ) * s ^ (2.04 : ℝ) ≤ s ^ (4 : ℝ) := by
      have h5s : (5 : ℝ) ≤ s ^ (0.02 : ℝ) :=
        (by norm_num : (5 : ℝ) ≤ 100).trans
          ((le_max_right _ _).trans ((le_mul_of_one_le_right hCbig_pos.le
            (Real.one_le_exp (mul_nonneg (by norm_num)
              (Real.rpow_nonneg (Real.log_nonneg hs1.le) _)))).trans hCbig_exp))
      calc (5 : ℝ) * s ^ (2.04 : ℝ) ≤ s ^ (0.02 : ℝ) * s ^ (2.04 : ℝ) :=
            mul_le_mul_of_nonneg_right h5s (by positivity)
        _ = s ^ (2.06 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    exact hr1_le.trans (mul_le_mul_of_nonneg_right hs_le (Nat.cast_nonneg _))
  · have hfib_cov : F'.card ≤ captured.card * rest.card ^ 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := tripleCoord i) (s := F') (t := captured)
        (fun ω hω => Finset.mem_image_of_mem _ hω)]
      calc ∑ x ∈ captured, (F'.filter fun ω => tripleCoord i ω = x).card
          ≤ ∑ _x ∈ captured, rest.card ^ 2 := Finset.sum_le_sum fun x _ =>
            card_filter_triple_one_coord_le
              (fun ω hω => hWsub ω ((Finset.filter_subset _ _) (hF'sub hω))) i x
        _ = captured.card * rest.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    have hfib_R : (F'.card : ℝ) ≤ (captured.card : ℝ) * (rest.card : ℝ) ^ 2 := by
      exact_mod_cast hfib_cov
    have hF'_ge : (c₁ / 144) * (rest.card : ℝ) ^ 3 ≤ (F'.card : ℝ) := by
      linarith only [hF'dens, hWdens]
    have hmul : ((c₁ / 144) * (rest.card : ℝ)) * (rest.card : ℝ) ^ 2 ≤
        (captured.card : ℝ) * (rest.card : ℝ) ^ 2 := by linarith only [hF'_ge, hfib_R]
    exact le_of_mul_le_mul_right hmul (pow_pos hRpos 2)
  · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
    have hωW : ω ∈ pairs := (Finset.filter_subset _ _) (hF'sub hω)
    have hmem_x : tripleCoord i ω ∈ rest := tripleCoord_mem (hWsub ω hωW) i
    have herr : tripleCoord i ω - (firstLetter ω + nextLetter ω) ∈ ballOn F₁ r₁ :=
      hDball (Finset.mem_image_of_mem _ hω)
    have hcc : firstLetter ω + nextLetter ω ∈ letters + letters :=
      Finset.add_mem_add ((hC₁ _ hmem_x).1 (hcz ω hωW).1) ((hC₂ _ hmem_x).1 (hcz ω hωW).2.1)
    have heq : tripleCoord i ω =
        (firstLetter ω + nextLetter ω) + (tripleCoord i ω - (firstLetter ω +
          nextLetter ω)) := by abel
    rw [heq]; exact Finset.add_mem_add hcc herr

/-- Capture the second letter after fixing the sum and the first letter. -/
private lemma capture_second_letter {G : Type*} [AddCommGroup G] [DecidableEq G]
    {rest letters marks F₁ F₂ S₀_sum S₁ : Finset G}
    {radius r₁ r₂ : ℕ} {s c₁ α_in α_out δ_c ε_t C_r1 C_r2 C_r3 C_rad : ℝ}
    {i₁ i₂ i₃ : Fin 3} (hi12 : i₁ ≠ i₂) (hi3 : i₃ = thirdCoord i₁ i₂)
    (hs0 : 0 < s) (hs1 : 1 < s) (hc₁ : 0 < c₁) (hα_out : 0 < α_out)
    (hαin_ub : α_in ≤ 1 / 200) (hδc_ub : δ_c ≤ 1 / 200)
    (hεt_def : ε_t = α_out / 40) (hCrad_def : C_rad = C_r1 + C_r2 + C_r3 + 10)
    (h100_s001 : (100 : ℝ) ≤ s ^ (0.01 : ℝ))
    (hRne : rest.Nonempty) (hFcur1 : marks ⊆ F₁) (hF12 : F₁ ⊆ F₂)
    (hr_cur1 : radius ≤ r₁) (hr12 : r₁ ≤ r₂)
    (hR_le : (rest.card : ℝ) ≤ s ^ (2 : ℝ))
    (hF2_Fcur : ((F₂ \ marks).card : ℝ) ≤ 2 * s ^ (0.97 : ℝ))
    (hr2_ub : (r₂ : ℝ) ≤ 2 * s ^ (C_r1 + C_r2) * (radius : ℝ))
    (hS1_le : (S₁.card : ℝ) ≤ s ^ (1 + α_out / 2 + 10 * ε_t))
    {W W₂ : Finset (G × G × G)} (firstLetter nextLetter : G × G × G → G)
    (C₂ : G → Finset G)
    (hC₂_sub : ∀ x ∈ rest, C₂ x ⊆ letters ∧ ((C₂ x).card : ℝ) ≤
      s ^ (α_in + 1.5 * δ_c))
    (hWsub : ∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest)
    (hW₂_sub : W₂ ⊆ W)
    (hW₂_ge : (c₁ / 576) * (rest.card : ℝ) ^ 3 ≤ (W₂.card : ℝ))
    (hW₂_c1 : ∀ ω ∈ W₂, firstLetter ω ∈ letters)
    (hW₂_C2 : ∀ ω ∈ W₂, nextLetter ω ∈ C₂ (tripleCoord i₂ ω))
    (hW₂_s0 : ∀ ω ∈
      W₂, (tripleCoord i₁ ω - firstLetter ω) + (tripleCoord i₂ ω - nextLetter ω) ∈
      S₀_sum + ballOn F₁ r₁)
    (hW₂_s1 : ∀ ω ∈ W₂, tripleCoord i₁ ω - firstLetter ω ∈ S₁ + ballOn F₂ r₂)
    (hrm3 : ∀ {Ω : Finset ((G × G) × G)} {E : Finset (((G × G) × G) × G)},
      Ω.Nonempty → (Ω.card : ℝ) ≤ s ^ (4.05 : ℝ) → E ⊆ Ω ×ˢ rest →
      (c₁ / 576) * s ^ (-(α_in + 1.5 * δ_c)) * (Ω.card : ℝ) * (rest.card : ℝ) ≤
        (E.card : ℝ) →
      (∀ x ∈ rest, ((E.filter fun p => p.2 = x).card : ℝ) ≤
        max 1 (576 / c₁) * (E.card : ℝ) / (rest.card : ℝ)) →
      (∀ p ∈ E, (p.1.1.1 - p.1.2) + p.2 ∈ (S₀_sum + letters) + ballOn F₂ r₂) →
      ∃ (S₂ F_A : Finset G) (r_A : ℕ), F₂ ⊆ F_A ∧ r₂ ≤ r_A ∧
        ((F_A \ F₂).card : ℝ) ≤ s ^ (0.97 : ℝ) ∧
        (r_A : ℝ) ≤ s ^ C_r3 * (r₂ : ℝ) ∧
        (S₂.card : ℝ) ≤ s ^ (1 + α_out / 2 + 10 * ε_t) ∧
        (1 / 4 : ℝ) * (E.card : ℝ) ≤
          ((E.filter fun p => p.1.1.1 - p.1.2 ∈ S₂ + ballOn F_A r_A).card : ℝ)) :
    ∃ (W₃t : Finset (G × G × G)) (S₂ F_A : Finset G) (r_A : ℕ),
      W₃t ⊆ W ∧
      (c₁ / 2304) * (rest.card : ℝ) ^ 3 ≤ (W₃t.card : ℝ) ∧
      marks ⊆ F_A ∧ radius ≤ r_A ∧
      ((F_A \ marks).card : ℝ) ≤ s ^ (0.98 : ℝ) ∧
      (r_A : ℝ) ≤ s ^ C_rad * (radius : ℝ) ∧
      (S₁.card : ℝ) ≤ s ^ (1 + α_out) ∧
      (S₂.card : ℝ) ≤ s ^ (1 + α_out) ∧
      ∀ ω ∈ W₃t, tripleCoord i₁ ω - firstLetter ω ∈ S₁ + ballOn F_A r_A ∧
        tripleCoord i₂ ω - nextLetter ω ∈ S₂ + ballOn F_A r_A := by
  classical
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  let Ω₃ : Finset ((G × G) × G) := ((rest ×ˢ rest) ×ˢ letters).filter fun p =>
      p.2 ∈ C₂ p.1.1
  have hΩ₃_card : (Ω₃.card : ℝ) ≤ (rest.card : ℝ) ^ 2 * s ^ (α_in + 1.5 * δ_c) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Ω₃)
      (t := rest ×ˢ rest) (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    rw [hfib, Nat.cast_sum]
    calc ∑ q ∈ rest ×ˢ rest, ((Ω₃.filter fun p => p.1 = q).card : ℝ)
        ≤ ∑ _q ∈ rest ×ˢ rest, s ^ (α_in + 1.5 * δ_c) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hinj : Set.InjOn Prod.snd ((Ω₃.filter fun p => p.1 = q) : Set ((G × G) × G)) :=
            fun p₁ hfst p₂ hsnd hle_right => Prod.ext ((Finset.mem_filter.mp hfst).2.trans
              (Finset.mem_filter.mp hsnd).2.symm) hle_right
          have him : (Ω₃.filter fun p => p.1 = q).image Prod.snd ⊆ C₂ q.1 := fun c hc => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
            rw [← (Finset.mem_filter.mp hp).2]
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          exact (by
            exact_mod_cast
            (by rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card him) :
            (_ : ℝ) ≤
              ((C₂ q.1).card : ℝ)).trans (hC₂_sub q.1 (Finset.mem_product.mp hq).1).2
      _ = (rest.card : ℝ) ^ 2 * s ^ (α_in + 1.5 * δ_c) := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
  let ι₃ (ω : G × G × G) : ((G × G) × G) × G :=
    (((tripleCoord i₂ ω, tripleCoord i₃ ω), nextLetter ω), tripleCoord i₁ ω)
  have hι₃_inj : Function.Injective ι₃ := fun ω₁ ω₂ h =>
    triple_eq_of_three_coords hi12 (congrArg Prod.snd h) (congrArg (fun x => x.1.1.1) h)
      (hi3 ▸ congrArg (fun x => x.1.1.2) h)
  let E₃ := W₂.image ι₃
  have hE₃_card : E₃.card = W₂.card := Finset.card_image_of_injective _ hι₃_inj
  have hE₃_sub : E₃ ⊆ Ω₃ ×ˢ rest := fun p hp => by
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
    have hm := hWsub ω (hW₂_sub hω)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨tripleCoord_mem hm i₂, tripleCoord_mem hm i₃⟩,
        (hC₂_sub _ (tripleCoord_mem hm i₂)).1 (hW₂_C2 ω hω)⟩,
      hW₂_C2 ω hω⟩, tripleCoord_mem hm i₁⟩
  have hE₃_ne : E₃.Nonempty := Finset.card_pos.mp (by
    rw [hE₃_card]
    have hpos : (0 : ℝ) < (W₂.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (div_pos hc₁ (by norm_num)) (pow_pos hRpos 3)) hW₂_ge
    exact_mod_cast hpos)
  have hΩ₃_ne : Ω₃.Nonempty := by
    obtain ⟨p, hp⟩ := hE₃_ne; exact ⟨p.1, (Finset.mem_product.mp (hE₃_sub hp)).1⟩
  have hΩ₃_le : (Ω₃.card : ℝ) ≤ s ^ (4.05 : ℝ) := by
    calc (Ω₃.card : ℝ) ≤ (s ^ (2 : ℝ)) ^ 2 * s ^ (α_in + 1.5 * δ_c) :=
          hΩ₃_card.trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2)
            (by positivity))
      _ = s ^ (4 + (α_in + 1.5 * δ_c)) := by
          rw [← Real.rpow_natCast (s ^ (2 : ℝ)), ← Real.rpow_mul hs0.le,
            ← Real.rpow_add hs0]; norm_num
      _ ≤ s ^ (4.05 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hαin_ub, hδc_ub])
  have hE₃_dens : (c₁ / 576) * s ^ (-(α_in + 1.5 * δ_c)) * (Ω₃.card : ℝ) *
      (rest.card : ℝ) ≤
      (E₃.card : ℝ) := by
    have hcards_le : s ^ (-(α_in + 1.5 * δ_c)) * (Ω₃.card : ℝ) ≤ (rest.card :
      ℝ) ^ 2 := by
      calc _ ≤
          s ^ (-(α_in + 1.5 * δ_c)) * ((rest.card : ℝ) ^ 2 * s ^ (α_in + 1.5 * δ_c)) :=
            mul_le_mul_of_nonneg_left hΩ₃_card (by positivity)
        _ = (rest.card : ℝ) ^ 2 * (s ^ (-(α_in + 1.5 * δ_c)) * s ^ (α_in + 1.5 * δ_c)) := by
            ring
        _ = (rest.card : ℝ) ^ 2 := by
            rw [← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero, mul_one]
    calc _ =
        (c₁ / 576) * (s ^ (-(α_in + 1.5 * δ_c)) * (Ω₃.card : ℝ)) * (rest.card : ℝ) := by
          ring
      _ ≤ (c₁ / 576) * (rest.card : ℝ) ^ 2 * (rest.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcards_le (by positivity)) hRpos.le
      _ = (c₁ / 576) * (rest.card : ℝ) ^ 3 := by ring
      _ ≤ (E₃.card : ℝ) := by rw [hE₃_card]; exact hW₂_ge
  have hE₃_deg : ∀ x₁ ∈ rest, ((E₃.filter fun p => p.2 = x₁).card : ℝ) ≤
      max 1 (576 / c₁) * (E₃.card : ℝ) / (rest.card : ℝ) := by
    intro x₁ _
    have hfib_le : (E₃.filter fun p => p.2 = x₁).card ≤ rest.card ^ 2 := by
      have hsub : (E₃.filter fun p => p.2 = x₁) ⊆
          (W₂.filter fun ω => tripleCoord i₁ ω = x₁).image ι₃ := by
        intro p hp; obtain ⟨hpE, hpx⟩ := Finset.mem_filter.mp hp
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hpE
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hpx⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
        (card_filter_triple_one_coord_le (fun ω hω => hWsub ω (hW₂_sub hω)) i₁ x₁))
    have hleR : ((E₃.filter fun p => p.2 = x₁).card : ℝ) ≤ (rest.card : ℝ) ^ 2 := by
      exact_mod_cast hfib_le
    have hcardrest_le : (rest.card : ℝ) ^ 2 ≤ (576 / c₁) * (E₃.card :
      ℝ) / (rest.card : ℝ) := by
      rw [le_div_iff₀ hRpos, hE₃_card]
      have hm := mul_le_mul_of_nonneg_left hW₂_ge (by positivity : (0 : ℝ) ≤ 576 / c₁)
      have hc1' : (576 / c₁) * (c₁ / 576) = 1 := by
        rw [div_mul_div_comm, mul_comm (576 : ℝ) c₁, div_self (by positivity)]
      have hs' : (576 / c₁) * ((c₁ / 576) * (rest.card : ℝ) ^ 3) =
          (rest.card : ℝ) ^ 2 * (rest.card : ℝ) := by
        calc _ = ((576 / c₁) * (c₁ / 576)) * (rest.card : ℝ) ^ 3 := by ring
          _ = _ := by rw [hc1', one_mul]; ring
      linarith only [hm, hs']
    exact hleR.trans (hcardrest_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) hRpos.le))
  obtain ⟨S₂, F_A, r_A, hF2A, hr2A, hFAdiff, hrA_poly, hS2_le, hE3_cov⟩ :=
    hrm3 hΩ₃_ne hΩ₃_le hE₃_sub hE₃_dens hE₃_deg (fun p hp => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨z₀, hz₀, e, he, hsum⟩ := Finset.mem_add.mp (hW₂_s0 ω hω)
      refine Finset.mem_add.mpr ⟨z₀ + firstLetter ω,
        Finset.add_mem_add hz₀ (hW₂_c1 ω hω), e,
        ballOn_mono hF12 hr12 he, ?_⟩
      have htripleCoor_eq : (tripleCoord i₁ ω - firstLetter ω) + (tripleCoord i₂ ω -
        nextLetter ω) = z₀ + e :=
          hsum.symm
      calc (z₀ + firstLetter ω) + e = (z₀ + e) + firstLetter ω := by abel
        _ = ((tripleCoord i₁ ω - firstLetter ω) + (tripleCoord i₂ ω - nextLetter ω)) +
          firstLetter ω :=
            by rw [← htripleCoor_eq]
        _ = (tripleCoord i₂ ω - nextLetter ω) + tripleCoord i₁ ω := by abel)
  let W₃ := W₂.filter fun ω => tripleCoord i₂ ω - nextLetter ω ∈ S₂ + ballOn F_A r_A
  refine ⟨W₃, S₂, F_A, r_A, (Finset.filter_subset _ _).trans hW₂_sub, ?_,
    hFcur1.trans (hF12.trans hF2A), by omega, ?_, ?_, ?_, ?_, fun ω hω => ?_⟩
  · have hcard_eq : (E₃.filter fun p => p.1.1.1 - p.1.2 ∈ S₂ + ballOn F_A r_A).card =
      W₃.card := by
      rw [← Finset.card_image_of_injective W₃ hι₃_inj]
      congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_image, E₃, W₃, ι₃]
      constructor
      · rintro ⟨⟨ω, hω, rfl⟩, hcov⟩; exact ⟨ω, ⟨hω, hcov⟩, rfl⟩
      · rintro ⟨ω, ⟨hω, hcov⟩, rfl⟩; exact ⟨⟨ω, hω, rfl⟩, hcov⟩
    rw [hcard_eq, hE₃_card] at hE3_cov
    linarith only [hE3_cov, hW₂_ge]
  · have hsub : F_A \ marks ⊆ (F_A \ F₂) ∪ (F₂ \ marks) := fun x hx => by
      obtain ⟨hA, hc⟩ := Finset.mem_sdiff.mp hx
      by_cases hle_right : x ∈ F₂
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hle_right, hc⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA, hle_right⟩)
    have hcardF_le : ((F_A \ marks).card : ℝ) ≤
        ((F_A \ F₂).card : ℝ) + ((F₂ \ marks).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hs_le : (3 : ℝ) * s ^ (0.97 : ℝ) ≤ s ^ (0.98 : ℝ) := by
      have h3s : (3 : ℝ) ≤ s ^ (0.01 : ℝ) := (by norm_num : (3 : ℝ) ≤ 100).trans h100_s001
      calc _ ≤ s ^ (0.01 : ℝ) * s ^ (0.97 : ℝ) :=
          mul_le_mul_of_nonneg_right h3s (by positivity)
        _ = s ^ (0.98 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    linarith only [hcardF_le, hFAdiff, hF2_Fcur, hs_le]
  · calc (r_A : ℝ) ≤ s ^ C_r3 * (r₂ : ℝ) := hrA_poly
      _ ≤ s ^ C_r3 * (2 * s ^ (C_r1 + C_r2) * (radius : ℝ)) :=
          mul_le_mul_of_nonneg_left hr2_ub (by positivity)
      _ = (2 * (s ^ (C_r1 + C_r2) * s ^ C_r3)) * (radius : ℝ) := by ring
      _ ≤ (s ^ (10 : ℝ) * s ^ (C_r1 + C_r2 + C_r3)) * (radius : ℝ) := by
          rw [← Real.rpow_add hs0]
          have h2s : (2 : ℝ) ≤ s ^ (10 : ℝ) :=
            (by norm_num : (2 : ℝ) ≤ 100).trans
              (h100_s001.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2s (by positivity))
            (Nat.cast_nonneg _)
      _ = s ^ C_rad * (radius : ℝ) := by
          rw [← Real.rpow_add hs0, hCrad_def]; congr 2; ring
  · exact hS1_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le
      (by rw [hεt_def]; linarith only [hα_out]))
  · exact hS2_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le
      (by rw [hεt_def]; linarith only [hα_out]))
  · obtain ⟨hω2, hcov2⟩ := Finset.mem_filter.mp hω
    obtain ⟨s₁, hs₁, e₁, he₁, hsum1⟩ := Finset.mem_add.mp (hW₂_s1 ω hω2)
    exact ⟨Finset.mem_add.mpr ⟨s₁, hs₁, e₁, ballOn_mono hF2A hr2A he₁, hsum1⟩,
      hcov2⟩

/-- Given a `c₁`-dense `W ⊆ rest^3` with `≤ 12`-to-`1` target map into `(letters + letters) ×
rest^2`, either covers `(c₁ / 144) |rest|` elements of `rest` by `letters + letters +
B_{r_A}(F_A)`, or produces distinct coordinates `(i₁, i₂, i₃)`, alphabets `S₁,
  S₂` of size `≤ s
^ (1 + α_out)`, and a `(c₁ / 2304)`-dense subset `W₃ ⊆ W` with `x_{i₁} - c₁ ∈ S₁ +
B_{r_A}(F_A)` and `x_{i₂} - c₂ ∈ S₂ + B_{r_A}(F_A)`. -/
theorem cover_or_split (c₁ c_rel α_out : ℝ)
    (hc₁ : 0 <
      c₁) (hcrel : 0 < c_rel) (hα_out : 0 < α_out) (hα_out_ub : α_out ≤ 1 / 100) :
    ∃ (α_in C_rad S₀ : ℝ), 0 < α_in ∧ α_in ≤ α_out / 2 ∧ 1 ≤ C_rad ∧
      2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R₀ rest letters F₀ marks : Finset G} {r₀ radius M_mark M_rad : ℕ} {θ s : ℝ},
        S₀ ≤ s → R₀.Nonempty → rest.Nonempty → rest ⊆ R₀ → (0 : G) ∈ letters →
        F₀ ⊆ marks → 1 ≤ r₀ → r₀ ≤ radius →
        PackingHalted R₀ F₀ r₀ M_mark M_rad θ →
        s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R₀.card : ℝ) →
        (R₀.card : ℝ) ≤ s ^ (2 : ℝ) →
        c_rel * (R₀.card : ℝ) ≤ (rest.card : ℝ) →
        (letters.card : ℝ) ≤ s ^ (1 + α_in) →
        (marks.card : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
        s * Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (M_mark : ℝ) →
        Real.exp ((Real.log s) ^ 2 / 10) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        ∀ {W : Finset (G × G × G)} (firstLetter nextLetter nextPoint lastPoint :
          G × G × G → G),
          (∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest) →
          c₁ * (rest.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
          (∀ ω ∈ W, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
            nextPoint ω ∈ rest ∧
            lastPoint ω ∈ rest) →
          (∀ ω ∈
            W, (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω +
              nextPoint ω + lastPoint ω) ∈
            ballOn marks (2 * radius)) →
          (∀ a b c d : G,
            (W.filter fun ω =>
              firstLetter ω = a ∧ nextLetter ω = b ∧ nextPoint ω = c ∧
                lastPoint ω = d).card ≤ 12) →
          (∃ (F_A : Finset G) (r_A : ℕ) (captured : Finset G),
            marks ⊆ F_A ∧ radius ≤ r_A ∧
            ((F_A \ marks).card : ℝ) ≤ s ^ (0.98 : ℝ) ∧
            (r_A : ℝ) ≤ s ^ C_rad * (radius : ℝ) ∧
            captured ⊆ rest ∧
            (c₁ / 144) * (rest.card : ℝ) ≤ (captured.card : ℝ) ∧
            ∀ x ∈ captured, x ∈ letters + letters + ballOn F_A r_A) ∨
          (∃ (i₁ i₂ i₃ : Fin 3) (W₃ : Finset (G × G × G)) (S₁ S₂ F_A :
            Finset G) (r_A : ℕ),
            i₁ ≠ i₂ ∧ i₃ = thirdCoord i₁ i₂ ∧
            W₃ ⊆ W ∧ (c₁ / 2304) * (rest.card : ℝ) ^ 3 ≤ (W₃.card : ℝ) ∧
            marks ⊆ F_A ∧ radius ≤ r_A ∧
            ((F_A \ marks).card : ℝ) ≤ s ^ (0.98 : ℝ) ∧
            (r_A : ℝ) ≤ s ^ C_rad * (radius : ℝ) ∧
            (S₁.card : ℝ) ≤ s ^ (1 + α_out) ∧ (S₂.card : ℝ) ≤ s ^ (1 + α_out) ∧
            ∀ ω ∈ W₃,
              tripleCoord i₁ ω - firstLetter ω ∈ S₁ + ballOn F_A r_A ∧
              tripleCoord i₂ ω - nextLetter ω ∈ S₂ + ballOn F_A r_A) := by
  let ε_t : ℝ := α_out / 40
  have hεt : 0 < ε_t := by positivity
  have hεt_ub : ε_t ≤ 1 / 20 := by dsimp only [ε_t]; linarith
  obtain ⟨η₁, C_r1, S_1, hη1_pos, _, hCr1, hS1_2, hrm1⟩ :=
    linear_threshold_rank_min_rpow 4.05 2 c_rel (c₁ / 36) (max 1 (36 / c₁)) ε_t
      (by norm_num) (by norm_num) hcrel (by positivity) (le_max_left _ _) hεt hεt_ub
  obtain ⟨η₂, C_r2, S_2, hη2_pos, _, hCr2, hS2_2, hrm2⟩ :=
    linear_threshold_rank_min_rpow 4.05 (1 +
      α_out / 2) c_rel (c₁ / 144) (max 1 (144 / c₁)) ε_t
      (by norm_num) (by linarith) hcrel (by positivity) (le_max_left _ _) hεt hεt_ub
  obtain ⟨η₃, C_r3, S_3, hη3_pos, _, hCr3, hS3_2, hrm3⟩ :=
    linear_threshold_rank_min_rpow 4.05 (1 +
      α_out / 2) c_rel (c₁ / 576) (max 1 (576 / c₁)) ε_t
      (by norm_num) (by linarith) hcrel (by positivity) (le_max_left _ _) hεt hεt_ub
  let η_min : ℝ := min η₁ (min η₂ (min η₃ (min (α_out / 4) (1 / 200))))
  have hηmin_pos : 0 < η_min :=
    lt_min hη1_pos (lt_min hη2_pos (lt_min hη3_pos (lt_min (by positivity) (by norm_num))))
  let α_in : ℝ := η_min / 5
  let δ_c : ℝ := η_min / 5
  have hαin_pos : 0 < α_in := by positivity
  have hδc_pos : 0 < δ_c := by positivity
  have hδc_ub : δ_c ≤ 1 / 200 := by
    have : η_min ≤ 1 / 200 :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    dsimp only [δ_c]; linarith
  have hαin_half : α_in ≤ α_out / 2 := by
    have : η_min ≤ α_out / 4 :=
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp only [α_in]; linarith
  obtain ⟨S_hc, hShc_2, hhc⟩ :=
      heavy_coordinates c₁ c_rel δ_c hc₁ hcrel hδc_pos hδc_ub
  obtain ⟨S_sc, hSsc_2, hsc⟩ := capture_same_coordinate c₁ c_rel hc₁ hcrel
  let C_rad : ℝ := C_r1 + C_r2 + C_r3 + 10
  have hCrad_1 : 1 ≤ C_rad := by dsimp only [C_rad]; linarith
  let U_m : ℝ := max 2 ((Real.log 100 + 20 + 1) / (0.01 : ℝ))
  let L_rad : ℝ := max (100 * C_rad + 1000) (U_m ^ 5)
  let S₀ : ℝ := max (max S_hc S_sc) (max (max S_1 (max S_2 S_3)) (Real.exp L_rad))
  have hS₀_2 : 2 ≤ S₀ := hShc_2.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨α_in, C_rad, S₀, hαin_pos, hαin_half, hCrad_1, hS₀_2, ?_⟩
  intro G _ _ R₀ rest letters F₀ marks r₀ radius M_mark M_rad θ s
    hs hR₀ hRne hRsub hV0 hF0cur hr₀ hr0c hPack hR₀_ge hR₀_le hRrel hVle hFcur_le hFcur_bud
    hMmark hMrad hθ W firstLetter nextLetter nextPoint lastPoint hWsub hWdens hcz hsumW hfib
  classical
  have hs_hc : S_hc ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have hs_sc : S_sc ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have hs_1 : S_1 ≤ s :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hs
  have hs_2 : S_2 ≤ s :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_max_left _ _).trans (le_max_right _ _))).trans hs
  have hs_3 : S_3 ≤ s :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_left _ _).trans (le_max_right _ _))).trans hs
  have hs_L : Real.exp L_rad ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hs2 : 2 ≤ s := hS₀_2.trans hs
  have hs0 : 0 < s := by linarith only [hs2]
  have hs1 : 1 < s := by linarith only [hs2]
  have hlogs_ge : L_rad ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs_L; rwa [Real.log_exp] at this
  have hlogs_C : 100 * C_rad + 1000 ≤ Real.log s := (le_max_left _ _).trans hlogs_ge
  have h100_exp : (100 : ℝ) * Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      s ^ (0.01 : ℝ) := by
    have hU : Real.exp (U_m ^ 5) ≤ s := (Real.exp_le_exp.mpr (le_max_right _ _)).trans hs_L
    have h := mul_exp_s0_le_rpow (C := 100) (c := 20) (α := 0.01)
      (by norm_num) (by simpa [U_m] using hU)
    exact h
  have h100_s001 : (100 : ℝ) ≤ s ^ (0.01 : ℝ) :=
    (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by
      have : 0 ≤ (Real.log s) ^ ((3 : ℝ) / 5) :=
          Real.rpow_nonneg (by linarith only [hlogs_C, hCrad_1]) _
      positivity))).trans h100_exp
  -- Extract `(i₁, i₂)`, `pairs`, `C₁`, `C₂`.
  obtain ⟨i₁, i₂, pairs, C₁, C₂, hWp_sub, hWp_ge, hC₁, hC₂, hWp_mem⟩ :=
    hhc hs_hc hαin_pos le_rfl hR₀ hRne hRsub hV0 hF0cur hr₀ hr0c hPack hR₀_ge hR₀_le hRrel
      hVle
      hFcur_le hFcur_bud hMmark hMrad hθ firstLetter nextLetter nextPoint lastPoint
        hWsub hWdens hcz hsumW hfib
  have hC_rpow_bd : ∀ C : G → Finset G,
      (∀ x ∈ rest, C x ⊆ letters ∧ (C x).card ≤ Nat.floor (s ^ (α_in + 1.5 * δ_c))) →
      ∀ x ∈ rest, ((C x).card : ℝ) ≤ s ^ (α_in + 1.5 * δ_c) := fun C hC x hx =>
    (by exact_mod_cast (hC x hx).2 : ((C x).card : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  by_cases hi12 : i₁ = i₂
  · -- Branch `i₁ = i₂`: direct cover via `capture_same_coordinate`.
    left; subst hi12
    have hαin_ub : α_in ≤ 1 / 200 := hδc_ub
    have hα_le : α_in + 1.5 * δ_c ≤ 0.02 := by linarith only [hαin_ub, hδc_ub]
    obtain ⟨F₁, r₁, captured, hFsub, hr_le, hFdiff, hr_ub, hRcov_sub, hRcov_ge, hRcov⟩ :=
      hsc hs_sc hR₀ hRne hRsub hV0 (hr₀.trans hr0c) hR₀_ge hR₀_le hRrel i₁ C₁ C₂
        firstLetter nextLetter nextPoint lastPoint
        (fun ω hω => hWsub ω (hWp_sub hω)) hWp_ge
        (fun x hx => ⟨(hC₁ x hx).1,
          (hC_rpow_bd C₁ hC₁ x hx).trans (Real.rpow_le_rpow_of_exponent_le hs1.le hα_le)⟩)
        (fun x hx => ⟨(hC₂ x hx).1,
          (hC_rpow_bd C₂ hC₂ x hx).trans (Real.rpow_le_rpow_of_exponent_le hs1.le hα_le)⟩)
        (fun ω hω => ⟨(hWp_mem ω hω).1, (hWp_mem ω hω).2,
          (hcz ω (hWp_sub hω)).2.2.1, (hcz ω (hWp_sub hω)).2.2.2⟩)
        (fun ω hω => hsumW ω (hWp_sub hω))
        (fun a b c d => (Finset.card_le_card (Finset.filter_subset_filter _ hWp_sub)).trans
          (hfib a b c d))
    refine ⟨F₁, r₁, captured, hFsub, hr_le,
      hFdiff.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)),
      hr_ub.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hs1.le (by dsimp only [C_rad]; linarith))
        (Nat.cast_nonneg _)),
      hRcov_sub, hRcov_ge, hRcov⟩
  · -- Branch `i₁ ≠ i₂`: three calls to `linear_threshold_rank_min_rpow`.
    right
    let i₃ : Fin 3 := thirdCoord i₁ i₂
    have hR_le : (rest.card : ℝ) ≤ s ^ (2 : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hRsub : (rest.card : ℝ) ≤
        (R₀.card : ℝ)).trans hR₀_le
    have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
    -- Helper to transfer `PackingHalted` to any intermediate `(F_mid, r_mid)` within budget.
    have htransfer : ∀ (F_mid : Finset G) (r_mid : ℕ), marks ⊆ F_mid → 1 ≤ r_mid →
        ((F_mid \ marks).card : ℝ) ≤ 2 * s ^ (0.97 : ℝ) →
        (r_mid : ℝ) ≤ 2 * s ^ (C_r1 + C_r2) * (radius : ℝ) →
        ∃ M_m M_r : ℕ, PackingHalted R₀ F_mid r_mid M_m M_r θ ∧
          s ^ (0.97 : ℝ) ≤ (M_m : ℝ) ∧ Real.exp ((Real.log s) ^ 2 / 100) ≤ (M_r : ℝ) ∧
          (F_mid.card : ℝ) ≤ s ^ (2 : ℝ) := by
      intro F_mid r_mid hFcm hr_mid hFm_diff hrm_ub
      let M_m : ℕ := M_mark - (F_mid \ F₀).card
      let M_r : ℕ := Nat.ceil (Real.exp ((Real.log s) ^ 2 / 100))
      have hFm0 : ((F_mid \ F₀).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) := by
        have hsub : F_mid \ F₀ ⊆ (marks \ F₀) ∪ (F_mid \ marks) := fun x hx => by
          obtain ⟨hleft, hzero⟩ := Finset.mem_sdiff.mp hx
          by_cases hc : x ∈ marks
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hzero⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hleft, hc⟩)
        have hleft : ((F_mid \ F₀).card : ℝ) ≤
            ((marks \ F₀).card : ℝ) + ((F_mid \ marks).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2s : 8 * s ^ (0.97 : ℝ) ≤ s * Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
            by
          have hexp_c : Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) *
              Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) = 1 := by rw [← Real.exp_add]; simp
          have hexplog_le : 8 * Real.exp (20 * (Real.log s) ^ ((3 :
            ℝ) / 5)) ≤ s ^ (0.03 : ℝ) := by
            have hle : 8 * Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
                100 * Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
            exact (hle.trans h100_exp).trans
              (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
          have hm1 : 8 * s ^ (0.97 : ℝ) * Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s :=
              by
            calc _ = (8 * Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5))) * s ^ (0.97 : ℝ) := by
                  ring
              _ ≤ s ^ (0.03 : ℝ) * s ^ (0.97 : ℝ) :=
                  mul_le_mul_of_nonneg_right hexplog_le (by positivity)
              _ = s := by rw [← Real.rpow_add hs0]; norm_num
          have hm2 := mul_le_mul_of_nonneg_right hm1
            (Real.exp_pos (-20 * (Real.log s) ^ ((3 : ℝ) / 5))).le
          rw [mul_assoc, hexp_c, mul_one] at hm2; exact hm2
        linarith only [hleft, hFcur_bud, hFm_diff, h2s, hMmark]
      have hFm0_nat : (F_mid \ F₀).card ≤ M_mark := by
        have hle : ((F_mid \ F₀).card : ℝ) ≤ (M_mark : ℝ) := by
          linarith only [hFm0, Nat.cast_nonneg (α := ℝ) M_mark]
        exact_mod_cast hle
      have hMm_ge : s ^ (0.97 : ℝ) ≤ (M_m : ℝ) := by
        have hsub : (M_m : ℝ) = (M_mark : ℝ) - ((F_mid \ F₀).card : ℝ) := by
          dsimp only [M_m]; rw [Nat.cast_sub hFm0_nat]
        have h2s : 2 * s ^ (0.97 : ℝ) ≤ s * Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
            by
          have hexp_c : Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) *
              Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) = 1 := by rw [← Real.exp_add]; simp
          have hexplog_le' : 2 * Real.exp (20 * (Real.log s) ^ ((3 :
            ℝ) / 5)) ≤ s ^ (0.03 : ℝ) :=
            ((mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤
              100) (Real.exp_pos _).le).trans
              h100_exp).trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
          have hm1 : 2 * s ^ (0.97 : ℝ) * Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s :=
              by
            calc _ = (2 * Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5))) * s ^ (0.97 : ℝ) := by
                  ring
              _ ≤ s ^ (0.03 : ℝ) * s ^ (0.97 : ℝ) :=
                  mul_le_mul_of_nonneg_right hexplog_le' (by positivity)
              _ = s := by rw [← Real.rpow_add hs0]; norm_num
          have hm2 := mul_le_mul_of_nonneg_right hm1
            (Real.exp_pos (-20 * (Real.log s) ^ ((3 : ℝ) / 5))).le
          rw [mul_assoc, hexp_c, mul_one] at hm2; exact hm2
        linarith only [hsub, hFm0, h2s, hMmark]
      have hMr_prod : M_r * r_mid ≤ M_rad * r₀ := by
        have hMr_le : (M_r : ℝ) ≤ 2 * Real.exp ((Real.log s) ^ 2 / 100) := by
          have hleft := Nat.ceil_lt_add_one (Real.exp_pos ((Real.log s) ^ 2 / 100)).le
          have hexplog_one : (1 : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 100) :=
              Real.one_le_exp (by positivity)
          dsimp only [M_r]; linarith only [hleft, hexplog_one]
        have h4s : 4 * s ^ (C_r1 + C_r2) ≤ Real.exp ((Real.log s) ^ 2 / 20) := by
          have hconst_le : (4 : ℝ) ≤ s ^ (1 : ℝ) :=
            (by norm_num : (4 : ℝ) ≤ 100).trans
              (h100_s001.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
          calc 4 * s ^ (C_r1 + C_r2) ≤ s ^ (1 : ℝ) * s ^ (C_r1 + C_r2) :=
                mul_le_mul_of_nonneg_right hconst_le (by positivity)
            _ = Real.exp (Real.log s * (1 + (C_r1 + C_r2))) := by
                rw [← Real.rpow_add hs0, Real.rpow_def_of_pos hs0]
            _ ≤ Real.exp ((Real.log s) ^ 2 / 20) := Real.exp_le_exp.mpr (by
                have hle : 1 + (C_r1 + C_r2) ≤ C_rad := by dsimp only [C_rad]; linarith
                nlinarith only [hlogs_C, hle, hCrad_1])
        have hprodR : ((M_r * r_mid : ℕ) : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) := by
          rw [Nat.cast_mul]
          calc (M_r : ℝ) * (r_mid : ℝ)
              ≤ (2 * Real.exp ((Real.log s) ^ 2 / 100)) *
                (2 * s ^ (C_r1 + C_r2) * (radius : ℝ)) :=
                mul_le_mul hMr_le hrm_ub (Nat.cast_nonneg _) (by positivity)
            _ = Real.exp ((Real.log s) ^ 2 / 100) * (4 * s ^ (C_r1 + C_r2)) * (radius : ℝ) := by
                ring
            _ ≤ Real.exp ((Real.log s) ^ 2 / 100) * Real.exp ((Real.log s) ^ 2 / 20) *
                (radius : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h4s (Real.exp_pos _).le) (Nat.cast_nonneg _)
            _ ≤ Real.exp ((Real.log s) ^ 2 / 10) * (radius : ℝ) := by
                rw [← Real.exp_add]
                exact mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (by have : 0 ≤ (Real.log s) ^ 2 := sq_nonneg _; linarith))
                  (Nat.cast_nonneg _)
            _ ≤ ((M_rad * r₀ : ℕ) : ℝ) := hMrad
        exact_mod_cast hprodR
      have hFm_card : (F_mid.card : ℝ) ≤ s ^ (2 : ℝ) := by
        have hleft : (F_mid.card : ℝ) = (marks.card : ℝ) + ((F_mid \ marks).card : ℝ) := by
          exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hFcm] : F_mid.card = marks.card + (F_mid \ marks).card)
        have hs_le : 2 * s ^ (0.97 : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) := by
          have hconst_le : (4 : ℝ) ≤ s ^ (1.03 : ℝ) :=
            (by norm_num : (4 : ℝ) ≤ 100).trans
              (h100_s001.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
          have hm : 4 * s ^ (0.97 : ℝ) ≤ s ^ (2 : ℝ) := by
            calc _ ≤ s ^ (1.03 : ℝ) * s ^ (0.97 : ℝ) :=
                mul_le_mul_of_nonneg_right hconst_le (by positivity)
              _ = s ^ (2 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
          linarith only [hm]
        linarith only [hleft, hFcur_le, hFm_diff, hs_le]
      exact ⟨M_m, M_r, packingHalted_mono hPack
        (by dsimp only [M_m]; omega) hMr_prod le_rfl, hMm_ge, Nat.le_ceil _, hFm_card⟩
    -- Call 1: cover `(x_{i₁} - c₁) + (x_{i₂} - c₂)` by `S₀_sum + B_{r₁}(F₁)`.
    have hαin_ub : α_in ≤ 1 / 200 := hδc_ub
    have captureSum :
        ∃ (S₀_sum F₁ : Finset G) (r₁ : ℕ),
          marks ⊆ F₁ ∧ 2 * radius ≤ r₁ ∧
          ((F₁ \ marks).card : ℝ) ≤ s ^ (0.97 : ℝ) ∧
          (r₁ : ℝ) ≤ s ^ C_r1 * ((2 * radius : ℕ) : ℝ) ∧
          (S₀_sum.card : ℝ) ≤ s ^ (2 + 10 * ε_t) ∧
          (c₁ / 144) * (rest.card : ℝ) ^ 3 ≤
            ((pairs.filter fun ω =>
              (tripleCoord i₁ ω - firstLetter ω) + (tripleCoord i₂ ω - nextLetter ω) ∈
                S₀_sum + ballOn F₁ r₁).card : ℝ) := by
      obtain ⟨M_m0, M_r0, hPack0, hMm0, hMr0, hFc0⟩ :=
        htransfer marks (2 * radius) Subset.rfl (by omega)
          (by rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]; positivity)
          (by push_cast; have : (1 : ℝ) ≤ s ^ (C_r1 + C_r2) :=
            Real.one_le_rpow hs1.le (by linarith)
              nlinarith only [this, Nat.cast_nonneg (α := ℝ) radius])
      let Ω₁ : Finset ((G × G) × (G × G)) :=
        ((rest ×ˢ rest) ×ˢ (letters ×ˢ letters)).filter fun p =>
          p.2.1 ∈ C₁ p.1.1 ∧ p.2.2 ∈ C₂ p.1.2
      have hΩ₁_card : (Ω₁.card : ℝ) ≤ (rest.card : ℝ) ^ 2 * s ^ (2 * α_in +
        3 * δ_c) :=
          by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Ω₁)
          (t := rest ×ˢ rest) (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        rw [hfib, Nat.cast_sum]
        calc ∑ q ∈ rest ×ˢ rest, ((Ω₁.filter fun p => p.1 = q).card : ℝ)
            ≤ ∑ _q ∈ rest ×ˢ rest, s ^ (2 * α_in + 3 * δ_c) := by
              refine Finset.sum_le_sum fun q hq => ?_
              obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
              have hinj : Set.InjOn Prod.snd
                  ((Ω₁.filter fun p => p.1 = q) : Set ((G × G) × (G × G))) :=
                fun p₁ hfst p₂ hsnd hexplog_le' => Prod.ext ((Finset.mem_filter.mp hfst).2.trans
                  (Finset.mem_filter.mp hsnd).2.symm) hexplog_le'
              have him : (Ω₁.filter fun p => p.1 = q).image Prod.snd ⊆
                C₁ q.1 ×ˢ C₂ q.2 :=
                  by
                intro r hr; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
                obtain ⟨hpΩ, hpq⟩ := Finset.mem_filter.mp hp
                rw [← hpq]; exact Finset.mem_product.mpr (Finset.mem_filter.mp hpΩ).2
              have hc : ((Ω₁.filter fun p => p.1 = q).card : ℝ) ≤
                  ((C₁ q.1).card : ℝ) * ((C₂ q.2).card : ℝ) := by
                exact_mod_cast (by rw [← Finset.card_image_of_injOn hinj]
                                   exact (Finset.card_le_card him).trans
                                     (by rw [Finset.card_product]))
              calc _ ≤ s ^ (α_in + 1.5 * δ_c) * s ^ (α_in + 1.5 * δ_c) :=
                    hc.trans
                      (mul_le_mul (hC_rpow_bd C₁ hC₁ q.1 hq1) (hC_rpow_bd C₂ hC₂ q.2 hq2)
                      (Nat.cast_nonneg _) (by positivity))
                _ = s ^ (2 * α_in + 3 * δ_c) := by rw [← Real.rpow_add hs0]; congr 1; ring
          _ = (rest.card : ℝ) ^ 2 * s ^ (2 * α_in + 3 * δ_c) := by
              rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
      let ι₁ (ω : G × G × G) : ((G × G) × (G × G)) × G :=
        (((tripleCoord i₁ ω, tripleCoord i₂ ω), (firstLetter ω, nextLetter ω)),
          tripleCoord i₃ ω)
      have hι₁_inj : Function.Injective ι₁ := fun ω₁ ω₂ h =>
        triple_eq_of_three_coords hi12 (congrArg (fun x => x.1.1.1) h)
          (congrArg (fun x => x.1.1.2) h) (congrArg Prod.snd h)
      let E₁ := pairs.image ι₁
      have hE₁_card : E₁.card = pairs.card := Finset.card_image_of_injective _ hι₁_inj
      have hE₁_sub : E₁ ⊆ Ω₁ ×ˢ rest := by
        intro p hp; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
        have hm := hWsub ω (hWp_sub hω)
        have hm1 := tripleCoord_mem hm i₁
        have hm2 := tripleCoord_mem hm i₂
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hm1, hm2⟩,
            Finset.mem_product.mpr ⟨(hC₁ _ hm1).1 (hWp_mem ω hω).1,
              (hC₂ _ hm2).1 (hWp_mem ω hω).2⟩⟩,
            (hWp_mem ω hω).1, (hWp_mem ω hω).2⟩, tripleCoord_mem hm i₃⟩
      have hE₁_ne : E₁.Nonempty := Finset.card_pos.mp (by
        rw [hE₁_card]; have hpos : (0 : ℝ) < (pairs.card : ℝ) :=
          lt_of_lt_of_le (by positivity) hWp_ge
        exact_mod_cast hpos)
      have hΩ₁_ne : Ω₁.Nonempty := by
        obtain ⟨p, hp⟩ := hE₁_ne; exact ⟨p.1, (Finset.mem_product.mp (hE₁_sub hp)).1⟩
      have hη1_ok : 2 * α_in + 3 * δ_c ≤ η₁ := by
        have : η_min ≤ η₁ := min_le_left _ _
        dsimp only [α_in, δ_c]; linarith only [this]
      have hΩ₁_le : (Ω₁.card : ℝ) ≤ s ^ (4.05 : ℝ) := by
        calc (Ω₁.card : ℝ) ≤ (s ^ (2 : ℝ)) ^ 2 * s ^ (2 * α_in + 3 * δ_c) :=
              hΩ₁_card.trans
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2)
                (by positivity))
          _ = s ^ (4 + (2 * α_in + 3 * δ_c)) := by
              rw [← Real.rpow_natCast (s ^ (2 : ℝ)), ← Real.rpow_mul hs0.le,
                ← Real.rpow_add hs0]; norm_num
          _ ≤ s ^ (4.05 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hαin_ub, hδc_ub])
      have hE₁_dens : (c₁ / 36) * s ^ (-(2 * α_in + 3 * δ_c)) * (Ω₁.card : ℝ) *
          (rest.card : ℝ) ≤
          (E₁.card : ℝ) := by
        have hleft : s ^ (-(2 * α_in + 3 * δ_c)) * (Ω₁.card : ℝ) ≤
          (rest.card : ℝ) ^ 2 := by
          calc _ ≤
              s ^ (-(2 * α_in + 3 * δ_c)) * ((rest.card : ℝ) ^ 2 * s ^ (2 *
                α_in + 3 * δ_c)) :=
                mul_le_mul_of_nonneg_left hΩ₁_card (by positivity)
            _ = (rest.card : ℝ) ^ 2 *
                (s ^ (-(2 * α_in + 3 * δ_c)) * s ^ (2 * α_in + 3 * δ_c)) := by ring
            _ = (rest.card : ℝ) ^ 2 := by
                rw [← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero, mul_one]
        calc _ =
            (c₁ / 36) * (s ^ (-(2 * α_in + 3 * δ_c)) * (Ω₁.card : ℝ)) *
              (rest.card : ℝ) :=
            by ring
          _ ≤ (c₁ / 36) * (rest.card : ℝ) ^ 2 * (rest.card : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleft (by positivity)) hRpos.le
          _ = (c₁ / 36) * (rest.card : ℝ) ^ 3 := by ring
          _ ≤ (E₁.card : ℝ) := by rw [hE₁_card]; exact hWp_ge
      have hE₁_deg : ∀ x₃ ∈ rest, ((E₁.filter fun p => p.2 = x₃).card : ℝ) ≤
          max 1 (36 / c₁) * (E₁.card : ℝ) / (rest.card : ℝ) := by
        intro x₃ _
        have hfib_le : (E₁.filter fun p => p.2 = x₃).card ≤ rest.card ^ 2 := by
          have hsub : (E₁.filter fun p => p.2 = x₃) ⊆
              (pairs.filter fun ω => tripleCoord i₃ ω = x₃).image ι₁ := by
            intro p hp; obtain ⟨hpE, hpx⟩ := Finset.mem_filter.mp hp
            obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hpE
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hpx⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
            (card_filter_triple_one_coord_le (fun ω hω => hWsub ω (hWp_sub hω)) i₃ x₃))
        have hleR : ((E₁.filter fun p => p.2 = x₃).card : ℝ) ≤ (rest.card : ℝ) ^ 2 := by
          exact_mod_cast hfib_le
        have hcardrest_le : (rest.card : ℝ) ^ 2 ≤ (36 / c₁) * (E₁.card :
          ℝ) / (rest.card : ℝ) :=
            by
          rw [le_div_iff₀ hRpos, hE₁_card]
          have hm := mul_le_mul_of_nonneg_left hWp_ge (by positivity : (0 : ℝ) ≤ 36 / c₁)
          have hc1' : (36 / c₁) * (c₁ / 36) = 1 := by
            rw [div_mul_div_comm, mul_comm (36 : ℝ) c₁, div_self (by positivity)]
          have hs' : (36 / c₁) * ((c₁ / 36) * (rest.card : ℝ) ^ 3) =
              (rest.card : ℝ) ^ 2 * (rest.card : ℝ) := by
            calc _ = ((36 / c₁) * (c₁ / 36)) * (rest.card : ℝ) ^ 3 := by ring
              _ = _ := by rw [hc1', one_mul]; ring
          linarith only [hm, hs']
        exact hleR.trans (hcardrest_le.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) hRpos.le))
      have hS0_le : ((rest + rest).card : ℝ) ≤ s ^ (2 + (2 : ℝ)) := by
        have hleft : ((rest + rest).card : ℝ) ≤ (rest.card : ℝ) * (rest.card : ℝ) := by
          exact_mod_cast Finset.card_add_le
        calc _ ≤ s ^ (2 : ℝ) * s ^ (2 : ℝ) :=
            hleft.trans (mul_le_mul hR_le hR_le (Nat.cast_nonneg _) (by positivity))
          _ = s ^ (2 + (2 : ℝ)) := (Real.rpow_add hs0 2 2).symm
      obtain ⟨S₀_sum, F₁, r₁, hFcur1, hr21, hF1diff, hr1_poly, _, hS0sum_le, hE1_cov⟩ :=
        hrm1 (val := fun q : (G × G) × (G × G) => (q.1.1 - q.2.1) + (q.1.2 - q.2.2))
          hs_1 (by omega : 1 ≤ 2 * radius) (by positivity) hη1_ok hR₀ hΩ₁_ne hRne hRsub
            hΩ₁_le
          hR₀_ge hR₀_le hRrel hFc0 hPack0 hMm0 hMr0 hθ hE₁_sub hE₁_dens hE₁_deg hS0_le
          (fun p hp => by
            obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
            have hm := hcz ω (hWp_sub hω)
            refine ⟨nextPoint ω + lastPoint ω, Finset.add_mem_add hm.2.2.1 hm.2.2.2, ?_⟩
            have halg : (tripleCoord i₁ ω - firstLetter ω) + (tripleCoord i₂ ω -
              nextLetter ω) +
                tripleCoord i₃ ω - (nextPoint ω + lastPoint ω) =
                (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
                  lastPoint ω) := by
              rw [← tripleCoord_sum_three hi12 ω]; abel
            rw [halg]; exact hsumW ω (hWp_sub hω))
      let W₁ := pairs.filter fun ω =>
        (tripleCoord i₁ ω - firstLetter ω) + (tripleCoord i₂ ω - nextLetter ω) ∈
          S₀_sum + ballOn F₁ r₁
      have hW₁_sub : W₁ ⊆ pairs := Finset.filter_subset _ _
      have hW₁_ge : (c₁ / 144) * (rest.card : ℝ) ^ 3 ≤ (W₁.card : ℝ) := by
        have hcard_eq : (E₁.filter fun p =>
            (p.1.1.1 - p.1.2.1) + (p.1.1.2 - p.1.2.2) ∈ S₀_sum + ballOn F₁ r₁).card =
              W₁.card := by
          rw [← Finset.card_image_of_injective W₁ hι₁_inj]
          congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_image, E₁, W₁, ι₁]
          constructor
          · rintro ⟨⟨ω, hω, rfl⟩, hcov⟩; exact ⟨ω, ⟨hω, hcov⟩, rfl⟩
          · rintro ⟨ω, ⟨hω, hcov⟩, rfl⟩; exact ⟨⟨ω, hω, rfl⟩, hcov⟩
        rw [hcard_eq, hE₁_card] at hE1_cov
        linarith only [hE1_cov, hWp_ge]
      exact ⟨S₀_sum, F₁, r₁, hFcur1, hr21, hF1diff, hr1_poly, hS0sum_le, hW₁_ge⟩
    obtain ⟨S₀_sum, F₁, r₁, hFcur1, hr21, hF1diff, hr1_poly, hS0sum_le, hW₁_ge⟩ :=
      captureSum
    let W₁ := pairs.filter fun ω =>
      (tripleCoord i₁ ω - firstLetter ω) + (tripleCoord i₂ ω - nextLetter ω) ∈
        S₀_sum + ballOn F₁ r₁
    have hW₁_sub : W₁ ⊆ pairs := Finset.filter_subset _ _
    have hS0V_le : ((S₀_sum + letters).card : ℝ) ≤ s ^ (2 + (1 + α_out / 2)) := by
      have hleft : ((S₀_sum + letters).card : ℝ) ≤ (S₀_sum.card : ℝ) *
        (letters.card : ℝ) := by
        exact_mod_cast Finset.card_add_le
      have hα_4 : α_in ≤ α_out / 4 := by
        have : η_min ≤ α_out / 4 :=
          (min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        dsimp only [α_in]; linarith only [this, hηmin_pos]
      calc _ ≤ s ^ (2 + 10 * ε_t) * s ^ (1 + α_in) :=
            hleft.trans (mul_le_mul hS0sum_le hVle (Nat.cast_nonneg _) (by positivity))
        _ = s ^ (3 + 10 * ε_t + α_in) := by rw [← Real.rpow_add hs0]; congr 1; ring
        _ ≤ s ^ (2 + (1 + α_out / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hs1.le (by dsimp only [ε_t]; linarith only [hα_4])
    have captureFirst :
        ∃ (S₁ F₂ : Finset G) (r₂ : ℕ),
          F₁ ⊆ F₂ ∧ r₁ ≤ r₂ ∧
          ((F₂ \ F₁).card : ℝ) ≤ s ^ (0.97 : ℝ) ∧
          (r₂ : ℝ) ≤ s ^ C_r2 * (r₁ : ℝ) ∧
          (S₁.card : ℝ) ≤ s ^ (1 + α_out / 2 + 10 * ε_t) ∧
          (c₁ / 576) * (rest.card : ℝ) ^ 3 ≤
            ((W₁.filter fun ω =>
              tripleCoord i₁ ω - firstLetter ω ∈ S₁ + ballOn F₂ r₂).card : ℝ) := by
      obtain ⟨M_m1, M_r1, hPack1, hMm1, hMr1, hFc1⟩ :=
        htransfer F₁ r₁ hFcur1 (by omega)
          (by linarith only [hF1diff, Real.rpow_pos_of_pos hs0 (0.97 : ℝ)])
          (by have hleft : s ^ C_r1 ≤ s ^ (C_r1 + C_r2) :=
                Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith)
              push_cast at hr1_poly
              calc (r₁ : ℝ) ≤ s ^ C_r1 * (2 * (radius : ℝ)) := hr1_poly
                _ = 2 * s ^ C_r1 * (radius : ℝ) := by ring
                _ ≤ 2 * s ^ (C_r1 + C_r2) * (radius : ℝ) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleft (by norm_num))
                      (Nat.cast_nonneg _))
      let Ω₂ : Finset ((G × G) × G) := ((rest ×ˢ rest) ×ˢ letters).filter fun p =>
          p.2 ∈ C₁ p.1.1
      have hΩ₂_card : (Ω₂.card : ℝ) ≤ (rest.card : ℝ) ^ 2 * s ^ (α_in + 1.5 * δ_c) :=
          by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Ω₂)
          (t := rest ×ˢ rest) (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        rw [hfib, Nat.cast_sum]
        calc ∑ q ∈ rest ×ˢ rest, ((Ω₂.filter fun p => p.1 = q).card : ℝ)
            ≤ ∑ _q ∈ rest ×ˢ rest, s ^ (α_in + 1.5 * δ_c) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hinj : Set.InjOn Prod.snd ((Ω₂.filter fun p =>
                  p.1 = q) : Set ((G × G) × G)) :=
                fun p₁ hfst p₂ hsnd hexplog_le' => Prod.ext ((Finset.mem_filter.mp hfst).2.trans
                  (Finset.mem_filter.mp hsnd).2.symm) hexplog_le'
              have him : (Ω₂.filter fun p => p.1 = q).image Prod.snd ⊆ C₁ q.1 :=
                fun c hc => by
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
                rw [← (Finset.mem_filter.mp hp).2]
                exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              exact (by
                exact_mod_cast
                (by rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card him) :
                (_ : ℝ) ≤
                  ((C₁ q.1).card :
                  ℝ)).trans (hC_rpow_bd C₁ hC₁ q.1 (Finset.mem_product.mp hq).1)
          _ = (rest.card : ℝ) ^ 2 * s ^ (α_in + 1.5 * δ_c) := by
              rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
      let ι₂ (ω : G × G × G) : ((G × G) × G) × G :=
        (((tripleCoord i₁ ω, tripleCoord i₃ ω), firstLetter ω), tripleCoord i₂ ω)
      have hι₂_inj : Function.Injective ι₂ := fun ω₁ ω₂ h =>
        triple_eq_of_three_coords hi12 (congrArg (fun x => x.1.1.1) h) (congrArg Prod.snd h)
          (congrArg (fun x => x.1.1.2) h)
      let E₂ := W₁.image ι₂
      have hE₂_card : E₂.card = W₁.card := Finset.card_image_of_injective _ hι₂_inj
      have hE₂_sub : E₂ ⊆ Ω₂ ×ˢ rest := fun p hp => by
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
        have hm := hWsub ω (hWp_sub (hW₁_sub hω))
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨tripleCoord_mem hm i₁, tripleCoord_mem hm i₃⟩,
            (hC₁ _ (tripleCoord_mem hm i₁)).1 (hWp_mem ω (hW₁_sub hω)).1⟩,
          (hWp_mem ω (hW₁_sub hω)).1⟩, tripleCoord_mem hm i₂⟩
      have hE₂_ne : E₂.Nonempty := Finset.card_pos.mp (by
        rw [hE₂_card]
        have hpos : (0 : ℝ) < (W₁.card : ℝ) :=
          lt_of_lt_of_le (mul_pos (div_pos hc₁ (by norm_num)) (pow_pos hRpos 3)) hW₁_ge
        exact_mod_cast hpos)
      have hΩ₂_ne : Ω₂.Nonempty := by
        obtain ⟨p, hp⟩ := hE₂_ne; exact ⟨p.1, (Finset.mem_product.mp (hE₂_sub hp)).1⟩
      have hη2_ok : α_in + 1.5 * δ_c ≤ η₂ := by
        have : η_min ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
        dsimp only [α_in, δ_c]; linarith only [this, hηmin_pos]
      have hΩ₂_le : (Ω₂.card : ℝ) ≤ s ^ (4.05 : ℝ) := by
        calc (Ω₂.card : ℝ) ≤ (s ^ (2 : ℝ)) ^ 2 * s ^ (α_in + 1.5 * δ_c) :=
              hΩ₂_card.trans
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2)
                (by positivity))
          _ = s ^ (4 + (α_in + 1.5 * δ_c)) := by
              rw [← Real.rpow_natCast (s ^ (2 : ℝ)), ← Real.rpow_mul hs0.le,
                ← Real.rpow_add hs0]; norm_num
          _ ≤ s ^ (4.05 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hαin_ub, hδc_ub])
      have hE₂_dens : (c₁ / 144) * s ^ (-(α_in + 1.5 * δ_c)) * (Ω₂.card : ℝ) *
          (rest.card : ℝ) ≤
          (E₂.card : ℝ) := by
        have hleft : s ^ (-(α_in + 1.5 * δ_c)) * (Ω₂.card : ℝ) ≤ (rest.card :
          ℝ) ^ 2 := by
          calc _ ≤
              s ^ (-(α_in + 1.5 * δ_c)) * ((rest.card : ℝ) ^ 2 * s ^ (α_in + 1.5 * δ_c)) :=
                mul_le_mul_of_nonneg_left hΩ₂_card (by positivity)
            _ = (rest.card : ℝ) ^ 2 * (s ^ (-(α_in + 1.5 * δ_c)) * s ^ (α_in + 1.5 * δ_c)) :=
                by ring
            _ = (rest.card : ℝ) ^ 2 := by
                rw [← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero, mul_one]
        calc _ =
            (c₁ / 144) * (s ^ (-(α_in + 1.5 * δ_c)) * (Ω₂.card : ℝ)) * (rest.card : ℝ) :=
            by ring
          _ ≤ (c₁ / 144) * (rest.card : ℝ) ^ 2 * (rest.card : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleft (by positivity)) hRpos.le
          _ = (c₁ / 144) * (rest.card : ℝ) ^ 3 := by ring
          _ ≤ (E₂.card : ℝ) := by rw [hE₂_card]; exact hW₁_ge
      have hE₂_deg : ∀ x₂ ∈ rest, ((E₂.filter fun p => p.2 = x₂).card : ℝ) ≤
          max 1 (144 / c₁) * (E₂.card : ℝ) / (rest.card : ℝ) := by
        intro x₂ _
        have hfib_le : (E₂.filter fun p => p.2 = x₂).card ≤ rest.card ^ 2 := by
          have hsub : (E₂.filter fun p => p.2 = x₂) ⊆
              (W₁.filter fun ω => tripleCoord i₂ ω = x₂).image ι₂ := by
            intro p hp; obtain ⟨hpE, hpx⟩ := Finset.mem_filter.mp hp
            obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hpE
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hpx⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
            (card_filter_triple_one_coord_le (fun ω hω =>
              hWsub ω (hWp_sub (hW₁_sub hω))) i₂ x₂))
        have hleR : ((E₂.filter fun p => p.2 = x₂).card : ℝ) ≤ (rest.card : ℝ) ^ 2 := by
          exact_mod_cast hfib_le
        have hcardrest_le : (rest.card : ℝ) ^ 2 ≤ (144 / c₁) * (E₂.card :
          ℝ) / (rest.card : ℝ) :=
            by
          rw [le_div_iff₀ hRpos, hE₂_card]
          have hm := mul_le_mul_of_nonneg_left hW₁_ge (by positivity : (0 : ℝ) ≤ 144 / c₁)
          have hc1' : (144 / c₁) * (c₁ / 144) = 1 := by
            rw [div_mul_div_comm, mul_comm (144 : ℝ) c₁, div_self (by positivity)]
          have hs' : (144 / c₁) * ((c₁ / 144) * (rest.card : ℝ) ^ 3) =
              (rest.card : ℝ) ^ 2 * (rest.card : ℝ) := by
            calc _ = ((144 / c₁) * (c₁ / 144)) * (rest.card : ℝ) ^ 3 := by ring
              _ = _ := by rw [hc1', one_mul]; ring
          linarith only [hm, hs']
        exact hleR.trans (hcardrest_le.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) hRpos.le))
      obtain ⟨S₁, F₂, r₂, hF12, hr12, hF2diff, hr2_poly, _, hS1_le, hE2_cov⟩ :=
        hrm2 (val := fun q : (G × G) × G => q.1.1 - q.2)
          hs_2 (by omega : 1 ≤ r₁) (by positivity) hη2_ok hR₀ hΩ₂_ne hRne hRsub hΩ₂_le
          hR₀_ge hR₀_le hRrel hFc1 hPack1 hMm1 hMr1 hθ hE₂_sub hE₂_dens hE₂_deg hS0V_le
          (fun p hp => by
            obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
            obtain ⟨z₀, hz₀, e, he, hsum⟩ := Finset.mem_add.mp (Finset.mem_filter.mp hω).2
            refine ⟨z₀ + nextLetter ω,
              Finset.add_mem_add hz₀ (hcz ω (hWp_sub (hW₁_sub hω))).2.1, ?_⟩
            have halg : (tripleCoord i₁ ω - firstLetter ω) + tripleCoord i₂ ω -
                (z₀ + nextLetter ω) =
                e := by
              have hleft : (tripleCoord i₁ ω - firstLetter ω) +
                (tripleCoord i₂ ω - nextLetter ω) =
                  z₀ + e :=
                hsum.symm
              calc (tripleCoord i₁ ω - firstLetter ω) + tripleCoord i₂ ω -
                (z₀ + nextLetter ω)
                  = ((tripleCoord i₁ ω - firstLetter ω) + (tripleCoord i₂ ω -
                    nextLetter ω)) - z₀ :=
                    by abel
                _ = (z₀ + e) - z₀ := by rw [hleft]
                _ = e := by abel
            rwa [halg])
      let W₂ :=
          W₁.filter fun ω => tripleCoord i₁ ω - firstLetter ω ∈ S₁ + ballOn F₂ r₂
      have hW₂_sub : W₂ ⊆ W₁ := Finset.filter_subset _ _
      have hW₂_ge : (c₁ / 576) * (rest.card : ℝ) ^ 3 ≤ (W₂.card : ℝ) := by
        have hcard_eq : (E₂.filter fun p => p.1.1.1 - p.1.2 ∈ S₁ + ballOn F₂ r₂).card =
            W₂.card := by
          rw [← Finset.card_image_of_injective W₂ hι₂_inj]
          congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_image, E₂, W₂, ι₂]
          constructor
          · rintro ⟨⟨ω, hω, rfl⟩, hcov⟩; exact ⟨ω, ⟨hω, hcov⟩, rfl⟩
          · rintro ⟨ω, ⟨hω, hcov⟩, rfl⟩; exact ⟨⟨ω, hω, rfl⟩, hcov⟩
        rw [hcard_eq, hE₂_card] at hE2_cov
        linarith only [hE2_cov, hW₁_ge]
      exact ⟨S₁, F₂, r₂, hF12, hr12, hF2diff, hr2_poly, hS1_le, hW₂_ge⟩
    obtain ⟨S₁, F₂, r₂, hF12, hr12, hF2diff, hr2_poly, hS1_le, hW₂_ge⟩ := captureFirst
    let W₂ :=
        W₁.filter fun ω => tripleCoord i₁ ω - firstLetter ω ∈ S₁ + ballOn F₂ r₂
    have hW₂_sub : W₂ ⊆ W₁ := Finset.filter_subset _ _
    -- Call 3: cover `x_{i₂} - c₂` by `S₂ + B_{r_A}(F_A)`.
    have hF2_Fcur : ((F₂ \ marks).card : ℝ) ≤ 2 * s ^ (0.97 : ℝ) := by
      have hsub : F₂ \ marks ⊆ (F₂ \ F₁) ∪ (F₁ \ marks) := fun x hx => by
        obtain ⟨hexplog_le', hc⟩ := Finset.mem_sdiff.mp hx
        by_cases hleft : x ∈ F₁
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hleft, hc⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hexplog_le', hleft⟩)
      have hleft : ((F₂ \ marks).card : ℝ) ≤
          ((F₂ \ F₁).card : ℝ) + ((F₁ \ marks).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith only [hleft, hF2diff, hF1diff]
    have hr2_ub : (r₂ : ℝ) ≤ 2 * s ^ (C_r1 + C_r2) * (radius : ℝ) := by
      push_cast at hr1_poly
      calc (r₂ : ℝ) ≤ s ^ C_r2 * (r₁ : ℝ) := hr2_poly
        _ ≤ s ^ C_r2 * (s ^ C_r1 * (2 * (radius : ℝ))) :=
            mul_le_mul_of_nonneg_left hr1_poly (by positivity)
        _ = 2 * (s ^ C_r1 * s ^ C_r2) * (radius : ℝ) := by ring
        _ = 2 * s ^ (C_r1 + C_r2) * (radius : ℝ) := by rw [← Real.rpow_add hs0]
    obtain ⟨M_m2, M_r2, hPack2, hMm2, hMr2, hFc2⟩ :=
      htransfer F₂ r₂ (hFcur1.trans hF12) (by omega) hF2_Fcur hr2_ub
    have hη3_ok : α_in + 1.5 * δ_c ≤ η₃ := by
      have : η_min ≤ η₃ :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      dsimp only [α_in, δ_c]; linarith only [this, hηmin_pos]
    obtain ⟨W₃, S₂, F_A, r_A, hW3_sub, hW3_ge, hFA_sub, hrA_ge, hFAdiff, hrA_ub,
      hS1_fin, hS2_fin, hcov3⟩ :=
      capture_second_letter hi12 rfl hs0 hs1 hc₁ hα_out hαin_ub hδc_ub rfl rfl h100_s001 hRne
        hFcur1 hF12 (by omega) hr12 hR_le hF2_Fcur hr2_ub hS1_le firstLetter nextLetter C₂
        (fun x hx => ⟨(hC₂ x hx).1, hC_rpow_bd C₂ hC₂ x hx⟩) hWsub
        (hW₂_sub.trans (hW₁_sub.trans hWp_sub)) hW₂_ge
        (fun ω hω => (hcz ω (hWp_sub (hW₁_sub (hW₂_sub hω)))).1)
        (fun ω hω => (hWp_mem ω (hW₁_sub (hW₂_sub hω))).2)
        (fun ω hω => (Finset.mem_filter.mp (hW₂_sub hω)).2)
        (fun ω hω => (Finset.mem_filter.mp hω).2)
        (fun {Ω E} hΩne hΩle hEsub hEdens hEdeg hEsum => by
          obtain ⟨S₂, F_A, r_A, hF2A, hr2A, hFAdiff, hrA_poly, _, hS2_le, hE3_cov⟩ :=
            hrm3 (val := fun q : (G × G) × G => q.1.1 - q.2)
              hs_3 (by omega : 1 ≤ r₂) (by positivity) hη3_ok hR₀ hΩne hRne hRsub hΩle
              hR₀_ge hR₀_le hRrel hFc2 hPack2 hMm2 hMr2 hθ hEsub hEdens hEdeg hS0V_le
              (fun p hp => by
                obtain ⟨z, hz, e, he, hsum⟩ := Finset.mem_add.mp (hEsum p hp)
                exact ⟨z, hz,
                  by rwa [show (p.1.1.1 - p.1.2) + p.2 - z = e by rw [← hsum]; abel]⟩)
          exact ⟨S₂, F_A, r_A, hF2A, hr2A, hFAdiff, hrA_poly, hS2_le, hE3_cov⟩)
    exact ⟨i₁, i₂, i₃, W₃, S₁, S₂, F_A, r_A, hi12, rfl, hW3_sub, hW3_ge, hFA_sub,
      hrA_ge,
      hFAdiff, hrA_ub, hS1_fin, hS2_fin, hcov3⟩

end

end TripleSums
