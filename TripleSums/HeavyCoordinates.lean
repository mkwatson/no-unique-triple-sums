/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.TwoCoordinates
public import TripleSums.MinimalRank

/-!
We bound the number of light triples and select a pair of coordinates with heavy fibres.
(Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The unique third coordinate of `Fin 3` distinct from `i₁ ≠ i₂`. -/
def thirdCoord (i₁ i₂ : Fin 3) : Fin 3 :=
  if (0 : Fin 3) ≠ i₁ ∧ (0 : Fin 3) ≠ i₂ then 0
  else if (1 : Fin 3) ≠ i₁ ∧ (1 : Fin 3) ≠ i₂ then 1
  else 2

omit [DecidableEq G] in
lemma tripleCoord_sum_three {i₁ i₂ : Fin 3} (h : i₁ ≠ i₂) (ω : G × G × G) :
    tripleCoord i₁ ω + tripleCoord i₂ ω + tripleCoord (thirdCoord i₁ i₂) ω =
      ω.1 + ω.2.1 + ω.2.2 := by
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all [thirdCoord, tripleCoord] <;> abel

omit [AddCommGroup G] [DecidableEq G] in
lemma triple_eq_of_three_coords {i₁ i₂ : Fin 3} (h : i₁ ≠ i₂) {ω₁ ω₂ : G × G × G}
    (htripleCoor_eq : tripleCoord i₁ ω₁ = tripleCoord i₁ ω₂)
    (htripleCoor_eq' : tripleCoord i₂ ω₁ = tripleCoord i₂ ω₂)
    (htripleCoor_eq'' : tripleCoord (thirdCoord i₁ i₂) ω₁ =
      tripleCoord (thirdCoord i₁ i₂) ω₂) :
    ω₁ = ω₂ := by
  rcases ω₁ with ⟨a₁, b₁, c₁⟩
  rcases ω₂ with ⟨a₂, b₂, c₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all [thirdCoord, tripleCoord]

omit [AddCommGroup G] [DecidableEq G] in
lemma tripleCoord_mem {R : Finset G} {ω : G × G × G}
    (h : ω.1 ∈ R ∧ ω.2.1 ∈ R ∧ ω.2.2 ∈ R) (i : Fin 3) : tripleCoord i ω ∈ R := by
  fin_cases i <;> simp [tripleCoord, h]

omit [AddCommGroup G] in
lemma card_filter_triple_one_coord_le {W : Finset (G × G × G)} {rest : Finset G}
    (hWsub : ∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧
      ω.2.2 ∈ rest) (i : Fin 3) (x : G) :
    (W.filter fun ω => tripleCoord i ω = x).card ≤ rest.card ^ 2 := by
  let f : G × G × G → G × G := fun ω =>
    (tripleCoord (otherCoords i).1 ω, tripleCoord (otherCoords i).2 ω)
  have hinj : Set.InjOn f ((W.filter fun ω => tripleCoord i ω = x) : Set (G × G × G)) := by
    intro ω₁ hfst ω₂ hsnd heq
    exact triple_eq_of_coords i
      ((Finset.mem_filter.mp hfst).2.trans (Finset.mem_filter.mp hsnd).2.symm)
      (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
  have him : (W.filter fun ω => tripleCoord i ω = x).image f ⊆ rest ×ˢ rest := by
    intro p hp; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
    have hm := hWsub ω (Finset.mem_filter.mp hω).1
    exact Finset.mem_product.mpr ⟨tripleCoord_mem hm _, tripleCoord_mem hm _⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card him).trans (by rw [Finset.card_product, sq])

omit [AddCommGroup G] in
/-- Fibre bound for the 4-tuple `(c₁, c₂, z₂, z₃)` restricted to any subset `J ⊆ Fin 3` of
`{c₂, z₂, z₃}`: fixing `c₁` and coordinates in `J` leaves at most `12 * ∏_{j ∉ J} |R j|`
triples. -/
private lemma card_filter_cz_subset_le
    {W : Finset (G × G × G)} {letters rest : Finset G}
    (firstLetter nextLetter nextPoint lastPoint : G × G × G → G)
    (hmem : ∀ ω ∈ W, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
      nextPoint ω ∈ rest ∧
      lastPoint ω ∈ rest)
    (hfib : ∀ a b c d : G,
      (W.filter fun ω =>
        firstLetter ω = a ∧ nextLetter ω = b ∧ nextPoint ω = c ∧ lastPoint ω =
          d).card ≤ 12)
    (ω₀ : G × G × G) (J : Finset (Fin 3)) :
    let domains : Fin 3 → Finset G := fun j => if j = 0 then letters else rest
    let valueAt : G × G × G → Fin 3 → G := fun ω j =>
      if j = 0 then nextLetter ω else if j = 1 then nextPoint ω else lastPoint ω
    ((W.filter fun t =>
      firstLetter t = firstLetter ω₀ ∧ ∀ j ∈ J, valueAt t j = valueAt ω₀ j).card :
        ℝ) *
      (∏ j ∈ J, ((domains j).card : ℝ)) ≤
      12 * ((letters.card : ℝ) * (rest.card : ℝ) ^ 2) := by
  classical
  intro domains valueAt
  let S_lhs := W.filter fun t => firstLetter t = firstLetter ω₀ ∧ ∀ j ∈ J, valueAt t j =
    valueAt ω₀ j
  let T_map (t : G × G × G) : G × G × G := (nextLetter t, nextPoint t, lastPoint t)
  let Img := S_lhs.image T_map
  have hfib_sum : S_lhs.card ≤ 12 * Img.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := T_map) (s := S_lhs) (t := Img)
      (fun t ht => Finset.mem_image_of_mem _ ht)]
    calc ∑ q ∈ Img, (S_lhs.filter fun t => T_map t = q).card
        ≤ ∑ _q ∈ Img, 12 := by
          refine Finset.sum_le_sum fun q _ => ?_
          have hsub : S_lhs.filter (fun t => T_map t = q) ⊆
              W.filter fun t => firstLetter t = firstLetter ω₀ ∧ nextLetter t = q.1 ∧
                nextPoint t = q.2.1 ∧
                lastPoint t = q.2.2 := by
            intro t ht
            obtain ⟨htS, hT⟩ := Finset.mem_filter.mp ht
            obtain ⟨htW, hc1, _⟩ := Finset.mem_filter.mp htS
            exact Finset.mem_filter.mpr ⟨htW, hc1, congrArg Prod.fst hT,
              congrArg (Prod.fst ∘ Prod.snd) hT, congrArg (Prod.snd ∘ Prod.snd) hT⟩
          exact (Finset.card_le_card hsub).trans (hfib _ _ _ _)
      _ = 12 * Img.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let S0 : Finset G := if (0 : Fin 3) ∈ J then {nextLetter ω₀} else letters
  let S1 : Finset G := if (1 : Fin 3) ∈ J then {nextPoint ω₀} else rest
  let S2 : Finset G := if (2 : Fin 3) ∈ J then {lastPoint ω₀} else rest
  have hImg_sub : Img ⊆ S0 ×ˢ (S1 ×ˢ S2) := by
    intro q hq
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨htW, _, hJ⟩ := Finset.mem_filter.mp htS
    have hm := hmem t htW
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · dsimp only [S0]; split_ifs with hzero
      · rw [Finset.mem_singleton]; simpa [valueAt] using hJ 0 hzero
      · exact hm.2.1
    · dsimp only [S1]; split_ifs with hmem_left
      · rw [Finset.mem_singleton]; simpa [valueAt] using hJ 1 hmem_left
      · exact hm.2.2.1
    · dsimp only [S2]; split_ifs with hright
      · rw [Finset.mem_singleton]; simpa [valueAt] using hJ 2 hright
      · exact hm.2.2.2
  have hprod_eq : S0.card * S1.card * S2.card * (∏ j ∈ J, (domains j).card) =
      letters.card * rest.card ^ 2 := by
    have hsplit : ∏ j ∈ J, (domains j).card =
        (if (0 : Fin 3) ∈ J then letters.card else 1) *
        (if (1 : Fin 3) ∈ J then rest.card else 1) *
        (if (2 : Fin 3) ∈ J then rest.card else 1) := by
      have hcardJ_mem : ∏ j ∈ J, (domains j).card =
          ∏ j : Fin 3, if j ∈ J then (domains j).card else 1 := by
        rw [← Finset.prod_filter]; congr 1; ext j; simp
      rw [hcardJ_mem, Fin.prod_univ_three]
      simp only [domains, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠
        0 by decide]
    rw [hsplit]
    by_cases hzero : (0 : Fin 3) ∈ J <;> by_cases hmem_left : (1 : Fin 3) ∈ J <;>
      by_cases hright : (2 : Fin 3) ∈ J <;>
      simp [S0, S1, S2, hzero, hmem_left, hright, sq] <;> ring
  have hImg_card : Img.card ≤ S0.card * S1.card * S2.card := by
    have hcard := Finset.card_le_card hImg_sub
    simpa [Finset.card_product, mul_assoc] using hcard
  have hnat : S_lhs.card * (∏ j ∈ J, (domains j).card) ≤ 12 * (letters.card *
    rest.card ^ 2) := by
    calc S_lhs.card * (∏ j ∈ J, (domains j).card)
        ≤ (12 * (S0.card * S1.card * S2.card)) * (∏ j ∈ J, (domains j).card) :=
          Nat.mul_le_mul_right _ (hfib_sum.trans (Nat.mul_le_mul_left 12 hImg_card))
      _ = 12 * (S0.card * S1.card * S2.card * (∏ j ∈ J, (domains j).card)) := by ring
      _ = 12 * (letters.card * rest.card ^ 2) := by rw [hprod_eq]
  exact_mod_cast hnat

end

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Ratio hypothesis helper for `light_card_lt` (`side = false` and `side = true`). -/
private lemma light_ratio {G : Type*} [DecidableEq G]
    {rest letters : Finset G} {W W_light : Finset (G × G × G)}
    {firstLetter nextLetter nextPoint lastPoint : G × G × G → G}
    {K : ℕ} {c₁ c_rel δ_c α_in α_s s C_big : ℝ}
    (hc₁ : 0 < c₁) (hcrel : 0 < c_rel) (hδc : 0 < δ_c) (hCbig_pos : 0 < C_big)
    (hα_le : α_in ≤ δ_c) (hδc_ub : δ_c ≤ 1 / 200) (hαs_eq : α_s = δ_c / 8)
    (hs0 : 0 < s) (hs1 : 1 < s) (hlogs1000 : 1000 ≤ Real.log s)
    (hRne : rest.Nonempty) (hVne : letters.Nonempty)
    (hR_le : (rest.card : ℝ) ≤ s ^ (2 : ℝ))
    (hR_lb_s : c_rel * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (rest.card : ℝ))
    (hVle : (letters.card : ℝ) ≤ s ^ (1 + α_in))
    (hK1 : 1 ≤ K) (hK_ge : s ^ (1 - δ_c / 4) ≤ (K : ℝ))
    (hC96 : 96 / (c₁ * c_rel) ≤ C_big)
    (hCbig_exp : C_big * Real.exp (3010 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ α_s)
    (hWsub : ∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest)
    (hcz : ∀ ω ∈ W, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
      nextPoint ω ∈ rest ∧
      lastPoint ω ∈ rest)
    (hfib : ∀ a b c d : G,
      (W.filter fun ω =>
        firstLetter ω = a ∧ nextLetter ω = b ∧ nextPoint ω = c ∧ lastPoint ω =
          d).card ≤ 12)
    (hWlight_sub : W_light ⊆ W)
    (hWlight_c1 : ∀ ω ∈ W_light,
      (c₁ / 8) * (rest.card : ℝ) ^ 3 / (letters.card : ℝ) ≤
        ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ))
    (hWlight_lt : ∀ ω ∈ W_light, ∀ i : Fin 3,
      ((W.filter fun t => firstLetter t = firstLetter ω ∧ tripleCoord i t =
        tripleCoord i ω).card : ℝ) <
        s ^ (-1 - δ_c) * ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ))
    (hNc_s5 : ∀ ω ∈ W_light,
      s ^ (5 - α_in - α_s) ≤ ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ))
    (R_a : Fin 6 → Finset G) (hRa_def : R_a = fun j => if j = 3 then letters else rest)
    (hRa_ne : ∀ j : Fin 6, (R_a j).Nonempty)
    (side : Fin 6 → Bool) (hside_def : side = fun j => decide (j.val < 3))
    (a_map : G × G × G → (j : Fin 6) → ↥(R_a j))
    (ha_val : ∀ ω ∈ W,
      (a_map ω 0).val = ω.1 ∧ (a_map ω 1).val = ω.2.1 ∧ (a_map ω 2).val = ω.2.2 ∧
      (a_map ω 3).val = nextLetter ω ∧ (a_map ω 4).val = nextPoint ω ∧
        (a_map ω 5).val = lastPoint ω) :
    ∀ ω ∈ W_light, ∀ (b : Bool) (J : Finset (Fin 6)), J.Nonempty →
      (∀ j ∈ J, side j = b) →
      ((W.filter fun t =>
        firstLetter t = firstLetter ω ∧ ∀ j : ↥J, a_map t j.val =
          a_map ω j.val).card : ℝ) /
        ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ) ≤
        1 * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R_a j).card : ℝ) := by
  classical
  intro ω hω b J hJne hJside
  have hωW : ω ∈ W := hWlight_sub hω
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  have hden_ge : s ^ (5 - α_in - α_s) ≤ ((W.filter fun t => firstLetter t =
    firstLetter ω).card : ℝ) :=
    hNc_s5 ω hω
  have hden_pos : (0 : ℝ) < ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hs0 _) hden_ge
  have hprod_pos : 0 < ∏ j ∈ J, ((R_a j).card : ℝ) :=
    Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (hRa_ne j))
  cases b
  · -- `side = false`: `J ⊆ {3, 4, 5}`: uniform bound via `card_filter_cz_subset_le`.
    let J3 : Finset (Fin 3) :=
      Finset.univ.filter fun k : Fin 3 => (⟨k.val + 3, by omega⟩ : Fin 6) ∈ J
    have hprod_eq : ∏ j ∈ J, ((R_a j).card : ℝ) =
        ∏ k ∈ J3, (((if k = 0 then letters else rest).card : ℝ)) := by
      symm
      refine Finset.prod_bij (fun k _ => (⟨k.val + 3, by omega⟩ : Fin 6))
        (fun k hk => (Finset.mem_filter.mp hk).2)
        (fun k₁ _ k₂ _ heq =>
          Fin.ext (by have h := congrArg Fin.val heq; dsimp only at h; omega))
        (fun j hj => ?_)
        (fun k _ => by subst hRa_def; fin_cases k <;> rfl)
      have hj_lt : j.val < 6 := j.isLt
      have hj3 : 3 ≤ j.val := by
        have h := hJside j hj; subst hside_def
        simpa only [decide_eq_false_iff_not, not_lt] using h
      refine ⟨⟨j.val - 3, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp only; omega)⟩
      rwa [show (⟨j.val - 3 + 3, by omega⟩ : Fin 6) = j from Fin.ext (by dsimp only; omega)]
    let valueAt : G × G × G → Fin 3 → G := fun t k =>
      if k = 0 then nextLetter t else if k = 1 then nextPoint t else lastPoint t
    have hsub_cz : (W.filter fun t => firstLetter t = firstLetter ω ∧
        ∀ j : ↥J, a_map t j.val = a_map ω j.val) ⊆
        (W.filter fun t => firstLetter t = firstLetter ω ∧ ∀ k ∈ J3, valueAt t k =
          valueAt ω k) := by
      intro t ht
      obtain ⟨htW, hc1, ha⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨htW, hc1, fun k hk => ?_⟩
      have hjk : (⟨k.val + 3, by omega⟩ : Fin 6) ∈ J := (Finset.mem_filter.mp hk).2
      have hval := congrArg Subtype.val (ha ⟨⟨k.val + 3, by omega⟩, hjk⟩)
      have hvt := ha_val t htW; have hvω := ha_val ω hωW
      fin_cases k
      · simpa [valueAt, hvt.2.2.2.1, hvω.2.2.2.1] using hval
      · simpa [valueAt, hvt.2.2.2.2.1, hvω.2.2.2.2.1] using hval
      · simpa [valueAt, hvt.2.2.2.2.2, hvω.2.2.2.2.2] using hval
    have hcz_bd := card_filter_cz_subset_le firstLetter nextLetter nextPoint
      lastPoint hcz hfib ω J3
    have hnum_prod : ((W.filter fun t => firstLetter t = firstLetter ω ∧
        ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) *
        (∏ j ∈ J, ((R_a j).card : ℝ)) ≤
        12 * ((letters.card : ℝ) * (rest.card : ℝ) ^ 2) := by
      rw [hprod_eq]
      exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card hsub_cz : (_ : ℝ) ≤ _)
        (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)).trans hcz_bd
    have hVpos : (0 : ℝ) < (letters.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hVne)
    have hden_c1 := hWlight_c1 ω hω
    have h12_le_K : (96 / c₁) * ((letters.card : ℝ) ^ 2 / (rest.card : ℝ)) ≤
        (K : ℝ) ^ J.card := by
      have hK_pow : (K : ℝ) ≤ (K : ℝ) ^ J.card := by
        have hJc : 1 ≤ J.card := Finset.card_pos.mpr hJne
        exact le_self_pow₀ (by exact_mod_cast hK1) (by omega)
      have he1002 : Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
          Real.exp (3010 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
        Real.exp_le_exp.mpr (by
          have : 0 ≤ (Real.log s) ^ ((3 : ℝ) / 5) :=
              Real.rpow_nonneg (by linarith [hlogs1000]) _
          linarith)
      have hfac : (96 / (c₁ * c_rel)) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
          s ^ α_s :=
        (mul_le_mul hC96 he1002 (Real.exp_pos _).le hCbig_pos.le).trans hCbig_exp
      have hV2 : (letters.card : ℝ) ^ 2 ≤ s ^ (2 + 2 * α_in) := by
        calc (letters.card : ℝ) ^ 2 ≤ (s ^ (1 + α_in)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hVle 2
          _ = s ^ (2 + 2 * α_in) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; congr 1; ring
      have hrat_VR : (96 / c₁) * ((letters.card : ℝ) ^ 2 / (rest.card : ℝ)) ≤
          s ^ (2 * α_in + α_s) := by
        have hexp_inv : (Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)))⁻¹ =
            Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
          rw [← Real.exp_neg]; congr 1; ring
        have hs2_ne : s ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
        have hex_ne : Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≠ 0 :=
            (Real.exp_pos _).ne'
        have halg_eq : (96 / c₁) * (s ^ (2 + 2 * α_in) /
            (c_rel * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)))) =
            ((96 / (c₁ * c_rel)) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5))) *
              (s ^ (2 + 2 * α_in) / s ^ (2 : ℝ)) := by
          rw [← hexp_inv]; field_simp [hc₁.ne', hcrel.ne', hs2_ne, hex_ne]
        calc (96 / c₁) * ((letters.card : ℝ) ^ 2 / (rest.card : ℝ))
            ≤ (96 / c₁) * (s ^ (2 + 2 * α_in) /
                (c_rel * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) hV2 (by positivity) hR_lb_s) (by positivity)
          _ = ((96 / (c₁ * c_rel)) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5))) *
                (s ^ (2 + 2 * α_in) / s ^ (2 : ℝ)) := halg_eq
          _ ≤ s ^ α_s * s ^ (2 * α_in) := by
              rw [← Real.rpow_sub hs0, show 2 + 2 * α_in - 2 = 2 * α_in by ring]
              exact mul_le_mul_of_nonneg_right hfac (Real.rpow_pos_of_pos hs0 _).le
          _ = s ^ (2 * α_in + α_s) := by rw [← Real.rpow_add hs0]; congr 1; ring
      exact hrat_VR.trans ((Real.rpow_le_rpow_of_exponent_le hs1.le
        (by linarith only [hα_le, hδc_ub, hαs_eq])).trans (hK_ge.trans hK_pow))
    rw [one_mul, div_le_div_iff₀ hden_pos hprod_pos]
    calc ((W.filter fun t => firstLetter t = firstLetter ω ∧
            ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) *
          (∏ j ∈ J, ((R_a j).card : ℝ))
        ≤ 12 * ((letters.card : ℝ) * (rest.card : ℝ) ^ 2) := hnum_prod
      _ = (96 / c₁) * ((letters.card : ℝ) ^ 2 / (rest.card : ℝ)) *
            ((c₁ / 8) * (rest.card : ℝ) ^ 3 / (letters.card : ℝ)) := by
          field_simp [hc₁.ne', hRpos.ne', hVpos.ne']; ring
      _ ≤ (K : ℝ) ^ J.card * ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ) :=
          mul_le_mul h12_le_K hden_c1 (by positivity) (by positivity)
  · -- `side = true`: `J ⊆ {0, 1, 2}`, split by `J.card ∈ {1, 2, 3}`.
    have hJsub012 : ∀ j ∈ J, j.val < 3 := fun j hj => by
      have := hJside j hj; subst hside_def; simpa using this
    have hprod_R : ∏ j ∈ J, ((R_a j).card : ℝ) = (rest.card : ℝ) ^ J.card := by
      calc ∏ j ∈ J, ((R_a j).card : ℝ)
          = ∏ _j ∈ J, (rest.card : ℝ) := Finset.prod_congr rfl fun j hj => by
              have hlt := hJsub012 j hj
              have hne3 : j ≠ 3 := fun h => by subst h; omega
              subst hRa_def; simp [hne3]
        _ = (rest.card : ℝ) ^ J.card := Finset.prod_const _
    have hJc_le3 : J.card ≤ 3 := by
      have hsub : J ⊆ ({0, 1, 2} : Finset (Fin 6)) := fun j hj => by
        have := hJsub012 j hj; fin_cases j <;> simp_all
      exact (Finset.card_le_card hsub).trans (by decide)
    have hJc_pos : 1 ≤ J.card := Finset.card_pos.mpr hJne
    rw [one_mul, hprod_R]
    have hRHS_lb : s ^ (-(J.card : ℝ) * (1 + δ_c / 4)) ≤
        (K : ℝ) ^ J.card / (rest.card : ℝ) ^ J.card := by
      calc s ^ (-(J.card : ℝ) * (1 + δ_c / 4))
          = (s ^ (1 - δ_c / 4)) ^ J.card / (s ^ (2 : ℝ)) ^ J.card := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
              ← Real.rpow_mul hs0.le, ← Real.rpow_sub hs0]; congr 1; ring
        _ ≤ (K : ℝ) ^ J.card / (rest.card : ℝ) ^ J.card :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hK_ge _)
              (pow_pos hRpos _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le _)
    rcases (show J.card = 1 ∨ J.card = 2 ∨ J.card =
      3 by omega) with hcongrArg_left | hcongrArg_right | hthird
    · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hcongrArg_left
      have hj0_lt : j₀.val < 3 := hJsub012 j₀ (Finset.mem_singleton_self j₀)
      let i₀ : Fin 3 := ⟨j₀.val, hj0_lt⟩
      have hsub1 : (W.filter fun t => firstLetter t = firstLetter ω ∧
          ∀ j : ↥({j₀} : Finset (Fin 6)), a_map t j.val = a_map ω j.val) ⊆
          (W.filter fun t => firstLetter t = firstLetter ω ∧ tripleCoord i₀ t =
            tripleCoord i₀ ω) :=
            by
        intro t ht
        obtain ⟨htW, hc1, ha⟩ := Finset.mem_filter.mp ht
        have hval := congrArg Subtype.val (ha ⟨j₀, Finset.mem_singleton_self j₀⟩)
        have hvt := ha_val t htW; have hvω := ha_val ω hωW
        refine Finset.mem_filter.mpr ⟨htW, hc1, ?_⟩
        fin_cases j₀
        · simpa [i₀, tripleCoord, hvt.1, hvω.1] using hval
        · simpa [i₀, tripleCoord, hvt.2.1, hvω.2.1] using hval
        · simpa [i₀, tripleCoord, hvt.2.2.1, hvω.2.2.1] using hval
        · simp at hj0_lt
        · simp at hj0_lt
        · simp at hj0_lt
      have hle_lhs : ((W.filter fun t => firstLetter t = firstLetter ω ∧
          ∀ j : ↥({j₀} : Finset (Fin 6)), a_map t j.val = a_map ω j.val).card : ℝ) /
          ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ) ≤ s ^ (-1 - δ_c) := by
        rw [div_le_iff₀ hden_pos]
        exact (by exact_mod_cast Finset.card_le_card hsub1 :
          (_ : ℝ) ≤ ((W.filter fun t => firstLetter t = firstLetter ω ∧
            tripleCoord i₀ t = tripleCoord i₀ ω).card : ℝ)).trans (hWlight_lt ω hω i₀).le
      exact hle_lhs.trans ((Real.rpow_le_rpow_of_exponent_le hs1.le
        (by simp; linarith only [hδc])).trans hRHS_lb)
    · obtain ⟨j₁, j₂, hj12, rfl⟩ := Finset.card_eq_two.mp hcongrArg_right
      have hlt1 := hJsub012 j₁ (Finset.mem_insert_self _ _)
      have hlt2 := hJsub012 j₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      let i₁ : Fin 3 := ⟨j₁.val, hlt1⟩
      let i₂ : Fin 3 := ⟨j₂.val, hlt2⟩
      have hi12 : i₁ ≠ i₂ := fun h => hj12 (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h))
      have hnum_le : ((W.filter fun t => firstLetter t = firstLetter ω ∧
          ∀ j : ↥({j₁, j₂} : Finset (Fin 6)), a_map t j.val =
            a_map ω j.val).card : ℝ) ≤
          (rest.card : ℝ) := by
        let fibre := W.filter fun t => firstLetter t = firstLetter ω ∧
          ∀ j : ↥({j₁, j₂} : Finset (Fin 6)), a_map t j.val = a_map ω j.val
        have hinj : Set.InjOn (tripleCoord (thirdCoord i₁ i₂)) (fibre : Set (G × G × G)) := by
          intro t₁ ht₁ t₂ ht₂ h3eq
          obtain ⟨ht₁W, _, ha₁⟩ := Finset.mem_filter.mp ht₁
          obtain ⟨ht₂W, _, ha₂⟩ := Finset.mem_filter.mp ht₂
          have hv1 := ha_val t₁ ht₁W; have hv2 := ha_val t₂ ht₂W
          have he1 : tripleCoord i₁ t₁ = tripleCoord i₁ t₂ := by
            have hcongr' := (congrArg Subtype.val (ha₁ ⟨j₁,
              Finset.mem_insert_self _ _⟩)).trans
              (congrArg Subtype.val (ha₂ ⟨j₁, Finset.mem_insert_self _ _⟩)).symm
            fin_cases j₁
            · simpa [i₁, tripleCoord, hv1.1, hv2.1] using hcongr'
            · simpa [i₁, tripleCoord, hv1.2.1, hv2.2.1] using hcongr'
            · simpa [i₁, tripleCoord, hv1.2.2.1, hv2.2.2.1] using hcongr'
            · simp at hlt1
            · simp at hlt1
            · simp at hlt1
          have he2 : tripleCoord i₂ t₁ = tripleCoord i₂ t₂ := by
            have hcongr' := (congrArg Subtype.val (ha₁ ⟨j₂, Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _)⟩)).trans (congrArg Subtype.val
                (ha₂ ⟨j₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)).symm
            fin_cases j₂
            · simpa [i₂, tripleCoord, hv1.1, hv2.1] using hcongr'
            · simpa [i₂, tripleCoord, hv1.2.1, hv2.2.1] using hcongr'
            · simpa [i₂, tripleCoord, hv1.2.2.1, hv2.2.2.1] using hcongr'
            · simp at hlt2
            · simp at hlt2
            · simp at hlt2
          exact triple_eq_of_three_coords hi12 he1 he2 h3eq
        have him : fibre.image (tripleCoord (thirdCoord i₁ i₂)) ⊆ rest := fun x hx => by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          exact tripleCoord_mem (hWsub t (Finset.mem_filter.mp ht).1) _
        have hnat : fibre.card ≤ rest.card := by
          calc fibre.card = (fibre.image (tripleCoord (thirdCoord i₁ i₂))).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ rest.card := Finset.card_le_card him
        exact_mod_cast hnat
      have hle_lhs : ((W.filter fun t => firstLetter t = firstLetter ω ∧
          ∀ j : ↥({j₁, j₂} : Finset (Fin 6)), a_map t j.val = a_map ω j.val).card : ℝ) /
          ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ) ≤
            s ^ (-3 + α_in + α_s) := by
        calc _ ≤ s ^ (2 : ℝ) / s ^ (5 - α_in - α_s) :=
              div_le_div₀ (by positivity) (hnum_le.trans hR_le)
                (Real.rpow_pos_of_pos hs0 _) hden_ge
          _ = s ^ (-3 + α_in + α_s) := by rw [← Real.rpow_sub hs0]; congr 1; ring
      have hcard2 : ({j₁, j₂} : Finset (Fin 6)).card = 2 := Finset.card_pair hj12
      exact hle_lhs.trans ((Real.rpow_le_rpow_of_exponent_le hs1.le
        (by rw [hcard2]; push_cast; linarith only [hα_le, hδc_ub, hαs_eq])).trans hRHS_lb)
    · have hJeq : J = {0, 1, 2} := by
        have hsub : J ⊆ ({0, 1, 2} : Finset (Fin 6)) := fun j hj => by
          have := hJsub012 j hj; fin_cases j <;> simp_all
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hthird]; decide)
      subst hJeq
      have hnum_le1 : ((W.filter fun t => firstLetter t = firstLetter ω ∧
          ∀ j : ↥({0, 1, 2} : Finset (Fin 6)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            1 := by
        have hsub : (W.filter fun t => firstLetter t = firstLetter ω ∧
            ∀ j : ↥({0, 1, 2} : Finset (Fin 6)), a_map t j.val = a_map ω j.val) ⊆ {ω} := by
          intro t ht; obtain ⟨htW, _, ha⟩ := Finset.mem_filter.mp ht
          have hvt := ha_val t htW; have hvω := ha_val ω hωW
          have hcongr := congrArg Subtype.val (ha ⟨0, by simp⟩)
          have hcongr' := congrArg Subtype.val (ha ⟨1, by simp⟩)
          have hcongr'' := congrArg Subtype.val (ha ⟨2, by simp⟩)
          rw [hvt.1, hvω.1] at hcongr; rw [hvt.2.1, hvω.2.1] at hcongr'; rw [hvt.2.2.1,
            hvω.2.2.1] at hcongr''
          rw [Finset.mem_singleton]; exact Prod.ext hcongr (Prod.ext hcongr' hcongr'')
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      have hle_lhs : ((W.filter fun t => firstLetter t = firstLetter ω ∧
          ∀ j : ↥({0, 1, 2} : Finset (Fin 6)), a_map t j.val = a_map ω j.val).card : ℝ) /
          ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ) ≤
            s ^ (-5 + α_in + α_s) := by
        calc _ ≤ s ^ (0 : ℝ) / s ^ (5 - α_in - α_s) :=
              div_le_div₀ (by norm_num) (by simpa using hnum_le1)
                (Real.rpow_pos_of_pos hs0 _) hden_ge
          _ = s ^ (-5 + α_in + α_s) := by rw [← Real.rpow_sub hs0]; congr 1; ring
      have hcard3 : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
      exact hle_lhs.trans ((Real.rpow_le_rpow_of_exponent_le hs1.le
        (by rw [hcard3]; push_cast; linarith only [hα_le, hδc_ub, hαs_eq])).trans hRHS_lb)

/-- Final contradiction step of `light_card_lt`: transfers `PackingHalted` to `(marks ∪ B,
r_cap)` and invokes `dense_triple_sums_not_covered` on `F' ⊆ W`. -/
private lemma light_contradiction {G : Type*} [AddCommGroup G] [DecidableEq G]
    {R₀ rest letters F₀ marks B : Finset G} {W F' : Finset (G × G × G)}
    {firstLetter nextLetter nextPoint lastPoint : G × G × G → G}
    {r₀ radius M_mark M_rad : ℕ} {c₁ c_rel δ_c α_in α_s θ s C_big : ℝ}
    (hc₁ : 0 < c₁) (hcrel : 0 < c_rel) (hδc : 0 < δ_c) (hδc_ub : δ_c ≤ 1 / 200)
    (hα_pos : 0 < α_in) (hα_le : α_in ≤ δ_c) (hαs_eq : α_s = δ_c / 8)
    (hCbig_pos : 0 < C_big) (h100_C : 100 ≤ C_big)
    (hs2 : 2 ≤ s) (hlogs1000 : 1000 ≤ Real.log s) (h20s : (20 : ℝ) ≤ s)
    (hCbig_exp : C_big * Real.exp (3010 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ α_s)
    (hR₀ : R₀.Nonempty) (hRsub : rest ⊆ R₀)
    (hr₀ : 1 ≤ r₀) (hr0c : r₀ ≤ radius)
    (hPack : PackingHalted R₀ F₀ r₀ M_mark M_rad θ)
    (hRrel : c_rel * (R₀.card : ℝ) ≤ (rest.card : ℝ))
    (hR_le : (rest.card : ℝ) ≤ s ^ (2 : ℝ))
    (hVle : (letters.card : ℝ) ≤ s ^ (1 + α_in))
    (hFcur_le : (marks.card : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ))
    (hFcur_bud : ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ))
    (hMmark : s * Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (M_mark : ℝ))
    (hMrad : Real.exp ((Real.log s) ^ 2 / 10) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ))
    (hWsub : ∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest)
    (hWdens : c₁ * (rest.card : ℝ) ^ 3 ≤ (W.card : ℝ))
    (hcz : ∀ ω ∈ W, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
      nextPoint ω ∈ rest ∧
      lastPoint ω ∈ rest)
    (hsumW : ∀ ω ∈
      W, (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
        lastPoint ω) ∈
      ballOn marks (2 * radius))
    (hF'sub : F' ⊆ W) (hF'dens : (1 / 8 : ℝ) * (W.card : ℝ) ≤ (F'.card : ℝ))
    (hB_le : (B.card : ℝ) ≤ s ^ (1 - δ_c / 8))
    (hBcov : ∀ ω ∈ F', firstLetter ω ∈ ballOn B B.card +
      ballOn (ballOn marks (2 * radius)) (2 * (F'.image firstLetter).card))
    (hfin3_inst : ∀ {S_c F_c : Finset G} {r_c M_m M_r : ℕ} {W_c : Finset (G × G × G)},
      1 ≤ r_c → (F_c.card : ℝ) ≤ s ^ (2 : ℝ) →
      PackingHalted R₀ F_c r_c M_m M_r θ →
      s ^ (0.98 : ℝ) ≤ (M_m : ℝ) →
      Real.exp ((Real.log s) ^ 2 / 50) ≤ (M_r : ℝ) →
      W_c ⊆ R₀ ×ˢ (R₀ ×ˢ R₀) →
      ((c₁ / 8) * c_rel ^ 3) * (R₀.card : ℝ) ^ 3 ≤ (W_c.card : ℝ) →
      (S_c.card : ℝ) ≤ s ^ (5.5 : ℝ) →
      ¬ (∀ ω ∈ W_c, ∃ z ∈ S_c, ω.1 + ω.2.1 + ω.2.2 - z ∈ ballOn F_c r_c)) :
    False := by
  classical
  have hs0 : 0 < s := by linarith only [hs2]
  have hs1 : 1 < s := by linarith only [hs2]
  let D := F'.image firstLetter
  have hD_le : (D.card : ℝ) ≤ s ^ (1 + α_in) := by
    have hsub : D ⊆ letters := fun d hd => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
      exact (hcz ω (hF'sub hω)).1
    exact (by exact_mod_cast Finset.card_le_card hsub : (D.card : ℝ) ≤
      (letters.card : ℝ)).trans hVle
  have hDcov : D ⊆ ballOn B B.card +
      ballOn (ballOn marks (2 * radius)) (2 * D.card) := fun d hd => by
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
    exact hBcov ω hω
  obtain ⟨hFsub, _, hFdiff, hDball⟩ := signedBall_absorb_capture hDcov
  let F_cap := marks ∪ B
  let r_cap := max (2 * radius) (B.card + 2 * D.card * (2 * radius)) + 2 * radius
  let M_mark' : ℕ := M_mark - (F_cap \ F₀).card
  let M_rad' : ℕ := Nat.ceil (Real.exp ((Real.log s) ^ 2 / 50))
  have hexp_c : Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) *
      Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) = 1 := by rw [← Real.exp_add]; simp
  have hB_le_M : (B.card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) := by
    have hexplog_le : (4 : ℝ) * Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ α_s := by
      have h4C : (4 : ℝ) ≤ C_big := by linarith only [h100_C]
      have he : Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
          Real.exp (3010 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
        Real.exp_le_exp.mpr (by
          have : 0 ≤ (Real.log s) ^ ((3 : ℝ) / 5) :=
              Real.rpow_nonneg (by linarith [hlogs1000]) _
          linarith)
      exact (mul_le_mul h4C he (Real.exp_pos _).le hCbig_pos.le).trans hCbig_exp
    have hle : 4 * s ^ (1 - δ_c / 8) ≤ s * Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
      have hs_le' : 4 * s ^ (1 - δ_c / 8) * Real.exp (20 * (Real.log s) ^ ((3 :
        ℝ) / 5)) ≤ s := by
        calc _ = (4 * Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5))) * s ^ (1 - δ_c / 8) := by
              ring
          _ ≤ s ^ α_s * s ^ (1 - δ_c / 8) :=
              mul_le_mul_of_nonneg_right hexplog_le (Real.rpow_pos_of_pos hs0 _).le
          _ = s ^ (1 : ℝ) := by rw [← Real.rpow_add hs0, hαs_eq]; congr 1; ring
          _ = s := Real.rpow_one s
      have hright := mul_le_mul_of_nonneg_right hs_le'
        (Real.exp_pos (-20 * (Real.log s) ^ ((3 : ℝ) / 5))).le
      rw [mul_assoc, hexp_c, mul_one] at hright; exact hright
    linarith only [hB_le, hle, hMmark]
  have hFcap_diff : ((F_cap \ F₀).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) := by
    have hsub : F_cap \ F₀ ⊆ (marks \ F₀) ∪ (F_cap \ marks) := fun x hx => by
      obtain ⟨hs_le', hzero⟩ := Finset.mem_sdiff.mp hx
      by_cases hc : x ∈ marks
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hzero⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hs_le', hc⟩)
    have hcardF_le : ((F_cap \ F₀).card : ℝ) ≤
        ((marks \ F₀).card : ℝ) + ((F_cap \ marks).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hright : ((F_cap \ marks).card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hFdiff
    linarith only [hcardF_le, hright, hFcur_bud, hB_le_M]
  have hle_M : (F_cap \ F₀).card ≤ M_mark := by
    have h : ((F_cap \ F₀).card : ℝ) ≤ (M_mark : ℝ) := by
      linarith only [hFcap_diff, Nat.cast_nonneg (α := ℝ) M_mark]
    exact_mod_cast h
  have hMmark'_ge : s ^ (0.98 : ℝ) ≤ (M_mark' : ℝ) := by
    have hsub_R : (M_mark' : ℝ) = (M_mark : ℝ) - ((F_cap \ F₀).card : ℝ) := by
      dsimp only [M_mark']; rw [Nat.cast_sub hle_M]
    have hhalf : (1 / 2 : ℝ) * (M_mark : ℝ) ≤ (M_mark' : ℝ) := by
        linarith only [hsub_R, hFcap_diff]
    have h2s : 2 * s ^ (0.98 : ℝ) ≤ s * Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
      have h2e : 2 * Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ (0.02 : ℝ) := by
        have h2C : (2 : ℝ) ≤ C_big := by linarith only [h100_C]
        have he : Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
            Real.exp (3010 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
          Real.exp_le_exp.mpr (by
            have : 0 ≤ (Real.log s) ^ ((3 : ℝ) / 5) :=
                Real.rpow_nonneg (by linarith [hlogs1000]) _
            linarith)
        exact ((mul_le_mul h2C he (Real.exp_pos _).le hCbig_pos.le).trans hCbig_exp).trans
          (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hαs_eq, hδc_ub]))
      have hs_le' : 2 * s ^ (0.98 : ℝ) * Real.exp (20 * (Real.log s) ^ ((3 :
        ℝ) / 5)) ≤ s := by
        calc _ = (2 * Real.exp (20 * (Real.log s) ^ ((3 : ℝ) / 5))) * s ^ (0.98 : ℝ) := by ring
          _ ≤ s ^ (0.02 : ℝ) * s ^ (0.98 : ℝ) :=
              mul_le_mul_of_nonneg_right h2e (Real.rpow_pos_of_pos hs0 _).le
          _ = s := by rw [← Real.rpow_add hs0]; norm_num
      have hright := mul_le_mul_of_nonneg_right hs_le'
        (Real.exp_pos (-20 * (Real.log s) ^ ((3 : ℝ) / 5))).le
      rw [mul_assoc, hexp_c, mul_one] at hright; exact hright
    linarith only [hhalf, h2s, hMmark]
  have hrcap_le : (r_cap : ℝ) ≤ 10 * s ^ (1 + α_in) * (radius : ℝ) := by
    have hrc1 : (1 : ℝ) ≤ (radius : ℝ) := by exact_mod_cast (hr₀.trans hr0c)
    have hB_D : (B.card : ℝ) ≤ s ^ (1 + α_in) :=
      hB_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hα_pos, hδc]))
    have hs_ge1 : (1 : ℝ) ≤ s ^ (1 + α_in) :=
        Real.one_le_rpow hs1.le (by linarith only [hα_pos])
    have hmax : ((max (2 * radius) (B.card + 2 * D.card * (2 * radius)) : ℕ) : ℝ) ≤
        5 * s ^ (1 + α_in) * (radius : ℝ) := by
      rw [Nat.cast_max]; refine max_le ?_ ?_
      · push_cast; nlinarith only [hs_ge1, hrc1]
      · have hBr : (B.card : ℝ) ≤ s ^ (1 + α_in) * (radius : ℝ) :=
          hB_D.trans (le_mul_of_one_le_right (by positivity) hrc1)
        have hDr : (D.card : ℝ) * (radius : ℝ) ≤ s ^ (1 + α_in) * (radius : ℝ) :=
          mul_le_mul_of_nonneg_right hD_le (by positivity)
        push_cast; linarith only [hBr, hDr]
    have h2r : ((2 * radius : ℕ) : ℝ) ≤ 5 * s ^ (1 + α_in) * (radius : ℝ) := by
      push_cast; nlinarith only [hs_ge1, hrc1]
    dsimp only [r_cap]; rw [Nat.cast_add]; linarith only [hmax, h2r]
  have hMrad'_prod : M_rad' * r_cap ≤ M_rad * r₀ := by
    have hMrad'_le : (M_rad' : ℝ) ≤ 2 * Real.exp ((Real.log s) ^ 2 / 50) := by
      have hexp := Nat.ceil_lt_add_one (Real.exp_pos ((Real.log s) ^ 2 / 50)).le
      have hright : (1 : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 50) :=
        Real.one_le_exp (by positivity)
      dsimp only [M_rad']; linarith only [hexp, hright]
    have hs_le : 20 * s ^ (1 + α_in) ≤ Real.exp ((Real.log s) ^ 2 / 20) := by
      calc 20 * s ^ (1 + α_in) ≤ s ^ (1 : ℝ) * s ^ (2 : ℝ) := by
            rw [Real.rpow_one]
            exact mul_le_mul h20s
              (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hα_le, hδc_ub]))
              (by positivity) hs0.le
        _ = Real.exp (Real.log s * 3) := by
            rw [← Real.rpow_add hs0, show (1 : ℝ) + 2 = 3 by norm_num, Real.rpow_def_of_pos hs0]
        _ ≤ Real.exp ((Real.log s) ^ 2 / 20) :=
            Real.exp_le_exp.mpr (by nlinarith only [hlogs1000])
    have hprodR : ((M_rad' * r_cap : ℕ) : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc (M_rad' : ℝ) * (r_cap : ℝ)
          ≤ (2 * Real.exp ((Real.log s) ^ 2 / 50)) * (10 * s ^ (1 + α_in) * (radius : ℝ)) :=
            mul_le_mul hMrad'_le hrcap_le (Nat.cast_nonneg _) (by positivity)
        _ = Real.exp ((Real.log s) ^ 2 / 50) * (20 * s ^ (1 + α_in)) * (radius : ℝ) := by ring
        _ ≤ Real.exp ((Real.log s) ^ 2 / 50) * Real.exp ((Real.log s) ^ 2 / 20) *
          (radius : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs_le (Real.exp_pos _).le) (Nat.cast_nonneg _)
        _ ≤ Real.exp ((Real.log s) ^ 2 / 10) * (radius : ℝ) := by
            rw [← Real.exp_add]
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (by have : 0 ≤ (Real.log s) ^ 2 := sq_nonneg _; linarith))
              (Nat.cast_nonneg _)
        _ ≤ ((M_rad * r₀ : ℕ) : ℝ) := hMrad
    exact_mod_cast hprodR
  have hPack_cap : PackingHalted R₀ F_cap r_cap M_mark' M_rad' θ :=
    packingHalted_mono hPack (by dsimp only [M_mark']; omega) hMrad'_prod le_rfl
  let S_tot : Finset G := letters + (rest + rest)
  have hStot_le : (S_tot.card : ℝ) ≤ s ^ (5.5 : ℝ) := by
    have hcardS_le : S_tot.card ≤ letters.card * (rest.card * rest.card) :=
      Finset.card_add_le.trans (Nat.mul_le_mul_left _ Finset.card_add_le)
    have h1R : (S_tot.card : ℝ) ≤
        (letters.card : ℝ) * ((rest.card : ℝ) * (rest.card : ℝ)) := by
      exact_mod_cast hcardS_le
    calc (S_tot.card : ℝ) ≤ s ^ (1 + α_in) * (s ^ (2 : ℝ) * s ^ (2 : ℝ)) :=
          h1R.trans (mul_le_mul hVle (mul_le_mul hR_le hR_le (Nat.cast_nonneg _) (by positivity))
            (by positivity) (by positivity))
      _ = s ^ (5 + α_in) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; congr 1; ring
      _ ≤ s ^ (5.5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hα_le, hδc_ub])
  have hFcap_le : (F_cap.card : ℝ) ≤ s ^ (2 : ℝ) := by
    have hcardF_le : (F_cap.card : ℝ) ≤ (marks.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast Finset.card_union_le marks B
    have hright : (B.card : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) := by
      have h2s : (2 : ℝ) ≤ s ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hs2
      have hmul : 2 * s ^ (1 - δ_c / 8) ≤ s ^ (2 : ℝ) := by
        calc 2 * s ^ (1 - δ_c / 8) ≤ s ^ (1 : ℝ) * s ^ (1 : ℝ) :=
              mul_le_mul h2s (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hδc]))
                (by positivity) (by positivity)
          _ = s ^ (2 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      linarith only [hB_le, hmul]
    linarith only [hcardF_le, hFcur_le, hright]
  have hF'_sub : F' ⊆ R₀ ×ˢ (R₀ ×ˢ R₀) := fun ω hω => by
    have hm := hWsub ω (hF'sub hω)
    exact Finset.mem_product.mpr ⟨hRsub hm.1,
      Finset.mem_product.mpr ⟨hRsub hm.2.1, hRsub hm.2.2⟩⟩
  have hF'_ge : ((c₁ / 8) * c_rel ^ 3) * (R₀.card : ℝ) ^ 3 ≤ (F'.card : ℝ) := by
    have hcardc₁_le : (c₁ / 8) * (rest.card : ℝ) ^ 3 ≤ (F'.card : ℝ) := by
        linarith only [hF'dens, hWdens]
    have hright : c_rel ^ 3 * (R₀.card : ℝ) ^ 3 ≤ (rest.card : ℝ) ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hRrel 3
    nlinarith only [hcardc₁_le, hright, hc₁]
  exact hfin3_inst (by dsimp only [r_cap]; omega) hFcap_le hPack_cap hMmark'_ge (Nat.le_ceil _)
    hF'_sub hF'_ge hStot_le (fun ω hω => by
      have hωW := hF'sub hω
      have hm := hcz ω hωW
      refine ⟨nextLetter ω + (nextPoint ω + lastPoint ω),
        Finset.add_mem_add hm.2.1 (Finset.add_mem_add hm.2.2.1 hm.2.2.2), ?_⟩
      have hs_le' : firstLetter ω ∈
          ballOn F_cap (max (2 * radius) (B.card + 2 * D.card * (2 * radius))) :=
        hDball (Finset.mem_image_of_mem _ hω)
      have hright : (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
        lastPoint ω) ∈
          ballOn F_cap (2 * radius) :=
        ballOn_mono hFsub le_rfl (hsumW ω hωW)
      have heq : ω.1 + ω.2.1 + ω.2.2 - (nextLetter ω + (nextPoint ω + lastPoint ω)) =
          firstLetter ω +
            ((ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
              lastPoint ω)) := by abel
      rw [heq]; exact add_mem_ballOn hs_le' hright)

/-- If the light subset `W_light` (where `firstLetter ω` has small
conditional density given every `x_i`) has size `≥ (1 / 4) |W|`, then
`insertion_capture_of_unif_subset` captures `firstLetter` and contradicts
`dense_triple_sums_not_covered`. -/
private lemma light_card_lt (c₁ c_rel δ_c : ℝ)
    (hc₁ : 0 < c₁) (hcrel : 0 < c_rel) (hδc : 0 < δ_c) (hδc_ub : δ_c ≤ 1 / 200) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R₀ rest letters F₀ marks : Finset G} {r₀ radius M_mark M_rad :
          ℕ} {θ s α_in : ℝ},
        S₀ ≤ s → 0 < α_in → α_in ≤ δ_c →
        R₀.Nonempty → rest.Nonempty → rest ⊆ R₀ → (0 : G) ∈ letters →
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
          let W_c1 := W.filter fun ω =>
            (c₁ / 8) * (rest.card : ℝ) ^ 3 / (letters.card : ℝ) ≤
              ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ)
          let W_light := W_c1.filter fun ω =>
            ∀ i : Fin 3, ((W.filter fun t => firstLetter t = firstLetter ω ∧
                tripleCoord i t = tripleCoord i ω).card : ℝ) <
              s ^ (-1 - δ_c) * ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ)
          (W_light.card : ℝ) < (1 / 4 : ℝ) * (W.card : ℝ) := by
  let c₃ : ℝ := (c₁ / 8) * c_rel ^ 3
  have hc₃ : 0 < c₃ := by positivity
  obtain ⟨S_3, hS3_2, hfin3⟩ := dense_triple_sums_not_covered c₃ hc₃
  let C_cap : ℝ := 64 * (3 : ℝ) ^ (6 : ℕ) * max 1 (2 / (1 / 4 : ℝ)) * 200
  let C_big : ℝ :=
      max (max C_cap (max (96 / (c₁ * c_rel) + 2) (8 / (c₁ * c_rel ^ 3) + 2))) 100
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let α_s : ℝ := δ_c / 8
  have hαs_pos : 0 < α_s := by positivity
  let U_exp : ℝ := max 2 ((Real.log (max C_big 1) + 3010 + 1) / α_s)
  let L_log : ℝ := (Real.log (C_big + 2) + Real.log (2 / α_s + 2) + 4) / (α_s / 2)
  let L_tot : ℝ := max (max (U_exp ^ 5) L_log) (max (Real.log S_3) 1000)
  let S₀ : ℝ := Real.exp L_tot + 2
  have hS₀_ge2 : 2 ≤ S₀ := by have := Real.exp_pos L_tot; dsimp only [S₀]; linarith
  refine ⟨S₀, hS₀_ge2, ?_⟩
  intro G _ _ R₀ rest letters F₀ marks r₀ radius M_mark M_rad θ s α_in
    hs hα_pos hα_le hR₀ hRne hRsub hV0 hF0cur hr₀ hr0c hPack hR₀_ge hR₀_le hRrel hVle
    hFcur_le hFcur_bud hMmark hMrad hθ W firstLetter nextLetter nextPoint lastPoint
      hWsub hWdens hcz hsumW hfib
  classical
  intro W_c1 W_light
  have hs_exp : Real.exp L_tot ≤ s := by dsimp only [S₀] at hs; linarith
  have hs_S3 : S_3 ≤ s := by
    have hlogS_le : Real.log S_3 ≤ L_tot := (le_max_left _ _).trans (le_max_right _ _)
    calc S_3 = Real.exp (Real.log S_3) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp L_tot := Real.exp_le_exp.mpr hlogS_le
      _ ≤ s := hs_exp
  have hs2 : 2 ≤ s := hS₀_ge2.trans hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hlogs_ge : L_tot ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs_exp; rwa [Real.log_exp] at this
  have hlogs1000 : 1000 ≤ Real.log s :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlogs_ge
  have hCbig_exp : C_big * Real.exp (3010 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ α_s := by
    have hU : Real.exp (U_exp ^ 5) ≤ s :=
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_left _ _))).trans hs_exp
    exact mul_exp_s0_le_rpow hαs_pos hU
  have hCbig_log : C_big * (1 + Real.log s) ≤ s ^ α_s := by
    have hmax_le : max 10 (Real.exp L_log + 2) ≤ s := by
      refine max_le ?_ ?_
      · have := Real.add_one_le_exp (1000 : ℝ)
        have hexp_le : Real.exp 1000 ≤ s :=
          (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))).trans hs_exp
        linarith only [this, hexp_le]
      · have hL : Real.exp L_log ≤ Real.exp L_tot :=
          Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_left _ _))
        dsimp only [S₀] at hs; linarith only [hL, hs]
    exact const_mul_one_add_log_le_rpow hCbig_pos hαs_pos hmax_le
  have hVne : letters.Nonempty := ⟨0, hV0⟩
  have hR_le : (rest.card : ℝ) ≤ s ^ (2 : ℝ) :=
    (by exact_mod_cast Finset.card_le_card hRsub : (rest.card : ℝ) ≤
      (R₀.card : ℝ)).trans hR₀_le
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  have hWne : W.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (by positivity) hWdens
    exact_mod_cast hpos)
  by_contra hge; push Not at hge
  have hWlight_sub : W_light ⊆ W := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  let K : ℕ := Nat.ceil (s ^ (1 - δ_c / 4))
  have hK1 : 1 ≤ K := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hs0 _)
  have hK_ge : s ^ (1 - δ_c / 4) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * s ^ (1 - δ_c / 4) := by
    have hpow := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs0 (1 - δ_c / 4)).le
    have hs_one : (1 : ℝ) ≤ s ^ (1 - δ_c / 4) := Real.one_le_rpow hs1.le (by linarith)
    dsimp only [K]; linarith
  let R_a : Fin 6 → Finset G := fun j => if j = 3 then letters else rest
  have hRa_ne : ∀ j : Fin 6, (R_a j).Nonempty := fun j => by
    fin_cases j <;> simp [R_a, hVne, hRne]
  have hRa_le3 : ∀ j : Fin 6, ((R_a j).card : ℝ) ≤ s ^ (3 : ℝ) := fun j => by
    simp only [R_a]; split_ifs
    · exact hVle.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith))
    · exact hR_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
  let side : Fin 6 → Bool := fun j => decide (j.val < 3)
  let r_d : ↥rest := ⟨hRne.choose, hRne.choose_spec⟩
  let v_d : ↥letters := ⟨0, hV0⟩
  let a_map (ω : G × G × G) (j : Fin 6) : ↥(R_a j) :=
    if hj_eq : j = 3 then
      ⟨if h : ω ∈ W then nextLetter ω else v_d.val, by
        simp only [R_a, ite_eq_left hj_eq]; split_ifs with h
        · exact (hcz ω h).2.1
        · exact v_d.prop⟩
    else
      ⟨if h : ω ∈ W then
          if j = 0 then ω.1
          else if j = 1 then ω.2.1
          else if j = 2 then ω.2.2
          else if j = 4 then nextPoint ω
          else lastPoint ω
        else r_d.val, by
        simp only [R_a, ite_eq_right hj_eq]; split_ifs with h
        · exact (hWsub ω h).1
        · exact (hWsub ω h).2.1
        · exact (hWsub ω h).2.2
        · exact (hcz ω h).2.2.1
        · exact (hcz ω h).2.2.2
        · exact r_d.prop⟩
  have ha_val : ∀ ω ∈ W,
      (a_map ω 0).val = ω.1 ∧ (a_map ω 1).val = ω.2.1 ∧ (a_map ω 2).val = ω.2.2 ∧
      (a_map ω 3).val = nextLetter ω ∧ (a_map ω 4).val = nextPoint ω ∧
        (a_map ω 5).val = lastPoint ω := by
    intro ω hω
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [a_map, hω]
  have hsum_id : ∀ ω ∈ W_light,
      firstLetter ω - ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a_map ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a_map ω j).val)) ∈
        ballOn marks (2 * radius) := by
    intro ω hω
    have hωW : ω ∈ W := hWlight_sub hω
    have hv := ha_val ω hωW
    have ht : (Finset.univ.filter fun j : Fin 6 => side j = true) = {0, 1, 2} := by
      ext j; fin_cases j <;> decide
    have hf : (Finset.univ.filter fun j : Fin 6 => side j = false) = {3, 4, 5} := by
      ext j; fin_cases j <;> decide
    rw [ht, hf]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1,
      hv.2.2.2.2.1, hv.2.2.2.2.2]
    have halg : firstLetter ω - ((ω.1 + (ω.2.1 + ω.2.2)) - (nextLetter ω + (nextPoint ω +
      lastPoint ω))) =
        -((ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
          lastPoint ω)) := by abel
    rw [halg]; exact neg_mem_ballOn (hsumW ω hωW)
  -- Lower bound on `N(c₁)` for `ω ∈ W_light ⊆ W_c1`: `N(c₁) ≥ s ^ (5 - α_in - α_s)`.
  have hR_lb_s : c_rel * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (rest.card : ℝ) := by
    calc _ = c_rel * (s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) := by ring
      _ ≤ c_rel * (R₀.card : ℝ) := mul_le_mul_of_nonneg_left hR₀_ge hcrel.le
      _ ≤ (rest.card : ℝ) := hRrel
  have hNc_s5 : ∀ ω ∈ W_light,
      s ^ (5 - α_in - α_s) ≤ ((W.filter fun t => firstLetter t =
        firstLetter ω).card : ℝ) := by
    intro ω hω
    have hfilter := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
    have hVpos : (0 : ℝ) < (letters.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hVne)
    have hR3 : c_rel ^ 3 * s ^ (6 : ℝ) * Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        (rest.card : ℝ) ^ 3 := by
      have hp := pow_le_pow_left₀ (by positivity) hR_lb_s 3
      calc c_rel ^ 3 * s ^ (6 : ℝ) * Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5))
          = (c_rel * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) ^ 3 := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (s ^ (2 : ℝ)), ← Real.rpow_mul hs0.le,
              ← Real.exp_nat_mul]; congr 2 <;> norm_num; ring
        _ ≤ (rest.card : ℝ) ^ 3 := hp
    have hfac_le : (8 / (c₁ * c_rel ^ 3)) * Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        s ^ α_s := by
      have hC : 8 / (c₁ * c_rel ^ 3) ≤ C_big :=
        (by linarith : 8 / (c₁ * c_rel ^ 3) ≤ 8 / (c₁ * c_rel ^ 3) + 2).trans
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      have he : Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
          Real.exp (3010 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
        Real.exp_le_exp.mpr (by
          have : 0 ≤ (Real.log s) ^ ((3 : ℝ) / 5) :=
              Real.rpow_nonneg (by linarith [hlogs1000]) _
          linarith)
      exact (mul_le_mul hC he (Real.exp_pos _).le hCbig_pos.le).trans hCbig_exp
    have hbound : s ^ (5 - α_in - α_s) * (letters.card : ℝ) ≤
        (c₁ / 8) * (rest.card : ℝ) ^ 3 := by
      have hexp_c : Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5)) *
          Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5)) = 1 := by rw [← Real.exp_add]; simp
      have hmul : s ^ (5 - α_in - α_s) * s ^ (1 + α_in) ≤
          (c₁ / 8) *
            (c_rel ^ 3 * s ^ (6 : ℝ) * Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5))) := by
        rw [← Real.rpow_add hs0, show 5 - α_in - α_s + (1 + α_in) = 6 - α_s by ring]
        have hpos_f : 0 <
            (8 / (c₁ * c_rel ^ 3)) * Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
          by positivity
        have hle1 : s ^ (6 - α_s) * ((8 / (c₁ * c_rel ^ 3)) *
            Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5))) ≤ s ^ (6 : ℝ) := by
          calc _ ≤ s ^ (6 - α_s) * s ^ α_s :=
                mul_le_mul_of_nonneg_left hfac_le (Real.rpow_pos_of_pos hs0 _).le
            _ = s ^ (6 : ℝ) := by rw [← Real.rpow_add hs0]; congr 1; ring
        have hle2 := mul_le_mul_of_nonneg_right hle1
          (by positivity : 0 ≤ (c₁ / 8) * c_rel ^ 3 *
            Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5)))
        have hlhs : s ^ (6 - α_s) * ((8 / (c₁ * c_rel ^ 3)) *
              Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5))) *
            ((c₁ / 8) * c_rel ^ 3 * Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5))) =
            s ^ (6 - α_s) := by
          have hc1_ne : c₁ ≠ 0 := hc₁.ne'
          have hcr_ne : c_rel ^ 3 ≠ 0 := (pow_pos hcrel 3).ne'
          calc _ = s ^ (6 - α_s) * ((8 / (c₁ * c_rel ^ 3)) * ((c₁ / 8) * c_rel ^ 3)) *
                (Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5)) *
                  Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5))) := by ring
            _ = s ^ (6 - α_s) := by rw [hexp_c]; field_simp [hc1_ne, hcr_ne]
        rw [hlhs] at hle2; linarith only [hle2]
      calc s ^ (5 - α_in - α_s) * (letters.card : ℝ)
          ≤ s ^ (5 - α_in - α_s) * s ^ (1 + α_in) :=
            mul_le_mul_of_nonneg_left hVle (Real.rpow_pos_of_pos hs0 _).le
        _ ≤ (c₁ / 8) * (c_rel ^ 3 * s ^ (6 : ℝ) *
              Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5))) := hmul
        _ ≤ (c₁ / 8) * (rest.card : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hR3 (by positivity)
    exact ((le_div_iff₀ hVpos).mpr hbound).trans hfilter
  have hC96 : 96 / (c₁ * c_rel) ≤ C_big :=
    (by linarith : 96 / (c₁ * c_rel) ≤ 96 / (c₁ * c_rel) + 2).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hrat := light_ratio hc₁ hcrel hδc hCbig_pos hα_le hδc_ub rfl hs0 hs1 hlogs1000
    hRne hVne hR_le hR_lb_s hVle hK1 hK_ge hC96 hCbig_exp hWsub hcz hfib hWlight_sub
    (fun ω hω => (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2)
    (fun ω hω => (Finset.mem_filter.mp hω).2)
    hNc_s5 R_a rfl hRa_ne side rfl a_map ha_val
  -- Run `insertion_capture_of_unif_subset` on `W_light ⊆ W` and contradict
  -- `dense_triple_sums_not_covered`.
  obtain ⟨F', B, hF'sub, hF'dens, _, hBcard, hBcov⟩ :=
    insertion_capture_of_unif_subset hWlight_sub (by norm_num : (0 : ℝ) < 1 / 4) hge
      firstLetter id hK1 hRa_ne side a_map (neg_ballOn marks _)
      (C_rat := 1) hsum_id hrat
  have hB_le : (B.card : ℝ) ≤ s ^ (1 - δ_c / 8) := by
    have hbig : 64 * (3 : ℝ) ^ (6 : ℕ) * max 1 (2 * 1 / (1 / 4 : ℝ)) *
        (3 + 32 * (6 : ℝ) * Real.log s) ≤ s ^ ((1 - δ_c / 8) - (1 - δ_c / 4)) := by
      have hlogS_le : 64 * (3 : ℝ) ^ (6 : ℕ) * max 1 (2 * 1 / (1 / 4 : ℝ)) *
          (3 + 32 * (6 : ℝ) * Real.log s) ≤ C_cap * (1 + Real.log s) := by
        dsimp only [C_cap]
        have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
        have hlogs_le : (3 : ℝ) + 32 * (6 : ℝ) * Real.log s ≤ 200 * (1 +
          Real.log s) := by linarith
        rw [mul_one]
        calc _ ≤
            64 * (3 : ℝ) ^ (6 : ℕ) * max 1 (2 / (1 / 4 : ℝ)) * (200 * (1 + Real.log s)) :=
              mul_le_mul_of_nonneg_left hlogs_le (by positivity)
          _ = _ := by ring
      have hC : C_cap ≤ C_big := (le_max_left _ _).trans (le_max_left _ _)
      calc _ ≤ C_big * (1 + Real.log s) :=
            hlogS_le.trans (mul_le_mul_of_nonneg_right hC (by linarith [hlogs1000]))
        _ ≤ s ^ α_s := hCbig_log
        _ = s ^ ((1 - δ_c / 8) - (1 - δ_c / 4)) := by dsimp only [α_s]; congr 1; ring
    exact hBcard.trans (capture_basis_le_rpow hs2 (by positivity) (by linarith) hRa_ne hRa_le3
      hK_le hbig)
  have h20s : (20 : ℝ) ≤ s := by
    have hexp_le : Real.exp 1000 ≤ s :=
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))).trans hs_exp
    have := Real.add_one_le_exp (1000 : ℝ); linarith only [hexp_le, this]
  exact light_contradiction hc₁ hcrel hδc hδc_ub hα_pos hα_le rfl hCbig_pos
    (le_max_right _ _) hs2 hlogs1000 h20s hCbig_exp hR₀ hRsub hr₀ hr0c hPack
    hRrel hR_le hVle hFcur_le hFcur_bud hMmark hMrad hWsub hWdens hcz hsumW
    (hF'sub.trans hWlight_sub) (by linarith only [hF'dens]) hB_le hBcov
    (fun hrc hFc hPk hMm hMr hWc hWcg hSc =>
      hfin3 hs_S3 hrc hR₀ hR₀_ge hR₀_le hFc hPk hMm hMr hθ hWc hWcg hSc)

/-- Locate a fixed pair of coordinates `(i₁, i₂)` and small candidate sets `C₁, C₂ :
G → Finset G` (`|C₁ x|, |C₂ x| ≤ s ^ (α_in + 1.5 * δ_c)`) on a subset `pairs ⊆
  W` of size `≥
(c₁ / 36) * |rest|^3`. -/
lemma heavy_coordinates (c₁ c_rel δ_c : ℝ)
    (hc₁ : 0 < c₁) (hcrel : 0 < c_rel) (hδc : 0 < δ_c) (hδc_ub : δ_c ≤ 1 / 200) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R₀ rest letters F₀ marks : Finset G} {r₀ radius M_mark M_rad :
          ℕ} {θ s α_in : ℝ},
        S₀ ≤ s → 0 < α_in → α_in ≤ δ_c →
        R₀.Nonempty → rest.Nonempty → rest ⊆ R₀ → (0 : G) ∈ letters →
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
          ∃ (i₁ i₂ : Fin 3) (pairs : Finset (G × G × G)) (C₁ C₂ : G → Finset G),
            pairs ⊆ W ∧
            (c₁ / 36) * (rest.card : ℝ) ^ 3 ≤ (pairs.card : ℝ) ∧
            (∀ x ∈ rest, C₁ x ⊆ letters ∧
              (C₁ x).card ≤ Nat.floor (s ^ (α_in + 1.5 * δ_c))) ∧
            (∀ x ∈ rest, C₂ x ⊆ letters ∧
              (C₂ x).card ≤ Nat.floor (s ^ (α_in + 1.5 * δ_c))) ∧
            (∀ ω ∈ pairs, firstLetter ω ∈ C₁ (tripleCoord i₁ ω) ∧
              nextLetter ω ∈ C₂ (tripleCoord i₂ ω)) := by
  obtain ⟨S_l, hSl2, hlight⟩ := light_card_lt c₁ c_rel δ_c hc₁ hcrel hδc hδc_ub
  let C_c : ℝ := max (8 / (c₁ * c_rel)) 10
  have hCc_pos : 0 < C_c := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let U_c : ℝ := max 2 ((Real.log (max C_c 1) + 1002 + 1) / (0.5 * δ_c))
  let S₀ : ℝ := max S_l (Real.exp (U_c ^ 5))
  refine ⟨S₀, hSl2.trans (le_max_left _ _), ?_⟩
  intro G _ _ R₀ rest letters F₀ marks r₀ radius M_mark M_rad θ s α_in
    hs hα_pos hα_le hR₀ hRne hRsub hV0 hF0cur hr₀ hr0c hPack hR₀_ge hR₀_le hRrel hVle
    hFcur_le hFcur_bud hMmark hMrad hθ W firstLetter nextLetter nextPoint lastPoint
      hWsub hWdens hcz hsumW hfib
  classical
  have hs_l : S_l ≤ s := (le_max_left _ _).trans hs
  have hs_U : Real.exp (U_c ^ 5) ≤ s := (le_max_right _ _).trans hs
  have hs2 : 2 ≤ s := hSl2.trans hs_l
  have hs0 : 0 < s := by linarith only [hs2]
  have hs1 : 1 < s := by linarith only [hs2]
  have hVne : letters.Nonempty := ⟨0, hV0⟩
  have hVpos : (0 : ℝ) < (letters.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hVne)
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  let thresh : ℝ := (c₁ / 8) * (rest.card : ℝ) ^ 3 / (letters.card : ℝ)
  let W_c1 := W.filter fun ω => thresh ≤ ((W.filter fun t => firstLetter t =
    firstLetter ω).card : ℝ)
  let W_c2 := W.filter fun ω => thresh ≤ ((W.filter fun t => nextLetter t =
    nextLetter ω).card : ℝ)
  let W_l1 := W_c1.filter fun ω => ∀ i : Fin 3,
    ((W.filter fun t => firstLetter t = firstLetter ω ∧ tripleCoord i t =
      tripleCoord i ω).card :
      ℝ) <
      s ^ (-1 - δ_c) * ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ)
  let W_l2 := W_c2.filter fun ω => ∀ i : Fin 3,
    ((W.filter fun t => nextLetter t = nextLetter ω ∧ tripleCoord i t =
      tripleCoord i ω).card : ℝ) <
      s ^ (-1 - δ_c) * ((W.filter fun t => nextLetter t = nextLetter ω).card : ℝ)
  have hdrop_c : ∀ (f : G × G × G → G), (∀ ω ∈ W, f ω ∈ letters) →
      (((W \ W.filter fun ω =>
        thresh ≤ ((W.filter fun t => f t = f ω).card : ℝ)).card : ℝ)) ≤
        (1 / 8 : ℝ) * (W.card : ℝ) := by
    intro f hf
    let W_sm := W \ W.filter fun ω => thresh ≤ ((W.filter fun t => f t = f ω).card : ℝ)
    have hfib_f := Finset.card_eq_sum_card_fiberwise (f := f) (s := W_sm) (t := letters)
      (fun ω hω => hf ω (Finset.mem_sdiff.mp hω).1)
    have hle : (W_sm.card : ℝ) ≤ (letters.card : ℝ) * thresh := by
      rw [hfib_f, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v _ => ?_
      rcases (W_sm.filter fun ω => f ω = v).eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
      · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
      · have hω₀_s := (Finset.mem_filter.mp hω₀).1
        have hω₀_v := (Finset.mem_filter.mp hω₀).2
        have hlt : ((W.filter fun t => f t = f ω₀).card : ℝ) < thresh := by
          by_contra hge; push Not at hge
          exact (Finset.mem_sdiff.mp hω₀_s).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hω₀_s).1, hge⟩)
        have hsub : W_sm.filter (fun ω => f ω = v) ⊆ W.filter fun t => f t = f ω₀ :=
            fun t ht =>
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1,
            (Finset.mem_filter.mp ht).2.trans hω₀_v.symm⟩
        exact (by exact_mod_cast Finset.card_le_card hsub :
          ((W_sm.filter fun ω => f ω = v).card : ℝ) ≤
            ((W.filter fun t => f t = f ω₀).card : ℝ)).trans hlt.le
    have hVt : (letters.card : ℝ) * thresh = (c₁ / 8) * (rest.card : ℝ) ^ 3 := by
      dsimp only [thresh]; exact mul_div_cancel₀ _ hVpos.ne'
    linarith only [hle, hVt, hWdens]
  have hd1 := hdrop_c firstLetter (fun ω hω => (hcz ω hω).1)
  have hd2 := hdrop_c nextLetter (fun ω hω => (hcz ω hω).2.1)
  have hl1 : (W_l1.card : ℝ) < (1 / 4 : ℝ) * (W.card : ℝ) :=
    hlight hs_l hα_pos hα_le hR₀ hRne hRsub hV0 hF0cur hr₀ hr0c hPack hR₀_ge hR₀_le hRrel
      hVle
      hFcur_le hFcur_bud hMmark hMrad hθ firstLetter nextLetter nextPoint lastPoint
        hWsub hWdens hcz hsumW hfib
  have hl2 : (W_l2.card : ℝ) < (1 / 4 : ℝ) * (W.card : ℝ) :=
    hlight hs_l hα_pos hα_le hR₀ hRne hRsub hV0 hF0cur hr₀ hr0c hPack hR₀_ge hR₀_le hRrel
      hVle
      hFcur_le hFcur_bud hMmark hMrad hθ nextLetter firstLetter nextPoint lastPoint hWsub hWdens
      (fun ω hω => ⟨(hcz ω hω).2.1, (hcz ω hω).1, (hcz ω hω).2.2.1, (hcz ω hω).2.2.2⟩)
      (fun ω hω => by
        have := hsumW ω hω
        rwa [show nextLetter ω + firstLetter ω + nextPoint ω + lastPoint ω =
          firstLetter ω + nextLetter ω + nextPoint ω + lastPoint ω by abel])
      (fun a b c d => by
        have hfilt : (W.filter fun ω =>
            nextLetter ω = a ∧ firstLetter ω = b ∧ nextPoint ω = c ∧ lastPoint ω = d) =
            W.filter fun ω =>
              firstLetter ω = b ∧ nextLetter ω = a ∧ nextPoint ω = c ∧
                lastPoint ω = d := by
          ext ω; simp only [Finset.mem_filter, and_left_comm, and_comm]
        rw [hfilt]; exact hfib b a c d)
  let W_heavy := (W_c1 ∩ W_c2) \ (W_l1 ∪ W_l2)
  have hWh_sub : W_heavy ⊆ W :=
    Finset.sdiff_subset.trans (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
  have hWh_ge : (1 / 4 : ℝ) * (W.card : ℝ) ≤ (W_heavy.card : ℝ) := by
    have hcov : W ⊆ W_heavy ∪ ((W \ W_c1) ∪ ((W \ W_c2) ∪ (W_l1 ∪ W_l2))) := by
      intro ω hω
      by_cases hleft : ω ∈ W_c1
      · by_cases hright : ω ∈ W_c2
        · by_cases hl : ω ∈ W_l1 ∪ W_l2
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hl))
          · exact Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hleft, hright⟩, hl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hω, hright⟩)))
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hω, hleft⟩))
    have hc1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le (W \ W_c1) ((W \ W_c2) ∪ (W_l1 ∪ W_l2))
    have hc3 := Finset.card_union_le (W \ W_c2) (W_l1 ∪ W_l2)
    have hc4 := Finset.card_union_le W_l1 W_l2
    have htot : (W.card : ℝ) ≤ (W_heavy.card : ℝ) + ((W \ W_c1).card : ℝ) +
        ((W \ W_c2).card : ℝ) + (W_l1.card : ℝ) + (W_l2.card : ℝ) := by
      exact_mod_cast (by omega : W.card ≤ W_heavy.card + (W \ W_c1).card +
        (W \ W_c2).card + W_l1.card + W_l2.card)
    linarith only [htot, hd1, hd2, hl1, hl2]
  -- Define candidate sets `C₁_of i x` and `C₂_of i x` and verify their size bound.
  let C_of (f : G × G × G → G) (i : Fin 3) (x : G) : Finset G :=
    letters.filter fun c =>
      s ^ (-1 - δ_c) * thresh ≤ ((W.filter fun t => f t = c ∧ tripleCoord i t = x).card : ℝ)
  have hC_card : ∀ (f : G × G × G → G) (i : Fin 3) (x : G),
      ((C_of f i x).card : ℝ) ≤ s ^ (α_in + 1.5 * δ_c) := by
    intro f i x
    have hdisj : Set.PairwiseDisjoint (C_of f i x : Set G) fun c =>
        W.filter fun t => f t = c ∧ tripleCoord i t = x := by
      intro c₁ _ c₂ _ hne
      exact disjoint_left.mpr fun t hleft hright =>
        hne ((Finset.mem_filter.mp hleft).2.1.symm.trans (Finset.mem_filter.mp hright).2.1)
    have hsum_le : (∑ c ∈ C_of f i x, (W.filter fun t =>
        f t = c ∧ tripleCoord i t = x).card) ≤
        rest.card ^ 2 := by
      rw [← Finset.card_biUnion hdisj]
      refine (Finset.card_le_card ?_).trans (card_filter_triple_one_coord_le hWsub i x)
      intro t ht; obtain ⟨_, _, htf⟩ := Finset.mem_biUnion.mp ht
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htf).1, (Finset.mem_filter.mp htf).2.2⟩
    have hsum_ge : ((C_of f i x).card : ℝ) * (s ^ (-1 - δ_c) * thresh) ≤
        (rest.card : ℝ) ^ 2 := by
      calc _ = ∑ _c ∈ C_of f i x, (s ^ (-1 - δ_c) * thresh) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈
            C_of f i x, ((W.filter fun t => f t = c ∧ tripleCoord i t = x).card : ℝ) :=
            Finset.sum_le_sum fun c hc => (Finset.mem_filter.mp hc).2
        _ ≤ (rest.card : ℝ) ^ 2 := by exact_mod_cast hsum_le
    have hC_step : (8 / (c₁ * c_rel)) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        s ^ (0.5 * δ_c) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_exp_s0_le_rpow (by positivity) hs_U)
    have hR_lb : c_rel * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        (rest.card : ℝ) := by
      calc _ = c_rel * (s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) := by
            ring
        _ ≤ c_rel * (R₀.card : ℝ) := mul_le_mul_of_nonneg_left hR₀_ge hcrel.le
        _ ≤ (rest.card : ℝ) := hRrel
    have hpos_t : 0 < s ^ (-1 - δ_c) * thresh := by dsimp only [thresh]; positivity
    have hdiv : ((C_of f i x).card : ℝ) ≤ (rest.card : ℝ) ^ 2 / (s ^ (-1 - δ_c) * thresh) :=
      (le_div_iff₀ hpos_t).mpr hsum_ge
    have hsimp : (rest.card : ℝ) ^ 2 / (s ^ (-1 - δ_c) * thresh) =
        (8 / c₁) * s ^ (1 + δ_c) * ((letters.card : ℝ) / (rest.card : ℝ)) := by
      dsimp only [thresh]
      have hs_inv : (s ^ (-1 - δ_c))⁻¹ = s ^ (1 + δ_c) := by
        rw [← Real.rpow_neg hs0.le]; congr 1; ring
      rw [div_eq_mul_inv, mul_inv, hs_inv]; field_simp [hc₁.ne', hRpos.ne', hVpos.ne']
    rw [hsimp] at hdiv
    have hexp_inv : (Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)))⁻¹ =
        Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) := by rw [← Real.exp_neg]; congr 1; ring
    calc ((C_of f i x).card : ℝ)
        ≤ (8 / c₁) * s ^ (1 + δ_c) * (s ^ (1 + α_in) /
            (c_rel * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)))) :=
          hdiv.trans (mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) hVle (by positivity) hR_lb) (by positivity))
      _ = ((8 / (c₁ * c_rel)) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5))) *
            (s ^ (1 + δ_c) * s ^ (1 + α_in) / s ^ (2 : ℝ)) := by
          rw [div_eq_mul_inv (s ^ (1 + α_in)), mul_inv, mul_inv, hexp_inv]
          field_simp [hc₁.ne', hcrel.ne', (Real.rpow_pos_of_pos hs0 (2 : ℝ)).ne']
      _ ≤ s ^ (0.5 * δ_c) * s ^ (α_in + δ_c) := by
          rw [← Real.rpow_add hs0, ← Real.rpow_sub hs0,
            show 1 + δ_c + (1 + α_in) - 2 = α_in + δ_c by ring]
          exact mul_le_mul_of_nonneg_right hC_step (by positivity)
      _ = s ^ (α_in + 1.5 * δ_c) := by rw [← Real.rpow_add hs0]; congr 1; ring
  -- Every `ω ∈ W_heavy` admits `(i₁, i₂) : Fin 3 × Fin 3` with `c₁ ∈ C₁(x_{i₁})`
  -- and `c₂ ∈ C₂(x_{i₂})`.
  have hex_pair : ∀ ω ∈ W_heavy, ∃ p : Fin 3 × Fin 3,
      firstLetter ω ∈ C_of firstLetter p.1 (tripleCoord p.1 ω) ∧
        nextLetter ω ∈ C_of nextLetter p.2 (tripleCoord p.2 ω) := by
    intro ω hω
    obtain ⟨hfirstPair, hnotl⟩ := Finset.mem_sdiff.mp hω
    obtain ⟨hleft, hright⟩ := Finset.mem_inter.mp hfirstPair
    have hnot1 : ω ∉ W_l1 := fun h => hnotl (Finset.mem_union_left _ h)
    have hnot2 : ω ∉ W_l2 := fun h => hnotl (Finset.mem_union_right _ h)
    have hex1 : ∃ i₁ : Fin 3,
        s ^ (-1 - δ_c) * ((W.filter fun t => firstLetter t = firstLetter ω).card : ℝ) ≤
        ((W.filter fun t =>
          firstLetter t = firstLetter ω ∧ tripleCoord i₁ t =
            tripleCoord i₁ ω).card : ℝ) := by
      by_contra hall; push Not at hall
      exact hnot1 (Finset.mem_filter.mpr ⟨hleft, hall⟩)
    have hex2 : ∃ i₂ : Fin 3,
        s ^ (-1 - δ_c) * ((W.filter fun t => nextLetter t = nextLetter ω).card : ℝ) ≤
        ((W.filter fun t =>
          nextLetter t = nextLetter ω ∧ tripleCoord i₂ t = tripleCoord i₂ ω).card :
            ℝ) := by
      by_contra hall; push Not at hall
      exact hnot2 (Finset.mem_filter.mpr ⟨hright, hall⟩)
    obtain ⟨i₁, hi₁⟩ := hex1
    obtain ⟨i₂, hi₂⟩ := hex2
    have hωW : ω ∈ W := hWh_sub hω
    refine ⟨(i₁, i₂),
      Finset.mem_filter.mpr ⟨(hcz ω hωW).1,
        (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hleft).2 (by positivity)).trans hi₁⟩,
      Finset.mem_filter.mpr ⟨(hcz ω hωW).2.1,
        (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hright).2 (by
          positivity)).trans hi₂⟩⟩
  let pick (ω : G × G × G) : Fin 3 × Fin 3 :=
    if h : ω ∈ W_heavy then (hex_pair ω h).choose else (0, 0)
  obtain ⟨⟨i₁, i₂⟩, hpig⟩ :=
      exists_pigeonhole_fibre (⟨(0, 0)⟩ : Nonempty (Fin 3 × Fin 3))
    W_heavy pick
  let pairs := W_heavy.filter fun ω => pick ω = (i₁, i₂)
  refine ⟨i₁, i₂, pairs, C_of firstLetter i₁, C_of nextLetter i₂,
    (Finset.filter_subset _ _).trans hWh_sub, ?_,
    fun x _ => ⟨Finset.filter_subset _ _, Nat.le_floor (hC_card firstLetter i₁ x)⟩,
    fun x _ => ⟨Finset.filter_subset _ _, Nat.le_floor (hC_card nextLetter i₂ x)⟩,
    fun ω hω => ?_⟩
  · have hcard_eq : (Fintype.card (Fin 3 × Fin 3) : ℝ) = 9 := by norm_num
    rw [hcard_eq] at hpig
    linarith only [hpig, hWh_ge, hWdens]
  · obtain ⟨hωH, hpk⟩ := Finset.mem_filter.mp hω
    have hspec := (hex_pair ω hωH).choose_spec
    have hpeq : (hex_pair ω hωH).choose = (i₁, i₂) := by simpa [pick, hωH] using hpk
    rw [hpeq] at hspec; exact hspec

end

end TripleSums
