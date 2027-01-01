/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.OneCoordinate

/-!
We cover the light fibres on the left of a split and bound the cost of the additional marks.
(Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Two elements of a `2 r_A`-isolated set `R_iso` sharing the same approximate sum `u` mod
`ballOn F_A r_A` must be equal. -/
lemma eq_of_mem_R_iso_sub_ball {R_iso F_A : Finset G} {r_A : ℕ}
    (hiso : ∀ x ∈ R_iso, ∀ y ∈ R_iso, x ≠ y → x - y ∉ ballOn F_A (2 * r_A))
    {x y u : G} (hx : x ∈ R_iso) (hy : y ∈ R_iso)
    (hxu : x - u ∈ ballOn F_A r_A) (hyu : y - u ∈ ballOn F_A r_A) :
    x = y := by
  by_contra hne
  have hdiff : x - y = (x - u) - (y - u) := by abel
  have hmem : x - y ∈ ballOn F_A (2 * r_A) := by
    rw [hdiff, show 2 * r_A = r_A + r_A by omega]
    exact sub_mem_ballOn hxu hyu
  exact hiso x hx y hy hne hmem

omit [AddCommGroup G] [DecidableEq G] in
/-- Fixing a coordinate `i` of a triple and two other coordinates determines the triple
uniquely; when `i₁ ≠ i₂` and `i₃ = thirdCoord i₁ i₂`, `(x_{i₁}, x_{i₂},
  x_{i₃})` determines the
triple. -/
private lemma triple_eq_of_distinct_coords {i₁ i₂ : Fin 3} (hi₁_ne : i₁ ≠ i₂)
    {ω₁ ω₂ : G × G × G}
    (htripleCoor_eq : tripleCoord i₁ ω₁ = tripleCoord i₁ ω₂)
    (htripleCoor_eq' : tripleCoord i₂ ω₁ = tripleCoord i₂ ω₂)
    (htripleCoor_eq'' : tripleCoord (thirdCoord i₁ i₂) ω₁ =
      tripleCoord (thirdCoord i₁ i₂) ω₂) :
    ω₁ = ω₂ := by
  rcases ω₁ with ⟨a₁, b₁, c₁⟩
  rcases ω₂ with ⟨a₂, b₂, c₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;>
    simp_all [tripleCoord, thirdCoord]

omit [DecidableEq G] in
/-- Sum of the three coordinates indexed by `(i₁, i₂, thirdCoord i₁ i₂)` equals
`ω.1+ω.2.1+ω.2.2`. -/
lemma tripleCoord_sum_distinct {i₁ i₂ : Fin 3} (hi₁_ne : i₁ ≠ i₂) (ω : G × G × G) :
    tripleCoord i₁ ω + tripleCoord i₂ ω + tripleCoord (thirdCoord i₁ i₂) ω =
      ω.1 + ω.2.1 + ω.2.2 := by
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all [tripleCoord, thirdCoord] <;> abel

/-- On `W_iso ⊆ R_iso^3` with `x_{i₁} ≈ c₁ + w₁`, `x_{i₂} ≈ c₂ + w₂`,
  `x_{i₃} ≈ y₃ + z'₃`,
fixing `(w₁, x_{i₃})` bounds the fibre by `|letters| * |R_S|`. -/
lemma card_filter_w1_x3_le {W_iso : Finset (G × G × G)} {R_S R_iso letters F_A : Finset G} {r_A :
    ℕ}
    {i₁ i₂ : Fin 3} (hi₁_ne : i₁ ≠ i₂)
    (hRiso_sub : R_iso ⊆ R_S)
    (hiso : ∀ x ∈ R_iso, ∀ y ∈ R_iso, x ≠ y → x - y ∉ ballOn F_A (2 * r_A))
    {firstLetter leftValue : G × G × G → G}
    (hW_iso : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso)
    (hc₁ : ∀ ω ∈ W_iso, firstLetter ω ∈ letters)
    (hx₁ : ∀ ω ∈ W_iso, tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈
      ballOn F_A r_A)
    (w₁₀ x₃₀ : G) :
    (W_iso.filter fun t =>
      leftValue t = w₁₀ ∧ tripleCoord (thirdCoord i₁ i₂) t = x₃₀).card ≤
      letters.card * R_S.card := by
  let fibre :=
      W_iso.filter fun t => leftValue t = w₁₀ ∧ tripleCoord (thirdCoord i₁ i₂) t = x₃₀
  have hinj : Set.InjOn (fun t => (firstLetter t, tripleCoord i₂ t)) (fibre :
    Set (G × G × G)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨ht₁W, hw₁, hx₃₁⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨ht₂W, hw₂, hx₃₂⟩ := Finset.mem_filter.mp ht₂
    have hc_eq : firstLetter t₁ = firstLetter t₂ := (Prod.mk.inj heq).1
    have hx₂_eq : tripleCoord i₂ t₁ = tripleCoord i₂ t₂ := (Prod.mk.inj heq).2
    have hx₁_eq : tripleCoord i₁ t₁ = tripleCoord i₁ t₂ :=
      eq_of_mem_R_iso_sub_ball hiso (tripleCoord_mem (hW_iso t₁ ht₁W) i₁)
        (tripleCoord_mem (hW_iso t₂ ht₂W) i₁) (hx₁ t₁ ht₁W)
        (by rw [hc_eq, hw₁, ← hw₂]; exact hx₁ t₂ ht₂W)
    exact triple_eq_of_distinct_coords hi₁_ne hx₁_eq hx₂_eq (hx₃₁.trans hx₃₂.symm)
  have him : fibre.image (fun t => (firstLetter t, tripleCoord i₂ t)) ⊆ letters ×ˢ R_S :=
      fun p hp => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    have htW := (Finset.mem_filter.mp ht).1
    exact Finset.mem_product.mpr ⟨hc₁ t htW, hRiso_sub (tripleCoord_mem (hW_iso t htW) i₂)⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card him).trans (by rw [Finset.card_product])

/-- Fixing `(w₁, w₂)` on `W_iso` bounds the fibre by `|letters|^2 * |R_S|`. -/
private lemma card_filter_w1_w2_le {W_iso : Finset (G × G × G)} {R_S R_iso letters F_A :
    Finset G} {r_A : ℕ}
    {i₁ i₂ : Fin 3} (hi₁_ne : i₁ ≠ i₂)
    (hRiso_sub : R_iso ⊆ R_S)
    (hiso : ∀ x ∈ R_iso, ∀ y ∈ R_iso, x ≠ y → x - y ∉ ballOn F_A (2 * r_A))
    {firstLetter nextLetter leftValue rightValue : G × G × G → G}
    (hW_iso : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso)
    (hc₁ : ∀ ω ∈ W_iso, firstLetter ω ∈ letters) (hc₂ : ∀ ω ∈ W_iso,
      nextLetter ω ∈ letters)
    (hx₁ : ∀ ω ∈ W_iso, tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈
      ballOn F_A r_A)
    (hx₂ : ∀ ω ∈ W_iso, tripleCoord i₂ ω - (nextLetter ω + rightValue ω) ∈
      ballOn F_A r_A)
    (w₁₀ w₂₀ : G) :
    (W_iso.filter fun t => leftValue t = w₁₀ ∧ rightValue t = w₂₀).card ≤
      letters.card * letters.card * R_S.card := by
  let fibre := W_iso.filter fun t => leftValue t = w₁₀ ∧ rightValue t = w₂₀
  have hinj : Set.InjOn (fun t => ((firstLetter t, nextLetter t),
    tripleCoord (thirdCoord i₁ i₂) t))
      (fibre : Set (G × G × G)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨ht₁W, hw₁₁, hw₂₁⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨ht₂W, hw₁₂, hw₂₂⟩ := Finset.mem_filter.mp ht₂
    have hc₁_eq := (Prod.mk.inj (Prod.mk.inj heq).1).1
    have hc₂_eq := (Prod.mk.inj (Prod.mk.inj heq).1).2
    have hx₃_eq := (Prod.mk.inj heq).2
    have hx₁_eq := eq_of_mem_R_iso_sub_ball hiso (tripleCoord_mem (hW_iso t₁ ht₁W) i₁)
      (tripleCoord_mem (hW_iso t₂ ht₂W) i₁) (hx₁ t₁ ht₁W)
      (by rw [hc₁_eq, hw₁₁, ← hw₁₂]; exact hx₁ t₂ ht₂W)
    have hx₂_eq := eq_of_mem_R_iso_sub_ball hiso (tripleCoord_mem (hW_iso t₁ ht₁W) i₂)
      (tripleCoord_mem (hW_iso t₂ ht₂W) i₂) (hx₂ t₁ ht₁W)
      (by rw [hc₂_eq, hw₂₁, ← hw₂₂]; exact hx₂ t₂ ht₂W)
    exact triple_eq_of_distinct_coords hi₁_ne hx₁_eq hx₂_eq hx₃_eq
  have him : fibre.image (fun t => ((firstLetter t, nextLetter t),
    tripleCoord (thirdCoord i₁ i₂) t)) ⊆
      (letters ×ˢ letters) ×ˢ R_S := fun p hp => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    have htW := (Finset.mem_filter.mp ht).1
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hc₁ t htW, hc₂ t htW⟩,
      hRiso_sub (tripleCoord_mem (hW_iso t htW) (thirdCoord i₁ i₂))⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card him).trans (by simp [Finset.card_product])

/-- Fixing `(w₁, w₂, x_{i₃})` on `W_iso` bounds the fibre by `|letters|^2`. -/
lemma card_filter_w1_w2_x3_le {W_iso : Finset (G × G × G)} {R_iso letters F_A : Finset G} {r_A :
    ℕ}
    {i₁ i₂ : Fin 3} (hi₁_ne : i₁ ≠ i₂)
    (hiso : ∀ x ∈ R_iso, ∀ y ∈ R_iso, x ≠ y → x - y ∉ ballOn F_A (2 * r_A))
    {firstLetter nextLetter leftValue rightValue : G × G × G → G}
    (hW_iso : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso)
    (hc₁ : ∀ ω ∈ W_iso, firstLetter ω ∈ letters) (hc₂ : ∀ ω ∈ W_iso,
      nextLetter ω ∈ letters)
    (hx₁ : ∀ ω ∈ W_iso, tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈
      ballOn F_A r_A)
    (hx₂ : ∀ ω ∈ W_iso, tripleCoord i₂ ω - (nextLetter ω + rightValue ω) ∈
      ballOn F_A r_A)
    (w₁₀ w₂₀ x₃₀ : G) :
    (W_iso.filter fun t => leftValue t = w₁₀ ∧ rightValue t = w₂₀ ∧
        tripleCoord (thirdCoord i₁ i₂) t = x₃₀).card ≤
      letters.card * letters.card := by
  let fibre := W_iso.filter fun t => leftValue t = w₁₀ ∧ rightValue t = w₂₀ ∧
    tripleCoord (thirdCoord i₁ i₂) t = x₃₀
  have hinj : Set.InjOn (fun t => (firstLetter t, nextLetter t)) (fibre : Set (G × G × G)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨ht₁W, hw₁₁, hw₂₁, hx₃₁⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨ht₂W, hw₁₂, hw₂₂, hx₃₂⟩ := Finset.mem_filter.mp ht₂
    have hx₁_eq := eq_of_mem_R_iso_sub_ball hiso (tripleCoord_mem (hW_iso t₁ ht₁W) i₁)
      (tripleCoord_mem (hW_iso t₂ ht₂W) i₁) (hx₁ t₁ ht₁W)
      (by rw [(Prod.mk.inj heq).1, hw₁₁, ← hw₁₂]; exact hx₁ t₂ ht₂W)
    have hx₂_eq := eq_of_mem_R_iso_sub_ball hiso (tripleCoord_mem (hW_iso t₁ ht₁W) i₂)
      (tripleCoord_mem (hW_iso t₂ ht₂W) i₂) (hx₂ t₁ ht₁W)
      (by rw [(Prod.mk.inj heq).2, hw₂₁, ← hw₂₂]; exact hx₂ t₂ ht₂W)
    exact triple_eq_of_distinct_coords hi₁_ne hx₁_eq hx₂_eq (hx₃₁.trans hx₃₂.symm)
  have him : fibre.image (fun t => (firstLetter t, nextLetter t)) ⊆ letters ×ˢ letters :=
    fun p hp => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    have htW := (Finset.mem_filter.mp ht).1
    exact Finset.mem_product.mpr ⟨hc₁ t htW, hc₂ t htW⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card him).trans (by rw [Finset.card_product])

/-- Fixing `(w₁, w₂, y₃)` on `W_iso` (with `x_{i₃} ≈ y₃ + z'₃`, `z'₃ ∈
  V'_raw`) bounds the
fibre by `|letters|^2 * |V'_raw|`. -/
lemma card_filter_w1_w2_y3_le {W_iso : Finset (G × G × G)} {R_iso letters V'_raw F_A :
    Finset G} {r_A : ℕ}
    {i₁ i₂ : Fin 3} (hi₁_ne : i₁ ≠ i₂)
    (hiso : ∀ x ∈ R_iso, ∀ y ∈ R_iso, x ≠ y → x - y ∉ ballOn F_A (2 * r_A))
    {firstLetter nextLetter leftValue rightValue outputValue otherOutput : G × G × G → G}
    (hW_iso : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso)
    (hc₁ : ∀ ω ∈ W_iso, firstLetter ω ∈ letters) (hc₂ : ∀ ω ∈ W_iso,
      nextLetter ω ∈ letters)
    (hz'₃ : ∀ ω ∈ W_iso, otherOutput ω ∈ V'_raw)
    (hx₁ : ∀ ω ∈ W_iso, tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈
      ballOn F_A r_A)
    (hx₂ : ∀ ω ∈ W_iso, tripleCoord i₂ ω - (nextLetter ω + rightValue ω) ∈
      ballOn F_A r_A)
    (hx₃ : ∀ ω ∈ W_iso, tripleCoord (thirdCoord i₁ i₂) ω - (outputValue ω +
      otherOutput ω) ∈
      ballOn F_A r_A)
    (w₁₀ w₂₀ y₃₀ : G) :
    (W_iso.filter fun t =>
      leftValue t = w₁₀ ∧ rightValue t = w₂₀ ∧ outputValue t = y₃₀).card ≤
      letters.card * letters.card * V'_raw.card := by
  let fibre := W_iso.filter fun t => leftValue t = w₁₀ ∧ rightValue t =
    w₂₀ ∧ outputValue t = y₃₀
  have hinj : Set.InjOn (fun t => ((firstLetter t, nextLetter t), otherOutput t)) (fibre :
    Set (G × G × G)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨ht₁W, hw₁₁, hw₂₁, hy₁⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨ht₂W, hw₁₂, hw₂₂, hy₂⟩ := Finset.mem_filter.mp ht₂
    have hc₁_eq := (Prod.mk.inj (Prod.mk.inj heq).1).1
    have hc₂_eq := (Prod.mk.inj (Prod.mk.inj heq).1).2
    have hz'_eq := (Prod.mk.inj heq).2
    have hx₁_eq := eq_of_mem_R_iso_sub_ball hiso (tripleCoord_mem (hW_iso t₁ ht₁W) i₁)
      (tripleCoord_mem (hW_iso t₂ ht₂W) i₁) (hx₁ t₁ ht₁W)
      (by rw [hc₁_eq, hw₁₁, ← hw₁₂]; exact hx₁ t₂ ht₂W)
    have hx₂_eq := eq_of_mem_R_iso_sub_ball hiso (tripleCoord_mem (hW_iso t₁ ht₁W) i₂)
      (tripleCoord_mem (hW_iso t₂ ht₂W) i₂) (hx₂ t₁ ht₁W)
      (by rw [hc₂_eq, hw₂₁, ← hw₂₂]; exact hx₂ t₂ ht₂W)
    have hx₃_eq := eq_of_mem_R_iso_sub_ball hiso
      (tripleCoord_mem (hW_iso t₁ ht₁W) (thirdCoord i₁ i₂))
      (tripleCoord_mem (hW_iso t₂ ht₂W) (thirdCoord i₁ i₂)) (hx₃ t₁ ht₁W)
      (by rw [hy₁, ← hy₂, hz'_eq]; exact hx₃ t₂ ht₂W)
    exact triple_eq_of_distinct_coords hi₁_ne hx₁_eq hx₂_eq hx₃_eq
  have him : fibre.image (fun t => ((firstLetter t, nextLetter t), otherOutput t)) ⊆
      (letters ×ˢ letters) ×ˢ V'_raw :=
    fun p hp => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      have htW := (Finset.mem_filter.mp ht).1
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hc₁ t htW, hc₂ t htW⟩,
        hz'₃ t htW⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card him).trans (by simp [Finset.card_product])

omit [AddCommGroup G] in
/-- Fixing `(z₂, z₃)` bounds the fibre in `W_iso` by `12 * |letters|^2`. -/
lemma card_filter_z2_z3_le {W_iso : Finset (G × G × G)} {letters : Finset G}
    {firstLetter nextLetter nextPoint lastPoint : G × G × G → G}
    (hc₁ : ∀ ω ∈ W_iso, firstLetter ω ∈ letters) (hc₂ : ∀ ω ∈ W_iso,
      nextLetter ω ∈ letters)
    (hfib : ∀ a b c d : G,
      (W_iso.filter fun t =>
        firstLetter t = a ∧ nextLetter t = b ∧ nextPoint t = c ∧ lastPoint t = d).card ≤ 12)
    (z₂₀ z₃₀ : G) :
    (W_iso.filter fun t =>
      nextPoint t = z₂₀ ∧ lastPoint t = z₃₀).card ≤ 12 * letters.card *
        letters.card := by
  let fibre := W_iso.filter fun t => nextPoint t = z₂₀ ∧ lastPoint t = z₃₀
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (firstLetter t, nextLetter t)) (s := fibre)
    (t := letters ×ˢ letters)
    (fun t ht => Finset.mem_product.mpr ⟨hc₁ t (Finset.mem_filter.mp ht).1,
      hc₂ t (Finset.mem_filter.mp ht).1⟩)]
  calc ∑ p ∈ letters ×ˢ letters, (fibre.filter fun t => (firstLetter t,
    nextLetter t) = p).card
      ≤ ∑ _p ∈ letters ×ˢ letters, 12 := by
        refine Finset.sum_le_sum fun p _ => ?_
        refine (Finset.card_le_card ?_).trans (hfib p.1 p.2 z₂₀ z₃₀)
        intro t ht
        obtain ⟨htS, hp⟩ := Finset.mem_filter.mp ht
        obtain ⟨htW, hz₂, hz₃⟩ := Finset.mem_filter.mp htS
        exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2, hz₂, hz₃⟩
    _ = (letters ×ˢ letters).card * 12 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 12 * letters.card * letters.card := by rw [Finset.card_product]; ring

/-- Absorb a capture output `B` on `F' ⊆ W_iso` with `|B| ≤ s ^ α_B`, `|(F'.image
(z ∘ p))| ≤ s ^ α_D`, and base ball `(F_A, m * r_A)`. -/
lemma absorb_capture_rpow {F_A B D : Finset G} {r_A m : ℕ} {s α_B α_D C_r : ℝ}
    (hs1 : 1 < s) (hrA : 1 ≤ r_A) (hm1 : 1 ≤ m)
    (hB_le : (B.card : ℝ) ≤ s ^ α_B) (hD_le : (D.card : ℝ) ≤ s ^ α_D)
    (hα_BD : α_B ≤ α_D) (hα_D0 : 0 ≤ α_D)
    (hconst : ((4 * m + 1 : ℕ) : ℝ) * s ^ α_D ≤ s ^ C_r)
    (hDcov : D ⊆ ballOn B B.card +
      ballOn (ballOn F_A (m * r_A)) (2 * D.card)) :
    ∃ (F₁ : Finset G) (r₁ : ℕ),
      F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧
      ((F₁ \ F_A).card : ℝ) ≤ s ^ α_B ∧
      (r₁ : ℝ) ≤ s ^ C_r * (r_A : ℝ) ∧
      D ⊆ ballOn F₁ r₁ := by
  obtain ⟨hFsub, hr_le1, hFdiff, hDball⟩ := signedBall_absorb_capture hDcov
  refine ⟨F_A ∪ B, max (m * r_A) (B.card + 2 * D.card * (m * r_A)), hFsub,
    (Nat.le_mul_of_pos_left r_A hm1).trans hr_le1,
    (by exact_mod_cast hFdiff : (((F_A ∪ B) \ F_A).card : ℝ) ≤
      (B.card : ℝ)).trans hB_le, ?_, hDball⟩
  have hs0 : 0 < s := by linarith
  have hrc1 : (1 : ℝ) ≤ (r_A : ℝ) := by exact_mod_cast hrA
  have hs_ge1 : (1 : ℝ) ≤ s ^ α_D := Real.one_le_rpow hs1.le hα_D0
  have hB_D : (B.card : ℝ) ≤ s ^ α_D :=
    hB_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le hα_BD)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hr_max : ((max (m * r_A) (B.card + 2 * D.card * (m * r_A)) : ℕ) : ℝ) ≤
      ((4 * m + 1 : ℕ) : ℝ) * s ^ α_D * (r_A : ℝ) := by
    rw [Nat.cast_max]; refine max_le ?_ ?_
    · push_cast
      have hm_le : (m : ℝ) * (r_A : ℝ) ≤ (4 * (m : ℝ) + 1) * (r_A : ℝ) := by
          nlinarith only [hrc1, hm_ge1]
      exact hm_le.trans (by
        have hright :=
            mul_le_mul_of_nonneg_left hs_ge1 (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ) + 1)
        have hmul := mul_le_mul_of_nonneg_right hright (by positivity : (0 : ℝ) ≤ (r_A : ℝ))
        linarith only [hmul])
    · push_cast
      have hBr : (B.card : ℝ) ≤ s ^ α_D * (r_A : ℝ) :=
        hB_D.trans (le_mul_of_one_le_right (by positivity) hrc1)
      have hDr : (D.card : ℝ) * ((m : ℝ) * (r_A : ℝ)) ≤
          s ^ α_D * ((m : ℝ) * (r_A : ℝ)) :=
        mul_le_mul_of_nonneg_right hD_le (by positivity)
      have hcardD_le : (2 : ℝ) * (D.card : ℝ) * ((m : ℝ) * (r_A : ℝ)) ≤
          2 * (m : ℝ) * (s ^ α_D * (r_A : ℝ)) := by nlinarith only [hDr]
      have hfifth : (4 * (m : ℝ) + 1) * s ^ α_D * (r_A : ℝ) =
          s ^ α_D * (r_A : ℝ) + 4 * (m : ℝ) * (s ^ α_D * (r_A : ℝ)) := by ring
      have hnn : 0 ≤ (m : ℝ) * (s ^ α_D * (r_A : ℝ)) := by positivity
      linarith only [hBr, hcardD_le, hfifth, hnn]
  exact hr_max.trans (mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg _))

end

section OutputSplit

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Finishing step for `split_light_left` after insertion capture produces `(F', B)`. -/
private lemma cover_light_left
    {R_S R_iso letters S₁ F_A B : Finset G} {r_A : ℕ}
    {W_iso F' : Finset (G × G × G)} {i₁ : Fin 3} {c_W s : ℝ}
    (hs2 : 2 ≤ s) (hrA : 1 ≤ r_A)
    (h100_005 : (100 : ℝ) ≤ s ^ (0.005 : ℝ))
    (hRne : R_S.Nonempty) (hRiso_sub : R_iso ⊆ R_S) (hV0 : (0 : G) ∈ letters)
    (hS₁_le : (S₁.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hW_iso : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso)
    (hF'sub : F' ⊆ W_iso) (hF'_ge : (c_W / 24) * (R_S.card : ℝ) ^ 3 ≤ (F'.card : ℝ))
    (firstLetter leftValue : G × G × G → G)
    (hmem : ∀ ω ∈ W_iso, firstLetter ω ∈ letters ∧ leftValue ω ∈ S₁)
    (hx₁ : ∀ ω ∈ W_iso, tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈
      ballOn F_A r_A)
    (hB_le : (B.card : ℝ) ≤ s ^ (0.96 : ℝ))
    (hBcov : ∀ ω ∈ F', leftValue ω ∈ ballOn B B.card +
      ballOn (ballOn F_A (4 * r_A)) (2 * (F'.image leftValue).card)) :
    ∃ (F₁ : Finset G) (r₁ : ℕ) (captured : Finset G),
      F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧
      ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
      (r₁ : ℝ) ≤ s ^ (4 : ℝ) * (r_A : ℝ) ∧
      captured ⊆ R_S ∧
      (c_W / 24) * (R_S.card : ℝ) ≤ (captured.card : ℝ) ∧
      ∀ x ∈ captured, x ∈ letters + letters + ballOn F₁ r₁ := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hRpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  let D := F'.image leftValue
  have hD_le : (D.card : ℝ) ≤ s ^ (1.0001 : ℝ) := by
    have hsub : D ⊆ S₁ := fun d hd => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
      exact (hmem ω (hF'sub hω)).2
    exact (by exact_mod_cast Finset.card_le_card hsub : (D.card : ℝ) ≤
      (S₁.card : ℝ)).trans hS₁_le
  have hconst : ((4 * 4 + 1 : ℕ) : ℝ) * s ^ (1.0001 : ℝ) ≤ s ^ (3 : ℝ) := by
    have hprod_le : ((4 * 4 + 1 : ℕ) : ℝ) ≤ s ^ (0.005 : ℝ) :=
      (by norm_num : ((4 * 4 + 1 : ℕ) : ℝ) ≤ 100).trans h100_005
    calc ((4 * 4 + 1 : ℕ) : ℝ) * s ^ (1.0001 : ℝ)
        ≤ s ^ (0.005 : ℝ) * s ^ (1.0001 : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = s ^ (1.0051 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      _ ≤ s ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
  obtain ⟨F₁, r₁', hFsub, hr_le1, hFdiff, hr1'_le, hDball⟩ :=
    absorb_capture_rpow hs1 hrA (by decide : 1 ≤ 4) hB_le hD_le (by norm_num) (by norm_num)
      hconst (fun d hd => by
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
        exact hBcov ω hω)
  let r₁ := r₁' + r_A
  let captured := F'.image (tripleCoord i₁)
  refine ⟨F₁, r₁, captured, hFsub, by dsimp only [r₁]; omega, hFdiff, ?_,
    fun x hx => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
      exact hRiso_sub (tripleCoord_mem (hW_iso ω (hF'sub hω)) i₁),
    ?_, fun x hx => ?_⟩
  · have hs_le : (2 : ℝ) * s ^ (3 : ℝ) ≤ s ^ (4 : ℝ) := by
      have h2s : (2 : ℝ) ≤ s := by linarith
      calc (2 : ℝ) * s ^ (3 : ℝ) ≤ s ^ (1 : ℝ) * s ^ (3 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h2s (by positivity)
        _ = s ^ (4 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    have h1r : (r_A : ℝ) ≤ s ^ (3 : ℝ) * (r_A : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_rpow hs1.le (by norm_num))
    calc (r₁ : ℝ) = (r₁' : ℝ) + (r_A : ℝ) := by dsimp only [r₁]; push_cast; ring
      _ ≤ (2 * s ^ (3 : ℝ)) * (r_A : ℝ) := by linarith only [hr1'_le, h1r]
      _ ≤ s ^ (4 : ℝ) * (r_A : ℝ) := mul_le_mul_of_nonneg_right hs_le (Nat.cast_nonneg _)
  · have hfib_cov : F'.card ≤ captured.card * R_S.card ^ 2 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := tripleCoord i₁) (s := F') (t := captured)
        (fun ω hω => Finset.mem_image_of_mem _ hω)]
      calc ∑ x ∈ captured, (F'.filter fun ω => tripleCoord i₁ ω = x).card
          ≤ ∑ _x ∈ captured, R_S.card ^ 2 := Finset.sum_le_sum fun x _ =>
            card_filter_triple_one_coord_le (fun ω hω => by
              have hm := hW_iso ω (hF'sub hω)
              exact ⟨hRiso_sub hm.1, hRiso_sub hm.2.1, hRiso_sub hm.2.2⟩) i₁ x
        _ = captured.card * R_S.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    have hfib_R : (F'.card : ℝ) ≤ (captured.card : ℝ) * (R_S.card : ℝ) ^ 2 := by
        exact_mod_cast hfib_cov
    have hmul : ((c_W / 24) * (R_S.card : ℝ)) * (R_S.card : ℝ) ^ 2 ≤
        (captured.card : ℝ) * (R_S.card : ℝ) ^ 2 := by
      have hre : ((c_W / 24) * (R_S.card : ℝ)) * (R_S.card : ℝ) ^ 2 =
          (c_W / 24) * (R_S.card : ℝ) ^ 3 := by ring
      linarith only [hF'_ge, hfib_R, hre]
    exact le_of_mul_le_mul_right hmul (pow_pos hRpos 2)
  · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
    have hωW : ω ∈ W_iso := hF'sub hω
    have hw₁b : leftValue ω ∈ ballOn F₁ r₁' := hDball (Finset.mem_image_of_mem _ hω)
    have hx₁b : tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈ ballOn F₁ r_A :=
      ballOn_mono hFsub le_rfl (hx₁ ω hωW)
    have herr : tripleCoord i₁ ω - firstLetter ω ∈ ballOn F₁ r₁ := by
      have heq : tripleCoord i₁ ω - firstLetter ω =
          leftValue ω + (tripleCoord i₁ ω - (firstLetter ω + leftValue ω)) := by
        abel
      rw [heq]; exact add_mem_ballOn hw₁b hx₁b
    have hc0 : firstLetter ω ∈ letters + letters := by
      simpa using Finset.add_mem_add (hmem ω hωW).1 hV0
    have heq : tripleCoord i₁ ω = firstLetter ω + (tripleCoord i₁ ω -
      firstLetter ω) := by abel
    rw [heq]; exact Finset.add_mem_add hc0 herr

/-- When `W_light_A` holds at least `(c_W / 12) |R_S|^3` triples with `N(w₁, z₂) < s^{-1.055}
N(w₁)` and `N(w₁, z₃) < s^{-1.055} N(w₁)`, capture `w₁` to cover `(c_W /
  24) |R_S|` elements of
`R_S` inside `letters + letters + B_{r₁}(F₁)`. -/
lemma split_light_left
    {R_S R_iso letters S₁ S₂ F_A : Finset G} {r_A : ℕ}
    {W_iso W_light_A : Finset (G × G × G)} {i₁ i₂ : Fin 3} {c_W C_big s : ℝ}
    (hi₁_ne : i₁ ≠ i₂) (hcW : 0 < c_W) (hCbig_pos : 0 < C_big)
    (hCcap_le : 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 12)) * 135 ≤ C_big)
    (h100_le : 100 ≤ C_big) (hs2 : 2 ≤ s) (hrA : 1 ≤ r_A)
    (hCbig_log : C_big * (1 + Real.log s) ≤ s ^ (0.005 : ℝ))
    (hRne : R_S.Nonempty) (hRiso_sub : R_iso ⊆ R_S) (hV0 : (0 : G) ∈ letters)
    (hS₂ne : S₂.Nonempty)
    (hR_le : (R_S.card : ℝ) ≤ s ^ (2 : ℝ))
    (hV_le : (letters.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hS₁_le : (S₁.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hS₂_le : (S₂.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hiso : ∀ x ∈ R_iso, ∀ y ∈ R_iso, x ≠ y → x - y ∉ ballOn F_A (2 * r_A))
    (hW_iso : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso)
    (hWlight_sub : W_light_A ⊆ W_iso)
    (hWlight_ge : (c_W / 12) * (R_S.card : ℝ) ^ 3 ≤ (W_light_A.card : ℝ))
    (firstLetter nextLetter nextPoint lastPoint leftValue rightValue : G × G × G → G)
    (hmem : ∀ ω ∈ W_iso, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
      nextPoint ω ∈ R_S ∧
      lastPoint ω ∈ R_S ∧
      leftValue ω ∈ S₁ ∧ rightValue ω ∈ S₂)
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
    (hden : ∀ ω ∈ W_light_A, s ^ (4.99 : ℝ) ≤
      ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ))
    (hlight : ∀ ω ∈ W_light_A,
      ((W_iso.filter fun t => leftValue t = leftValue ω ∧ nextPoint t =
        nextPoint ω).card : ℝ) <
        s ^ (-1.055 : ℝ) * ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ) ∧
      ((W_iso.filter fun t => leftValue t = leftValue ω ∧ lastPoint t =
        lastPoint ω).card : ℝ) <
        s ^ (-1.055 : ℝ) * ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ)) :
    ∃ (F₁ : Finset G) (r₁ : ℕ) (captured : Finset G),
      F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧
      ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
      (r₁ : ℝ) ≤ s ^ (4 : ℝ) * (r_A : ℝ) ∧
      captured ⊆ R_S ∧
      (c_W / 24) * (R_S.card : ℝ) ≤ (captured.card : ℝ) ∧
      ∀ x ∈ captured, x ∈ letters + letters + ballOn F₁ r₁ := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hRpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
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
  have h100_005 : (100 : ℝ) ≤ s ^ (0.005 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
    calc (100 : ℝ) ≤ C_big * 1 := by linarith only [h100_le]
      _ ≤ C_big * (1 + Real.log s) := mul_le_mul_of_nonneg_left (by linarith) hCbig_pos.le
      _ ≤ s ^ (0.005 : ℝ) := hCbig_log
  let K : ℕ := Nat.ceil (s ^ (0.95 : ℝ))
  have hK1 : 1 ≤ K :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hs0 _)).ne'
  have hK_ge : s ^ (0.95 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * s ^ (0.95 : ℝ) := by
    have hleft := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs0 (0.95 : ℝ)).le
    have hs_one : (1 : ℝ) ≤ s ^ (0.95 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    dsimp only [K]; linarith
  let R_a : Fin 4 → Finset G := fun j =>
    match j with | ⟨0, _⟩ => R_S | ⟨1, _⟩ => R_S | ⟨2, _⟩ => S₂ | ⟨3, _⟩ => R_S
  have hRa_ne : ∀ j : Fin 4, (R_a j).Nonempty := fun j => by fin_cases j <;> simpa [R_a]
  have hRa_le3 : ∀ j : Fin 4, ((R_a j).card : ℝ) ≤ s ^ (3 : ℝ) := fun j => by
    fin_cases j
    · exact hR_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    · exact hR_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    · exact hS₂_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    · exact hR_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
  let side : Fin 4 → Bool := fun j =>
    match j with
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => true
    | ⟨2, _⟩ => false
    | ⟨3, _⟩ => false
  let r_d : ↥R_S := ⟨hRne.choose, hRne.choose_spec⟩
  let s2_d : ↥S₂ := ⟨hS₂ne.choose, hS₂ne.choose_spec⟩
  let a_map (ω : G × G × G) (j : Fin 4) : ↥(R_a j) :=
    match j with
    | ⟨0, _⟩ => ⟨if ω ∈ W_iso then nextPoint ω else r_d.val, by
        split_ifs with h
        · exact (hmem ω h).2.2.1
        · exact r_d.prop⟩
    | ⟨1, _⟩ => ⟨if ω ∈ W_iso then lastPoint ω else r_d.val, by
        split_ifs with h
        · exact (hmem ω h).2.2.2.1
        · exact r_d.prop⟩
    | ⟨2, _⟩ => ⟨if ω ∈ W_iso then rightValue ω else s2_d.val, by
        split_ifs with h
        · exact (hmem ω h).2.2.2.2.2
        · exact s2_d.prop⟩
    | ⟨3, _⟩ => ⟨if ω ∈ W_iso then tripleCoord (thirdCoord i₁ i₂) ω else r_d.val, by
        split_ifs with h
        · exact hRiso_sub (tripleCoord_mem (hW_iso ω h) (thirdCoord i₁ i₂))
        · exact r_d.prop⟩
  have hsum_id : ∀ ω ∈ W_light_A,
      leftValue ω - ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a_map ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a_map ω j).val)) ∈
        ballOn F_A (4 * r_A) := by
    intro ω hω
    have hωW : ω ∈ W_iso := hWlight_sub hω
    have ht : (Finset.univ.filter fun j : Fin 4 => side j = true) = {0, 1} := by
      ext j; fin_cases j <;> decide
    have hf : (Finset.univ.filter fun j : Fin 4 => side j = false) = {2, 3} := by
      ext j; fin_cases j <;> decide
    rw [ht, hf, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [a_map, hωW, ↓reduceIte]
    have halg : leftValue ω -
        ((nextPoint ω + lastPoint ω) - (rightValue ω + tripleCoord (thirdCoord i₁ i₂) ω)) =
        ((ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
          lastPoint ω)) -
        ((tripleCoord i₁ ω - (firstLetter ω + leftValue ω)) +
          (tripleCoord i₂ ω - (nextLetter ω + rightValue ω))) := by
      rw [← tripleCoord_sum_distinct hi₁_ne ω]; abel
    rw [halg, show 4 * r_A = 2 * r_A + (r_A + r_A) by omega]
    exact sub_mem_ballOn (hsumW ω hωW) (add_mem_ballOn (hx₁ ω hωW) (hx₂ ω hωW))
  have hrat : ∀ ω ∈ W_light_A, ∀ (b : Bool) (J : Finset (Fin 4)), J.Nonempty →
      (∀ j ∈ J, side j = b) →
      ((W_iso.filter fun t => leftValue t = leftValue ω ∧
          ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) /
        ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ) ≤
        1 * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R_a j).card : ℝ) := by
    intro ω hω b J hJne hJside
    have hωW : ω ∈ W_iso := hWlight_sub hω
    have hden_ge := hden ω hω
    have hden_pos : (0 : ℝ) < ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hs0 _) hden_ge
    rw [one_mul]
    have hKR : s ^ (-1.05 : ℝ) ≤ (K : ℝ) / (R_S.card : ℝ) := by
      rw [le_div_iff₀ hRpos]
      calc s ^ (-1.05 : ℝ) * (R_S.card : ℝ)
          ≤ s ^ (-1.05 : ℝ) * s ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hR_le (by positivity)
        _ = s ^ (0.95 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ (K : ℝ) := hK_ge
    have hKS₂ : s ^ (-0.0501 : ℝ) ≤ (K : ℝ) / (S₂.card : ℝ) := by
      rw [le_div_iff₀ hS₂pos]
      calc s ^ (-0.0501 : ℝ) * (S₂.card : ℝ)
          ≤ s ^ (-0.0501 : ℝ) * s ^ (1.0001 : ℝ) :=
            mul_le_mul_of_nonneg_left hS₂_le (by positivity)
        _ = s ^ (0.95 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ (K : ℝ) := hK_ge
    cases b
    · have hJsub : J ⊆ {2, 3} := fun j hj => by
        have h :=
            hJside j hj; fin_cases j <;>
            (dsimp only [side] at h; first | exact absurd h (by decide) | simp)
      have hJc : J.card ≤ 2 := (Finset.card_le_card hJsub).trans (by decide)
      have hJpos := Finset.card_pos.mpr hJne
      rcases (show J = {2} ∨ J = {3} ∨ J = {2, 3} by
        have hmem23 : ∀ x ∈ J, x = 2 ∨ x = 3 := fun x hx => by
          have := hJsub hx; simpa using this
        by_cases hs_one : (2 : Fin 4) ∈ J <;> by_cases hJ_mem : (3 : Fin 4) ∈ J
        · right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨hmem23 x, fun hx => by rcases hx with rfl | rfl <;> assumption⟩
        · left; ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => (hmem23 x hx).resolve_right (fun h => hJ_mem (h ▸ hx)), fun h =>
            h ▸ hs_one⟩
        · right; left; ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => (hmem23 x hx).resolve_left (fun h => hs_one (h ▸ hx)), fun h =>
            h ▸ hJ_mem⟩
        · obtain ⟨x, hx⟩ := hJne; rcases hmem23 x hx with rfl | rfl <;> contradiction) with
          rfl | rfl | rfl
      · rw [Finset.card_singleton, pow_one, Finset.prod_singleton]
        change _ ≤ (K : ℝ) / (S₂.card : ℝ)
        have hnum : (W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({2} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card ≤
            letters.card * letters.card * R_S.card := by
          refine (Finset.card_le_card ?_).trans
            (card_filter_w1_w2_le hi₁_ne hRiso_sub hiso hW_iso (fun t ht => (hmem t ht).1)
              (fun t ht => (hmem t ht).2.1) hx₁ hx₂ (leftValue ω) (rightValue ω))
          intro t ht; obtain ⟨htW, hw1, ha⟩ := Finset.mem_filter.mp ht
          have hv := congrArg Subtype.val (ha ⟨2, by simp⟩)
          simp only [a_map, htW, hωW, ↓reduceIte] at hv
          exact Finset.mem_filter.mpr ⟨htW, hw1, hv⟩
        have hnumR : ((W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({2} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            s ^ (4.0002 : ℝ) := by
          have hc : ((W_iso.filter fun t => leftValue t = leftValue ω ∧
              ∀ j : ↥({2} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
              (letters.card : ℝ) * (letters.card : ℝ) * (R_S.card : ℝ) := by
            exact_mod_cast hnum
          calc _ ≤ s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) * s ^ (2 : ℝ) :=
                hc.trans (mul_le_mul (mul_le_mul hV_le hV_le (by positivity) (by positivity))
                  hR_le (by positivity) (by positivity))
            _ = s ^ (4.0002 : ℝ) := by
                rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
        calc _ ≤ s ^ (4.0002 : ℝ) / s ^ (4.99 : ℝ) :=
              div_le_div₀ (by positivity) hnumR (Real.rpow_pos_of_pos hs0 _) hden_ge
          _ = s ^ (-0.9898 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
          _ ≤ s ^ (-0.0501 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
          _ ≤ (K : ℝ) / (S₂.card : ℝ) := hKS₂
      · rw [Finset.card_singleton, pow_one, Finset.prod_singleton]
        change _ ≤ (K : ℝ) / (R_S.card : ℝ)
        have hnum : (W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({3} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card ≤
            letters.card * R_S.card := by
          refine (Finset.card_le_card ?_).trans
            (card_filter_w1_x3_le hi₁_ne hRiso_sub hiso hW_iso (fun t ht => (hmem t ht).1)
              hx₁ (leftValue ω) (tripleCoord (thirdCoord i₁ i₂) ω))
          intro t ht; obtain ⟨htW, hw1, ha⟩ := Finset.mem_filter.mp ht
          have hv := congrArg Subtype.val (ha ⟨3, by simp⟩)
          simp only [a_map, htW, hωW, ↓reduceIte] at hv
          exact Finset.mem_filter.mpr ⟨htW, hw1, hv⟩
        have hnumR : ((W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({3} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            s ^ (3.0001 : ℝ) := by
          have hc : ((W_iso.filter fun t => leftValue t = leftValue ω ∧
              ∀ j : ↥({3} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
              (letters.card : ℝ) * (R_S.card : ℝ) := by exact_mod_cast hnum
          calc _ ≤ s ^ (1.0001 : ℝ) * s ^ (2 : ℝ) :=
                hc.trans (mul_le_mul hV_le hR_le (by positivity) (by positivity))
            _ = s ^ (3.0001 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        calc _ ≤ s ^ (3.0001 : ℝ) / s ^ (4.99 : ℝ) :=
              div_le_div₀ (by positivity) hnumR (Real.rpow_pos_of_pos hs0 _) hden_ge
          _ = s ^ (-1.9899 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
          _ ≤ s ^ (-1.05 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
          _ ≤ (K : ℝ) / (R_S.card : ℝ) := hKR
      · rw [Finset.card_pair (by decide), Finset.prod_pair (by decide)]
        change _ ≤ (K : ℝ) ^ 2 / ((S₂.card : ℝ) * (R_S.card : ℝ))
        have hnum : (W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({2, 3} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card ≤
            letters.card * letters.card := by
          refine (Finset.card_le_card ?_).trans
            (card_filter_w1_w2_x3_le hi₁_ne hiso hW_iso (fun t ht => (hmem t ht).1)
              (fun t ht => (hmem t ht).2.1) hx₁ hx₂ (leftValue ω) (rightValue ω)
              (tripleCoord (thirdCoord i₁ i₂) ω))
          intro t ht; obtain ⟨htW, hw1, ha⟩ := Finset.mem_filter.mp ht
          have hcongr := congrArg Subtype.val (ha ⟨2, by simp⟩)
          have hcongr' := congrArg Subtype.val (ha ⟨3, by simp⟩)
          simp only [a_map, htW, hωW, ↓reduceIte] at hcongr hcongr'
          exact Finset.mem_filter.mpr ⟨htW, hw1, hcongr, hcongr'⟩
        have hnumR : ((W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({2, 3} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            s ^ (2.0002 : ℝ) := by
          have hc : ((W_iso.filter fun t => leftValue t = leftValue ω ∧
              ∀ j : ↥({2, 3} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
              (letters.card : ℝ) * (letters.card : ℝ) := by exact_mod_cast hnum
          calc _ ≤ s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) :=
                hc.trans (mul_le_mul hV_le hV_le (by positivity) (by positivity))
            _ = s ^ (2.0002 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        have hRHS : s ^ (-1.1001 : ℝ) ≤
            (K : ℝ) ^ 2 / ((S₂.card : ℝ) * (R_S.card : ℝ)) := by
          have hprod := mul_le_mul hKS₂ hKR (by positivity) (by positivity)
          calc s ^ (-1.1001 : ℝ) = s ^ (-0.0501 : ℝ) * s ^ (-1.05 : ℝ) := by
                rw [← Real.rpow_add hs0]; norm_num
            _ ≤ ((K : ℝ) / (S₂.card : ℝ)) * ((K : ℝ) / (R_S.card : ℝ)) := hprod
            _ = (K : ℝ) ^ 2 / ((S₂.card : ℝ) * (R_S.card : ℝ)) := by ring
        calc _ ≤ s ^ (2.0002 : ℝ) / s ^ (4.99 : ℝ) :=
              div_le_div₀ (by positivity) hnumR (Real.rpow_pos_of_pos hs0 _) hden_ge
          _ = s ^ (-2.9898 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
          _ ≤ s ^ (-1.1001 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
          _ ≤ (K : ℝ) ^ 2 / ((S₂.card : ℝ) * (R_S.card : ℝ)) := hRHS
    · have hJsub : J ⊆ {0, 1} := fun j hj => by
        have h :=
            hJside j hj; fin_cases j <;>
            (dsimp only [side] at h; first | exact absurd h (by decide) | simp)
      rcases (show J = {0} ∨ J = {1} ∨ J = {0, 1} by
        have hmem01 : ∀ x ∈ J, x = 0 ∨ x = 1 := fun x hx => by
          have := hJsub hx; simpa using this
        by_cases hJ_mem' : (0 : Fin 4) ∈ J <;> by_cases hleft : (1 : Fin 4) ∈ J
        · right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨hmem01 x, fun hx => by rcases hx with rfl | rfl <;> assumption⟩
        · left; ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => (hmem01 x hx).resolve_right (fun h => hleft (h ▸ hx)), fun h =>
            h ▸ hJ_mem'⟩
        · right; left; ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => (hmem01 x hx).resolve_left (fun h => hJ_mem' (h ▸ hx)), fun h =>
            h ▸ hleft⟩
        · obtain ⟨x, hx⟩ := hJne; rcases hmem01 x hx with rfl | rfl <;> contradiction) with
          rfl | rfl | rfl
      · rw [Finset.card_singleton, pow_one, Finset.prod_singleton]
        change _ ≤ (K : ℝ) / (R_S.card : ℝ)
        have hsub : (W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({0} : Finset (Fin 4)), a_map t j.val = a_map ω j.val) ⊆
            W_iso.filter fun t => leftValue t = leftValue ω ∧ nextPoint t = nextPoint ω := by
          intro t ht; obtain ⟨htW, hw1, ha⟩ := Finset.mem_filter.mp ht
          have hv := congrArg Subtype.val (ha ⟨0, by simp⟩)
          simp only [a_map, htW, hωW, ↓reduceIte] at hv
          exact Finset.mem_filter.mpr ⟨htW, hw1, hv⟩
        have hleR : ((W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({0} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            ((W_iso.filter fun t => leftValue t = leftValue ω ∧ nextPoint t =
              nextPoint ω).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hlt := (div_le_iff₀ hden_pos).mpr (hleR.trans (hlight ω hω).1.le)
        exact hlt.trans ((Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)).trans hKR)
      · rw [Finset.card_singleton, pow_one, Finset.prod_singleton]
        change _ ≤ (K : ℝ) / (R_S.card : ℝ)
        have hsub : (W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({1} : Finset (Fin 4)), a_map t j.val = a_map ω j.val) ⊆
            W_iso.filter fun t => leftValue t = leftValue ω ∧ lastPoint t = lastPoint ω := by
          intro t ht; obtain ⟨htW, hw1, ha⟩ := Finset.mem_filter.mp ht
          have hv := congrArg Subtype.val (ha ⟨1, by simp⟩)
          simp only [a_map, htW, hωW, ↓reduceIte] at hv
          exact Finset.mem_filter.mpr ⟨htW, hw1, hv⟩
        have hleR : ((W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({1} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            ((W_iso.filter fun t => leftValue t = leftValue ω ∧ lastPoint t =
              lastPoint ω).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hlt := (div_le_iff₀ hden_pos).mpr (hleR.trans (hlight ω hω).2.le)
        exact hlt.trans ((Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)).trans hKR)
      · rw [Finset.card_pair (by decide), Finset.prod_pair (by decide)]
        change _ ≤ (K : ℝ) ^ 2 / ((R_S.card : ℝ) * (R_S.card : ℝ))
        have hnum : (W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({0, 1} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card ≤
            12 * letters.card * letters.card := by
          refine (Finset.card_le_card ?_).trans
            (card_filter_z2_z3_le (fun t ht => (hmem t ht).1) (fun t ht => (hmem t ht).2.1)
              hfib (nextPoint ω) (lastPoint ω))
          intro t ht; obtain ⟨htW, _, ha⟩ := Finset.mem_filter.mp ht
          have hcongr := congrArg Subtype.val (ha ⟨0, by simp⟩)
          have hleft := congrArg Subtype.val (ha ⟨1, by simp⟩)
          simp only [a_map, htW, hωW, ↓reduceIte] at hcongr hleft
          exact Finset.mem_filter.mpr ⟨htW, hcongr, hleft⟩
        have hnumR : ((W_iso.filter fun t => leftValue t = leftValue ω ∧
            ∀ j : ↥({0, 1} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            s ^ (2.0052 : ℝ) := by
          have hc : ((W_iso.filter fun t => leftValue t = leftValue ω ∧
              ∀ j : ↥({0, 1} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
              12 * (letters.card : ℝ) * (letters.card : ℝ) := by exact_mod_cast hnum
          have hconst_le : (12 : ℝ) ≤ s ^ (0.005 : ℝ) :=
              (by norm_num : (12 : ℝ) ≤ 100).trans h100_005
          calc _ ≤ s ^ (0.005 : ℝ) * s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) :=
                hc.trans (mul_le_mul (mul_le_mul hconst_le hV_le (by positivity) (by positivity))
                  hV_le (by positivity) (by positivity))
            _ = s ^ (2.0052 : ℝ) := by
                rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
        have hRHS : s ^ (-2.1 : ℝ) ≤ (K : ℝ) ^ 2 / ((R_S.card : ℝ) * (R_S.card : ℝ)) := by
          have hprod := mul_le_mul hKR hKR (by positivity) (by positivity)
          calc s ^ (-2.1 : ℝ) = s ^ (-1.05 : ℝ) * s ^ (-1.05 : ℝ) := by
                rw [← Real.rpow_add hs0]; norm_num
            _ ≤ ((K : ℝ) / (R_S.card : ℝ)) * ((K : ℝ) / (R_S.card : ℝ)) := hprod
            _ = (K : ℝ) ^ 2 / ((R_S.card : ℝ) * (R_S.card : ℝ)) := by ring
        calc _ ≤ s ^ (2.0052 : ℝ) / s ^ (4.99 : ℝ) :=
              div_le_div₀ (by positivity) hnumR (Real.rpow_pos_of_pos hs0 _) hden_ge
          _ = s ^ (-2.9848 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
          _ ≤ s ^ (-2.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
          _ ≤ (K : ℝ) ^ 2 / ((R_S.card : ℝ) * (R_S.card : ℝ)) := hRHS
  let ρ : ℝ := (W_light_A.card : ℝ) / (W_iso.card : ℝ)
  have hWpos : (0 : ℝ) < (W_iso.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hWne)
  have hρ_ge : c_W / 12 ≤ ρ := by
    dsimp only [ρ]; rw [le_div_iff₀ hWpos]
    exact (mul_le_mul_of_nonneg_left hW_card_le (by positivity)).trans hWlight_ge
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_ge
  have hFdens : ρ * (W_iso.card : ℝ) ≤ (W_light_A.card : ℝ) := by
    dsimp only [ρ]; rw [div_mul_cancel₀ _ hWpos.ne']
  obtain ⟨F', B, hF'sub, hF'dens, _, hBcard, hBcov⟩ :=
    insertion_capture_of_unif_subset hWlight_sub hρ_pos hFdens
      leftValue id hK1 hRa_ne side a_map
      (neg_ballOn F_A (4 * r_A)) (C_rat := 1) hsum_id hrat
  have hB_le : (B.card : ℝ) ≤ s ^ (0.96 : ℝ) := by
    have hbig : 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 * 1 / ρ) *
        (3 + 32 * (4 : ℝ) * Real.log s) ≤ s ^ ((0.96 : ℝ) - 0.95) := by
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
      have hlogs_le : (3 : ℝ) + 32 * (4 : ℝ) * Real.log s ≤ 135 * (1 +
        Real.log s) := by linarith
      have hmax_le : max 1 (2 * 1 / ρ) ≤ max 1 (2 / (c_W / 12)) := by
        rw [mul_one]
        exact max_le (le_max_left _ _)
          ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hρ_ge).trans
            (le_max_right _ _))
      have hleft : 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 * 1 / ρ) *
          (3 + 32 * (4 : ℝ) * Real.log s) ≤ C_big * (1 + Real.log s) := by
        calc _ ≤ 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 12)) * (135 * (1 + Real.log s)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (by positivity)) hlogs_le
                (by positivity) (by positivity)
          _ = (64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 12)) * 135) * (1 + Real.log s) := by
              ring
          _ ≤ C_big * (1 + Real.log s) :=
              mul_le_mul_of_nonneg_right hCcap_le (by linarith)
      exact hleft.trans (hCbig_log.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
    exact hBcard.trans (capture_basis_le_rpow hs2 (by positivity) (by norm_num) hRa_ne hRa_le3
      hK_le hbig)
  have hF'_ge : (c_W / 24) * (R_S.card : ℝ) ^ 3 ≤ (F'.card : ℝ) := by
    have hhalf : (ρ / 2) * (W_iso.card : ℝ) = (1 / 2 : ℝ) * (W_light_A.card : ℝ) := by
      calc (ρ / 2) * (W_iso.card : ℝ) = (1 / 2 : ℝ) * (ρ * (W_iso.card : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (W_light_A.card : ℝ) := by
            dsimp only [ρ]; rw [div_mul_cancel₀ _ hWpos.ne']
    have hre : (c_W / 24) * (R_S.card : ℝ) ^ 3 =
        (1 / 2 : ℝ) * ((c_W / 12) * (R_S.card : ℝ) ^ 3) := by
      ring
    linarith only [hF'dens, hhalf, hWlight_ge, hre]
  exact cover_light_left hs2 hrA h100_005 hRne hRiso_sub hV0 hS₁_le hW_iso
    (hF'sub.trans hWlight_sub) hF'_ge firstLetter leftValue
    (fun ω hω => ⟨(hmem ω hω).1, (hmem ω hω).2.2.2.2.1⟩) hx₁ hB_le hBcov

end OutputSplit

end TripleSums
