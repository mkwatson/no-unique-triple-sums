/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Tactic

/-!
We prove a split form of the Caro–Wei bound that allows a succession of exceptional sets.
(Section 3 of the paper.)
-/

public section

namespace TripleSums

open Finset

open scoped Classical in
/-- A bound for the sum of reciprocal degrees when every independent triple meets one of the
prescribed exceptional sets. -/
lemma greedy_split_caro_wei {α : Type*} [DecidableEq α]
    (B T' : Finset α) (hBne : B.Nonempty) (adj : α → α → Prop)
    (degN degT : α → ℕ) (M_exc : ℕ) {η_deg : ℝ} (hη0 : 0 < η_deg) (hη1 : η_deg < 1)
    (hdegT_ub : ∀ x ∈ T', (T'.filter fun u => u ≠ x ∧ adj x u).card ≤ degT x)
    (hdegT_le : ∀ x ∈ T', degT x ≤ T'.card)
    (hdeg_T : ∀ x ∈ T', (1 - η_deg) * (B.card : ℝ) + (degT x : ℝ) ≤ (degN x : ℝ))
    (E₁ : Finset α) (hE₁c : E₁.card ≤ M_exc)
    (E₂ : α → Finset α) (hE₂c : ∀ x₁ ∈ T', (E₂ x₁).card ≤ M_exc)
    (E₃ : α → α → Finset α) (hE₃c : ∀ x₁ ∈ T', ∀ x₂ ∈ T',
      (E₃ x₁ x₂).card ≤ M_exc)
    (hforb : ∀ x₁ ∈ T', ∀ x₂ ∈ T', ∀ x₃ ∈ T',
      x₁ ∉ E₁ → x₂ ∉ E₂ x₁ → x₃ ∉ E₃ x₁ x₂ →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → adj x₁ x₂ ∨
        adj x₁ x₃ ∨ adj x₂ x₃) :
    ∑ x ∈ T', (1 : ℝ) / (degN x : ℝ) ≤
      (2 / (1 - η_deg)) * ((T'.card : ℝ) / ((B.card + T'.card : ℕ) : ℝ)) +
        ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (B.card : ℝ)) := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hBne
  have h1mη : 0 < 1 - η_deg := by linarith only [hη1]
  have hdegN_pos (x : α) (hx : x ∈ T') : (0 : ℝ) < (degN x : ℝ) := by
    have hdegSpec := hdeg_T x hx
    have hcardη_pos : 0 < (1 - η_deg) * (B.card : ℝ) := mul_pos h1mη hBpos
    linarith only [hdegSpec, hcardη_pos, Nat.cast_nonneg (α := ℝ) (degT x)]
  have hlow_inv (x : α) (hx : x ∈ T') :
      (1 : ℝ) / (degN x : ℝ) ≤ 1 / ((1 - η_deg) * (B.card : ℝ)) := by
    have hdegSpec := hdeg_T x hx
    exact one_div_le_one_div_of_le (mul_pos h1mη hBpos)
      (by linarith only [hdegSpec, Nat.cast_nonneg (α := ℝ) (degT x)])
  have hcharge_exc (S : Finset α) (hS : S ⊆ T') (hSc : S.card ≤ M_exc) :
      ∑ x ∈ S, (1 : ℝ) / (degN x : ℝ) ≤ (M_exc : ℝ) / ((1 -
        η_deg) * (B.card : ℝ)) := by
    calc ∑ x ∈ S, (1 : ℝ) / (degN x : ℝ)
        ≤ ∑ _x ∈ S, (1 : ℝ) / ((1 - η_deg) * (B.card : ℝ)) :=
          sum_le_sum fun x hx => hlow_inv x (hS hx)
      _ = (S.card : ℝ) / ((1 - η_deg) * (B.card : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (M_exc : ℝ) / ((1 - η_deg) * (B.card : ℝ)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hSc) (mul_pos h1mη hBpos).le
  have hcharge_nbhd (Rem : Finset α) (hRem : Rem ⊆ T') (x₀ : α) (hx₀ : x₀ ∈ Rem)
      (hmin : ∀ x ∈ Rem, degN x₀ ≤ degN x) :
      let N0 := Rem.filter fun x => x = x₀ ∨ adj x₀ x
      ∑ x ∈ N0, (1 : ℝ) / (degN x : ℝ) ≤
        (1 / (1 - η_deg)) * ((T'.card : ℝ) / ((B.card + T'.card : ℕ) : ℝ)) +
          1 / ((1 - η_deg) * (B.card : ℝ)) := by
    intro N0
    have hN0_le : N0.card ≤ degT x₀ + 1 := by
      have hsub : N0 ⊆ insert x₀ (T'.filter fun u => u ≠ x₀ ∧ adj x₀ u) := by
        intro x hx
        obtain ⟨hxR, rfl | hadj⟩ := mem_filter.mp hx
        · exact mem_insert_self x _
        · by_cases hx0 : x = x₀
          · rw [hx0]; exact mem_insert_self x₀ _
          · exact mem_insert_of_mem (mem_filter.mpr ⟨hRem hxR, hx0, hadj⟩)
      exact ((card_le_card hsub).trans (card_insert_le _ _)).trans
        (Nat.add_le_add_right (hdegT_ub x₀ (hRem hx₀)) 1)
    have hden_ge : (1 - η_deg) * (B.card : ℝ) + (degT x₀ : ℝ) ≤ (degN x₀ : ℝ) :=
      hdeg_T x₀ (hRem hx₀)
    have hden_pos : 0 < (1 - η_deg) * (B.card : ℝ) + (degT x₀ : ℝ) :=
      add_pos_of_pos_of_nonneg (mul_pos h1mη hBpos) (Nat.cast_nonneg _)
    have hmono_u : (degT x₀ : ℝ) / ((B.card : ℝ) + (degT x₀ : ℝ)) ≤
        (T'.card : ℝ) / ((B.card + T'.card : ℕ) : ℝ) := by
      push_cast
      rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hBpos (Nat.cast_nonneg _))
        (add_pos_of_pos_of_nonneg hBpos (Nat.cast_nonneg _))]
      have hle : (degT x₀ : ℝ) ≤ (T'.card :
        ℝ) := by exact_mod_cast hdegT_le x₀ (hRem hx₀)
      nlinarith only [hle, hBpos]
    have hstep1 : (degT x₀ : ℝ) / ((1 - η_deg) * (B.card : ℝ) + (degT x₀ : ℝ)) ≤
        (1 / (1 - η_deg)) * ((T'.card : ℝ) / ((B.card + T'.card : ℕ) : ℝ)) := by
      have hge : (1 - η_deg) * ((B.card : ℝ) + (degT x₀ : ℝ)) ≤
          (1 - η_deg) * (B.card : ℝ) + (degT x₀ : ℝ) := by
        have : (1 - η_deg) * (degT x₀ : ℝ) ≤ (degT x₀ : ℝ) :=
          mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [hη0])
        linarith only [this]
      calc
        (degT x₀ : ℝ) / ((1 - η_deg) * (B.card : ℝ) + (degT x₀ : ℝ))
            ≤ (degT x₀ : ℝ) / ((1 - η_deg) * ((B.card : ℝ) + (degT x₀ : ℝ))) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (mul_pos h1mη (add_pos_of_pos_of_nonneg hBpos (Nat.cast_nonneg _))) hge
        _ = (1 / (1 - η_deg)) * ((degT x₀ : ℝ) / ((B.card : ℝ) + (degT x₀ : ℝ))) := by
          field_simp [h1mη.ne', (add_pos_of_pos_of_nonneg hBpos (Nat.cast_nonneg _)).ne']
        _ ≤ (1 / (1 - η_deg)) * ((T'.card : ℝ) / ((B.card + T'.card : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hmono_u (one_div_pos.mpr h1mη).le
    have hstep2 : (1 : ℝ) / ((1 - η_deg) * (B.card : ℝ) + (degT x₀ : ℝ)) ≤
        1 / ((1 - η_deg) * (B.card : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos h1mη hBpos)
        (by linarith only [Nat.cast_nonneg (α := ℝ) (degT x₀)])
    calc
      ∑ x ∈ N0, (1 : ℝ) / (degN x : ℝ)
          ≤ ∑ _x ∈ N0, (1 : ℝ) / (degN x₀ : ℝ) :=
        sum_le_sum fun x hx => one_div_le_one_div_of_le
          (hdegN_pos x₀ (hRem hx₀)) (by exact_mod_cast hmin x (mem_filter.mp hx).1)
      _ = (N0.card : ℝ) / (degN x₀ : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ((degT x₀ : ℝ) + 1) / ((1 - η_deg) * (B.card : ℝ) + (degT x₀ : ℝ)) := by
        have hcardN0_le : (N0.card : ℝ) ≤ (degT x₀ : ℝ) + 1 := by exact_mod_cast hN0_le
        exact (div_le_div_of_nonneg_right hcardN0_le (hdegN_pos x₀ (hRem hx₀)).le).trans
          (div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge)
      _ = (degT x₀ : ℝ) / ((1 - η_deg) * (B.card : ℝ) + (degT x₀ : ℝ)) +
            1 / ((1 - η_deg) * (B.card : ℝ) + (degT x₀ : ℝ)) := add_div _ _ _
      _ ≤ (1 / (1 - η_deg)) * ((T'.card : ℝ) / ((B.card + T'.card : ℕ) : ℝ)) +
            1 / ((1 - η_deg) * (B.card : ℝ)) := add_le_add hstep1 hstep2
  let R₁ := T' \ E₁
  have hsplit1 : ∑ x ∈ T', (1 : ℝ) / (degN x : ℝ) =
      (∑ x ∈ T' ∩ E₁, (1 : ℝ) / (degN x : ℝ)) + ∑ x ∈ R₁,
        (1 : ℝ) / (degN x : ℝ) := by
    rw [← sum_union (disjoint_sdiff_self_right.mono_left inter_subset_right)]
    have heq : (T' ∩ E₁) ∪ R₁ = T' := by
      ext x; simp only [R₁, mem_union, mem_inter, mem_sdiff]; tauto
    rw [heq]
  have hE1_sum : ∑ x ∈ T' ∩ E₁, (1 : ℝ) / (degN x : ℝ) ≤
      (M_exc : ℝ) / ((1 - η_deg) * (B.card : ℝ)) :=
    hcharge_exc (T' ∩ E₁) inter_subset_left ((card_le_card inter_subset_right).trans hE₁c)
  have hR1_sum : ∑ x ∈ R₁, (1 : ℝ) / (degN x : ℝ) ≤
      (2 / (1 - η_deg)) * ((T'.card : ℝ) / ((B.card + T'.card : ℕ) : ℝ)) +
        ((2 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (B.card : ℝ)) := by
    rcases R₁.eq_empty_or_nonempty with hR1e | hR1ne
    · rw [hR1e, sum_empty]
      exact add_nonneg (mul_nonneg (div_nonneg (by norm_num) h1mη.le)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (div_nonneg (Nat.cast_nonneg _) (mul_pos h1mη hBpos).le)
    obtain ⟨x₁, hx₁R1, hx₁_min⟩ := R₁.exists_min_image degN hR1ne
    let N1 := R₁.filter fun x => x = x₁ ∨ adj x₁ x
    have hN1_sum := hcharge_nbhd R₁ sdiff_subset x₁ hx₁R1 hx₁_min
    let R₂ := (R₁ \ N1) \ E₂ x₁
    have hR1_split : ∑ x ∈ R₁, (1 : ℝ) / (degN x : ℝ) =
        (∑ x ∈ N1, (1 : ℝ) / (degN x : ℝ)) +
        (∑ x ∈ (R₁ \ N1) ∩ E₂ x₁, (1 : ℝ) / (degN x : ℝ)) +
        ∑ x ∈ R₂, (1 : ℝ) / (degN x : ℝ) := by
      have hR₁_mem : (∑ x ∈ R₁, (1 : ℝ) / (degN x : ℝ)) =
          (∑ x ∈ N1, (1 : ℝ) / (degN x : ℝ)) + ∑ x ∈ R₁ \ N1,
            (1 : ℝ) / (degN x : ℝ) := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset _ _)]
      have hR₁_mem' : (∑ x ∈ R₁ \ N1, (1 : ℝ) / (degN x : ℝ)) =
          (∑ x ∈ (R₁ \ N1) ∩ E₂ x₁, (1 : ℝ) / (degN x : ℝ)) +
          ∑ x ∈ R₂, (1 : ℝ) / (degN x : ℝ) := by
        rw [← sum_union (disjoint_sdiff_self_right.mono_left inter_subset_right)]
        have heq : ((R₁ \ N1) ∩ E₂ x₁) ∪ R₂ = R₁ \ N1 := by
          ext x; simp only [R₂, mem_union, mem_inter, mem_sdiff]; tauto
        rw [heq]
      linarith only [hR₁_mem, hR₁_mem']
    have hE2_sum : ∑ x ∈ (R₁ \ N1) ∩ E₂ x₁, (1 : ℝ) / (degN x : ℝ) ≤
        (M_exc : ℝ) / ((1 - η_deg) * (B.card : ℝ)) :=
      hcharge_exc _ (inter_subset_left.trans (sdiff_subset.trans sdiff_subset))
        ((card_le_card inter_subset_right).trans (hE₂c x₁ (sdiff_subset hx₁R1)))
    have hR2_sum : ∑ x ∈ R₂, (1 : ℝ) / (degN x : ℝ) ≤
        (1 / (1 - η_deg)) * ((T'.card : ℝ) / ((B.card + T'.card : ℕ) : ℝ)) +
          ((M_exc + 1 : ℕ) : ℝ) / ((1 - η_deg) * (B.card : ℝ)) := by
      rcases R₂.eq_empty_or_nonempty with hR2e | hR2ne
      · rw [hR2e, sum_empty]
        exact add_nonneg (mul_nonneg (one_div_pos.mpr h1mη).le
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (div_nonneg (Nat.cast_nonneg _) (mul_pos h1mη hBpos).le)
      obtain ⟨x₂, hx₂R2, hx₂_min⟩ := R₂.exists_min_image degN hR2ne
      let N2 := R₂.filter fun x => x = x₂ ∨ adj x₂ x
      have hR2_subT' : R₂ ⊆ T' := sdiff_subset.trans (sdiff_subset.trans sdiff_subset)
      have hN2_sum := hcharge_nbhd R₂ hR2_subT' x₂ hx₂R2 hx₂_min
      have hR2_rem_sub : R₂ \ N2 ⊆ E₃ x₁ x₂ := by
        intro x₃ hx₃
        by_contra hx₃Not
        obtain ⟨hx₃R2, hx₃NotN2⟩ := mem_sdiff.mp hx₃
        have hx₁T' : x₁ ∈ T' := (mem_sdiff.mp hx₁R1).1
        have hx₁NotE1 : x₁ ∉ E₁ := (mem_sdiff.mp hx₁R1).2
        have hx₂R1N1 : x₂ ∈ R₁ \ N1 := (mem_sdiff.mp hx₂R2).1
        have hx₂NotE2 : x₂ ∉ E₂ x₁ := (mem_sdiff.mp hx₂R2).2
        have hx₂T' : x₂ ∈ T' := hR2_subT' hx₂R2
        have hx₃T' : x₃ ∈ T' := hR2_subT' hx₃R2
        have hx₃R1N1 : x₃ ∈ R₁ \ N1 := (mem_sdiff.mp hx₃R2).1
        have hne12 : x₁ ≠ x₂ := fun h =>
          (mem_sdiff.mp hx₂R1N1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx₂R1N1).1, .inl h.symm⟩)
        have hne13 : x₁ ≠ x₃ := fun h =>
          (mem_sdiff.mp hx₃R1N1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx₃R1N1).1, .inl h.symm⟩)
        have hne23 : x₂ ≠ x₃ := fun h =>
          hx₃NotN2 (mem_filter.mpr ⟨hx₃R2, .inl h.symm⟩)
        have hno12 : ¬ adj x₁ x₂ := fun h =>
          (mem_sdiff.mp hx₂R1N1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx₂R1N1).1, .inr h⟩)
        have hno13 : ¬ adj x₁ x₃ := fun h =>
          (mem_sdiff.mp hx₃R1N1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx₃R1N1).1, .inr h⟩)
        have hno23 : ¬ adj x₂ x₃ := fun h =>
          hx₃NotN2 (mem_filter.mpr ⟨hx₃R2, .inr h⟩)
        rcases hforb x₁ hx₁T' x₂ hx₂T' x₃ hx₃T' hx₁NotE1 hx₂NotE2 hx₃Not
            hne12 hne13 hne23 with h | h | h
        · exact hno12 h
        · exact hno13 h
        · exact hno23 h
      have hE3_sum : ∑ x ∈ R₂ \ N2, (1 : ℝ) / (degN x : ℝ) ≤
          (M_exc : ℝ) / ((1 - η_deg) * (B.card : ℝ)) :=
        hcharge_exc (R₂ \ N2) (sdiff_subset.trans hR2_subT')
          ((card_le_card hR2_rem_sub).trans (hE₃c x₁ (sdiff_subset hx₁R1) x₂
            (hR2_subT' hx₂R2)))
      have hsplit2 : (∑ x ∈ R₂, (1 : ℝ) / (degN x : ℝ)) =
          (∑ x ∈ N2, (1 : ℝ) / (degN x : ℝ)) + ∑ x ∈ R₂ \ N2,
            (1 : ℝ) / (degN x : ℝ) := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset _ _)]
      have hcast : ((M_exc + 1 : ℕ) : ℝ) / ((1 - η_deg) * (B.card : ℝ)) =
          1 / ((1 - η_deg) * (B.card : ℝ)) + (M_exc : ℝ) / ((1 -
            η_deg) * (B.card : ℝ)) := by
        push_cast; ring
      linarith only [hsplit2, hN2_sum, hE3_sum, hcast]
    have hcast2 : ((2 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (B.card : ℝ)) =
        1 / ((1 - η_deg) * (B.card : ℝ)) + (M_exc : ℝ) / ((1 - η_deg) * (B.card : ℝ)) +
          ((M_exc + 1 : ℕ) : ℝ) / ((1 - η_deg) * (B.card : ℝ)) := by
      push_cast; ring
    have hfrac2 : (2 / (1 - η_deg)) * ((T'.card : ℝ) / ((B.card + T'.card : ℕ) : ℝ)) =
        (1 / (1 - η_deg)) * ((T'.card : ℝ) / ((B.card + T'.card : ℕ) : ℝ)) +
          (1 / (1 - η_deg)) * ((T'.card : ℝ) / ((B.card + T'.card : ℕ) : ℝ)) := by ring
    linarith only [hR1_split, hN1_sum, hE2_sum, hR2_sum, hcast2, hfrac2]
  have hcast3 : ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (B.card : ℝ)) =
      (M_exc : ℝ) / ((1 - η_deg) * (B.card : ℝ)) +
        ((2 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (B.card : ℝ)) := by
    push_cast; ring
  linarith only [hsplit1, hE1_sum, hR1_sum, hcast3]

end TripleSums
