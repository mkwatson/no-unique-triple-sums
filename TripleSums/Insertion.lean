/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.ColouredWalk

/-!
We insert points into several alphabets and use the resulting weighted count to capture a
family of sums. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section StateSpace

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- State space of `r` lists of length `K` over `R j × Bool`. -/
abbrev State (r K : ℕ) (R : Fin r → Finset G) :=
  (j : Fin r) → Fin K → ↥(R j) × Bool

/-- Sum of all active (`bit = true`) entries in a state. -/
def stateSum {r K : ℕ} {R : Fin r → Finset G} (ξ : State r K R) : G :=
  ∑ j : Fin r, ∑ k : Fin K, if (ξ j k).2 then ((ξ j k).1 : G) else 0

/-- Multiplicity of a group element as the value of `stateSum`. -/
noncomputable def stateWeight {r K : ℕ} {R : Fin r → Finset G} (g : G) : ℕ :=
  (Finset.univ.filter fun ξ : State r K R => stateSum ξ = g).card

omit [AddCommGroup G] [DecidableEq G] in
lemma card_state (r K : ℕ) (R : Fin r → Finset G) :
    Fintype.card (State r K R) = ∏ j : Fin r, (2 * (R j).card) ^ K := by
  simp only [State, Fintype.card_pi, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm ((R j).card) 2]

lemma sum_stateWeight {r K : ℕ} {R : Fin r → Finset G} (A : Finset G) :
    (Finset.univ.filter fun ξ : State r K R => stateSum ξ ∈ A).card =
      ∑ g ∈ A, stateWeight (R := R) (K := K) g := by
  have hmaps : ∀ ξ ∈ Finset.univ.filter (fun ξ : State r K R => stateSum ξ ∈ A),
      stateSum ξ ∈ A := fun _ hξ => (Finset.mem_filter.mp hξ).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold stateWeight
  congr 1
  ext ξ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨by rwa [h], h⟩⟩

lemma sum_stateWeight_image {r K : ℕ} {R : Fin r → Finset G} :
    ∑ g ∈ Finset.univ.image (stateSum (R := R) (K := K)),
      stateWeight (R := R) (K := K) g = Fintype.card (State r K R) := by
  rw [← sum_stateWeight]
  have hall : (Finset.univ.filter fun ξ : State r K R =>
      stateSum ξ ∈ Finset.univ.image (stateSum (R := R) (K := K))) = Finset.univ := by
    ext ξ; simp
  rw [hall, Finset.card_univ]

/-- Overwrite position `p j` in each list `j` to form the left (`b = true`) or right (`b =
false`) endpoint of an insertion edge. -/
def overwrite {r K : ℕ} {R : Fin r → Finset G} (side : Fin r → Bool) (b : Bool)
    (ξ : State r K R) (p : Fin r → Fin K) (u a : (j : Fin r) → ↥(R j)) : State r K R :=
  fun j k =>
    if k = p j then
      if side j = b then (a j, true) else (u j, false)
    else ξ j k

omit [DecidableEq G] in
lemma stateSum_overwrite_sub {r K : ℕ} {R : Fin r → Finset G}
    (side : Fin r →
      Bool) (ξ : State r K R) (p : Fin r → Fin K) (u a : (j : Fin r) → ↥(R j)) :
    stateSum (overwrite side true ξ p u a) - stateSum (overwrite side false ξ p u a) =
      (∑ j ∈ Finset.univ.filter (fun j => side j = true), (a j : G)) -
      (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a j : G)) := by
  unfold stateSum
  rw [← Finset.sum_sub_distrib]
  have hcoord : ∀ j : Fin r,
      (∑ k : Fin K, if (overwrite side true ξ p u a j k).2
          then ((overwrite side true ξ p u a j k).1 : G) else 0) -
      (∑ k : Fin K, if (overwrite side false ξ p u a j k).2
          then ((overwrite side false ξ p u a j k).1 : G) else 0) =
      if side j = true then (a j : G) else -((a j : G)) := by
    intro j
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin K,
        (if (overwrite side true ξ p u a j k).2
            then ((overwrite side true ξ p u a j k).1 : G) else 0) -
        (if (overwrite side false ξ p u a j k).2
            then ((overwrite side false ξ p u a j k).1 : G) else 0) =
        if k = p j then (if side j = true then (a j : G) else -((a j : G))) else 0 := by
      intro k
      by_cases hk : k = p j
      · subst hk
        cases hs : side j <;> simp [overwrite, hs]
      · simp [overwrite, hk]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hcoord]
  have hsplit : ∀ j : Fin r,
      (if side j = true then (a j : G) else -((a j : G))) =
      (if side j = true then (a j : G) else 0) -
      (if side j = false then (a j : G) else 0) := by
    intro j; cases hs : side j <;> simp
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter]

end StateSpace

section SecondMoment

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Single-list normalized density score at slot `j`. -/
noncomputable def slotScore {r K : ℕ} {R : Fin r → Finset G}
    (side : Fin r → Bool) (b : Bool) (j : Fin r) (k : Fin K) (val : ↥(R j))
    (ξj : Fin K → ↥(R j) × Bool) : ℝ :=
  if side j = b then
    if ξj k = (val, true) then 2 * ((R j).card : ℝ) else 0
  else
    if (ξj k).2 = false then 2 else 0

private lemma card_fun_update_fix {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (k : α) (S : Finset β) :
    (Finset.univ.filter fun f : α → β => f k ∈ S).card * Fintype.card β =
      S.card * Fintype.card (α → β) := by
  have heq : (Finset.univ.filter fun f : α → β => f k ∈ S).card =
      S.card * (Fintype.card β) ^ (Fintype.card α - 1) := by
    let F := Finset.univ.filter fun f : α → β => f k ∈ S
    let e : ↥F ≃ ↥S × ({i : α // i ≠ k} → β) :=
      { toFun := fun f => (⟨f.1 k, (Finset.mem_filter.mp f.2).2⟩, fun i => f.1 i.1)
        invFun := fun p =>
          ⟨fun i => if h : i = k then p.1.1 else p.2 ⟨i, h⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        left_inv := fun f => by
          apply Subtype.ext; funext i; by_cases h : i = k <;> simp [h]
        right_inv := fun p =>
          Prod.ext (Subtype.ext (by simp)) (funext fun i => by simp [i.2]) }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fun]
    have hc : Fintype.card {i : α // i ≠ k} = Fintype.card α - 1 := by
      rw [Fintype.card_subtype_compl, show Fintype.card {i : α // i = k} =
        1 from Fintype.card_unique]
    rw [hc]
  rw [heq, Fintype.card_fun]
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨k⟩
  calc S.card * Fintype.card β ^ (Fintype.card α - 1) * Fintype.card β
      = S.card * (Fintype.card β ^ (Fintype.card α - 1) * Fintype.card β) := by ring
    _ = S.card * Fintype.card β ^ Fintype.card α := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]

private lemma card_fun_update_two {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {k₁ k₂ : α} (hne : k₁ ≠ k₂) (S₁ S₂ : Finset β) :
    (Finset.univ.filter fun f : α → β => f k₁ ∈ S₁ ∧ f k₂ ∈ S₂).card *
        (Fintype.card β) ^ 2 =
      S₁.card * S₂.card * Fintype.card (α → β) := by
  let F := Finset.univ.filter fun f : α → β => f k₁ ∈ S₁ ∧ f k₂ ∈ S₂
  let e : ↥F ≃ ↥S₁ × ↥S₂ × ({i : α // i ≠ k₁ ∧ i ≠ k₂} → β) :=
    { toFun := fun f =>
        (⟨f.1 k₁, (Finset.mem_filter.mp f.2).2.1⟩,
         ⟨f.1 k₂, (Finset.mem_filter.mp f.2).2.2⟩, fun i => f.1 i.1)
      invFun := fun p =>
        ⟨fun i => if hi_eq : i = k₁ then p.1.1 else if hi_eq' : i = k₂ then p.2.1.1
          else p.2.2 ⟨i, hi_eq, hi_eq'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hne.symm, p.1.2, p.2.1.2]⟩⟩
      left_inv := fun f => by
        apply Subtype.ext; funext i
        by_cases hi_eq : i = k₁
        · subst hi_eq; simp
        · by_cases hi_eq' : i = k₂
          · subst hi_eq'; simp [hi_eq]
          · simp [hi_eq, hi_eq']
      right_inv := fun p => by
        rcases p with ⟨s₁, s₂, g⟩
        refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (funext fun i => ?_))
        · simp
        · simp [hne.symm]
        · simp [i.2.1, i.2.2] }
  have hcard : F.card = S₁.card * S₂.card * (Fintype.card β) ^ (Fintype.card α - 2) := by
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_fun]
    have hpair : ({i : α // i ≠ k₁ ∧ i ≠ k₂} : Type _) ≃
        ↥((Finset.univ : Finset α) \ {k₁, k₂}) :=
      { toFun :=
        fun i => ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [i.2.1, i.2.2]⟩⟩
        invFun := fun i => ⟨i.1, by
          have := (Finset.mem_sdiff.mp i.2).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
          exact this⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr hpair, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hne]
    ring
  rw [show (Finset.univ.filter fun f : α → β => f k₁ ∈ S₁ ∧ f k₂ ∈ S₂).card =
    F.card from rfl,
    hcard, Fintype.card_fun]
  have hconst_le : 2 ≤ Fintype.card α := by
    have hpair : ({k₁, k₂} : Finset α).card = 2 := Finset.card_pair hne
    have hle := Finset.card_le_univ ({k₁, k₂} : Finset α)
    omega
  calc S₁.card * S₂.card * Fintype.card β ^ (Fintype.card α - 2) * Fintype.card β ^ 2
      = S₁.card * S₂.card * (Fintype.card β ^ (Fintype.card α - 2) * Fintype.card β ^ 2) :=
        by ring
    _ = S₁.card * S₂.card * Fintype.card β ^ Fintype.card α := by
        rw [← pow_add, Nat.sub_add_cancel hconst_le]

omit [AddCommGroup G] in
private lemma sum_slotScore_mul {r K : ℕ} {R : Fin r → Finset G} (hR : ∀ j, (R j).Nonempty)
    (side : Fin r → Bool) (b : Bool) (j : Fin r) (k₁ k₂ : Fin K) (v₁ v₂ : ↥(R j)) :
    ∑ ξj : Fin K → ↥(R j) × Bool,
        slotScore side b j k₁ v₁ ξj * slotScore side b j k₂ v₂ ξj =
      ((2 * (R j).card : ℝ) ^ K) *
        if k₁ = k₂ then
          if side j = b then (if v₁ = v₂ then 2 * ((R j).card : ℝ) else 0) else 2
        else 1 := by
  let β := ↥(R j) × Bool
  have hβcard : Fintype.card β = 2 * (R j).card := by
    simp [β, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]
  have hβpos : (0 : ℝ) < (Fintype.card β : ℝ) := by
    rw [hβcard]; exact_mod_cast Nat.mul_pos (by decide) (Finset.card_pos.mpr (hR j))
  have hfun_card : (Fintype.card (Fin K → β) : ℝ) = (2 * ((R j).card : ℝ)) ^ K := by
    rw [Fintype.card_fun, hβcard, Fintype.card_fin]; push_cast; rfl
  by_cases hside : side j = b
  · by_cases hk : k₁ = k₂
    · subst hk
      by_cases hv : v₁ = v₂
      · subst hv
        have hsum : ∑ ξj : Fin K → β,
            slotScore side b j k₁ v₁ ξj * slotScore side b j k₁ v₁ ξj =
            ((Finset.univ.filter fun ξj : Fin K → β =>
              ξj k₁ ∈
                ({(v₁, true)} : Finset β)).card : ℝ) * (2 * ((R j).card : ℝ)) ^ 2 := by
          have hcongr : ∀ ξj : Fin K → β,
              slotScore side b j k₁ v₁ ξj * slotScore side b j k₁ v₁ ξj =
              if ξj k₁ ∈
                ({(v₁, true)} : Finset β) then (2 * ((R j).card : ℝ)) ^ 2 else 0 := by
            intro ξj; unfold slotScore
            by_cases h : ξj k₁ = (v₁, true) <;> simp [hside, h, sq]
          simp_rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum]
        simp only [↓reduceIte, hside]
        have hc := card_fun_update_fix k₁ ({(v₁, true)} : Finset β)
        have hcR : ((Finset.univ.filter fun ξj : Fin K → β =>
            ξj k₁ ∈ ({(v₁, true)} : Finset β)).card : ℝ) * (Fintype.card β : ℝ) =
            1 * (Fintype.card (Fin K → β) : ℝ) := by
          simpa using (show (((Finset.univ.filter fun ξj : Fin K → β =>
            ξj k₁ ∈ ({(v₁, true)} : Finset β)).card * Fintype.card β : ℕ) : ℝ) =
            ((({(v₁, true)} : Finset β).card * Fintype.card (Fin K → β) : ℕ) : ℝ) by
              exact_mod_cast hc)
        have hβR : (Fintype.card β : ℝ) = 2 * ((R j).card : ℝ) := by exact_mod_cast hβcard
        rw [hβR, hfun_card] at hcR
        nlinarith [hcR]
      · simp only [↓reduceIte, hside, hv, mul_zero]
        refine Finset.sum_eq_zero fun ξj _ => ?_
        unfold slotScore
        simp only [hside, ↓reduceIte]
        by_cases hξj_eq : ξj k₁ = (v₁, true)
        · simp [hξj_eq, hv]
        · simp [hξj_eq]
    · have hsum : ∑ ξj : Fin K → β,
          slotScore side b j k₁ v₁ ξj * slotScore side b j k₂ v₂ ξj =
          ((Finset.univ.filter fun ξj : Fin K → β =>
            ξj k₁ ∈ ({(v₁, true)} : Finset β) ∧
              ξj k₂ ∈ ({(v₂, true)} : Finset β)).card : ℝ) *
            (2 * ((R j).card : ℝ)) ^ 2 := by
        have hcongr : ∀ ξj : Fin K → β,
            slotScore side b j k₁ v₁ ξj * slotScore side b j k₂ v₂ ξj =
            if ξj k₁ ∈ ({(v₁, true)} : Finset β) ∧
              ξj k₂ ∈ ({(v₂, true)} : Finset β)
            then (2 * ((R j).card : ℝ)) ^ 2 else 0 := by
          intro ξj; unfold slotScore
          by_cases hξj_eq : ξj k₁ = (v₁, true) <;> by_cases hξj_eq' :
            ξj k₂ = (v₂, true) <;>
            simp [hside, hξj_eq, hξj_eq', sq]
        simp_rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      simp only [hk, ↓reduceIte, mul_one]
      have hc := card_fun_update_two hk ({(v₁, true)} : Finset β) ({(v₂, true)} : Finset β)
      have hcR : ((Finset.univ.filter fun ξj : Fin K → β =>
          ξj k₁ ∈ ({(v₁, true)} : Finset β) ∧
            ξj k₂ ∈ ({(v₂, true)} : Finset β)).card : ℝ) *
          (Fintype.card β : ℝ) ^ 2 = 1 * 1 * (Fintype.card (Fin K → β) : ℝ) := by
        simpa using (show (((Finset.univ.filter fun ξj : Fin K → β =>
          ξj k₁ ∈ ({(v₁, true)} : Finset β) ∧
            ξj k₂ ∈ ({(v₂, true)} : Finset β)).card *
          Fintype.card β ^ 2 : ℕ) : ℝ) =
          ((({(v₁, true)} : Finset β).card * ({(v₂, true)} : Finset β).card *
            Fintype.card (Fin K → β) : ℕ) : ℝ) by exact_mod_cast hc)
      have hβR : (Fintype.card β : ℝ) = 2 * ((R j).card : ℝ) := by exact_mod_cast hβcard
      rw [hβR, hfun_card] at hcR
      linarith [hcR]
  · let Sfalse : Finset β := Finset.univ.filter fun p : β => p.2 = false
    have hSfalse_card : Sfalse.card = (R j).card := by
      have he : Sfalse = (Finset.univ : Finset ↥(R j)) ×ˢ ({false} : Finset Bool) := by
        ext ⟨x, y⟩
        change (x, y) ∈ Sfalse ↔
          (x, y) ∈ (Finset.univ : Finset ↥(R j)) ×ˢ ({false} : Finset Bool)
        rw [Finset.mem_product, Finset.mem_singleton]
        simp [Sfalse]
      rw [he, Finset.card_product, Finset.card_univ, Fintype.card_coe, Finset.card_singleton,
        mul_one]
    by_cases hk : k₁ = k₂
    · subst hk
      have hsum : ∑ ξj : Fin K → β,
          slotScore side b j k₁ v₁ ξj * slotScore side b j k₁ v₂ ξj =
          ((Finset.univ.filter fun ξj : Fin K → β => ξj k₁ ∈ Sfalse).card : ℝ) * 4 := by
        have hcongr : ∀ ξj : Fin K → β,
            slotScore side b j k₁ v₁ ξj * slotScore side b j k₁ v₂ ξj =
            if ξj k₁ ∈ Sfalse then (4 : ℝ) else 0 := by
          intro ξj; unfold slotScore
          by_cases h : (ξj k₁).2 = false
          · simp [Sfalse, hside, h]; norm_num
          · simp [Sfalse, hside, h]
        simp_rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      simp only [↓reduceIte, hside]
      have hc := card_fun_update_fix k₁ Sfalse
      have hcR : ((Finset.univ.filter fun ξj : Fin K → β => ξj k₁ ∈ Sfalse).card : ℝ) *
          (2 * ((R j).card : ℝ)) = ((R j).card : ℝ) * (2 * ((R j).card : ℝ)) ^ K := by
        have hcard_mem : (((Finset.univ.filter fun ξj : Fin K → β => ξj k₁ ∈ Sfalse).card *
            Fintype.card β : ℕ) : ℝ) =
              ((Sfalse.card * Fintype.card (Fin K → β) : ℕ) : ℝ) := by
          exact_mod_cast hc
        push_cast at hcard_mem
        rw [show (Fintype.card β : ℝ) = 2 * ((R j).card : ℝ) by exact_mod_cast hβcard,
          hfun_card, hSfalse_card] at hcard_mem
        exact hcard_mem
      have hRpos : (0 : ℝ) < ((R j).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hR j))
      nlinarith [hcR, hRpos]
    · have hsum : ∑ ξj : Fin K → β,
          slotScore side b j k₁ v₁ ξj * slotScore side b j k₂ v₂ ξj =
          ((Finset.univ.filter fun ξj : Fin K → β =>
            ξj k₁ ∈ Sfalse ∧ ξj k₂ ∈ Sfalse).card : ℝ) * 4 := by
        have hcongr : ∀ ξj : Fin K → β,
            slotScore side b j k₁ v₁ ξj * slotScore side b j k₂ v₂ ξj =
            if ξj k₁ ∈ Sfalse ∧ ξj k₂ ∈ Sfalse then (4 : ℝ) else 0 := by
          intro ξj; unfold slotScore
          by_cases hξj_eq : (ξj k₁).2 = false <;> by_cases hξj_eq' : (ξj k₂).2 = false
          · simp [Sfalse, hside, hξj_eq, hξj_eq']; norm_num
          · simp [Sfalse, hside, hξj_eq, hξj_eq']
          · simp [Sfalse, hside, hξj_eq, hξj_eq']
          · simp [Sfalse, hside, hξj_eq, hξj_eq']
        simp_rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      simp only [hk, ↓reduceIte, mul_one]
      have hc := card_fun_update_two hk Sfalse Sfalse
      have hcR : ((Finset.univ.filter fun ξj : Fin K → β =>
          ξj k₁ ∈ Sfalse ∧ ξj k₂ ∈ Sfalse).card : ℝ) * (2 * ((R j).card : ℝ)) ^ 2 =
          ((R j).card : ℝ) * ((R j).card : ℝ) * (2 * ((R j).card : ℝ)) ^ K := by
        have hcard_mem : (((Finset.univ.filter fun ξj : Fin K → β =>
            ξj k₁ ∈ Sfalse ∧ ξj k₂ ∈ Sfalse).card * Fintype.card β ^ 2 : ℕ) : ℝ) =
            ((Sfalse.card * Sfalse.card * Fintype.card (Fin K → β) : ℕ) : ℝ) := by
          exact_mod_cast hc
        push_cast at hcard_mem
        rw [show (Fintype.card β : ℝ) = 2 * ((R j).card : ℝ) by exact_mod_cast hβcard,
          hfun_card, hSfalse_card] at hcard_mem
        exact hcard_mem
      have hRpos : (0 : ℝ) < ((R j).card : ℝ) ^ 2 :=
        sq_pos_of_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (hR j)))
      nlinarith [hcR, hRpos]

/-- Normalized marginal density `q(b, ξ) = |Ω| * Pr(ω^(b) = ξ)`. -/
noncomputable def margDens {r K : ℕ} {R : Fin r → Finset G}
    (side : Fin r → Bool) (b : Bool)
    {W : Type*} [Fintype W] (ν : W → ℝ) (a : W → (j : Fin r) → ↥(R j))
    (ξ : State r K R) : ℝ :=
  (1 / (K : ℝ) ^ r) *
    ∑ p : Fin r →
      Fin K, ∑ w : W, ν w * ∏ j : Fin r, slotScore side b j (p j) (a w j) (ξ j)

omit [AddCommGroup G] in
private lemma sum_overwrite_eq_margDens {r K : ℕ} {R : Fin r → Finset G}
    (hK : 1 ≤ K)
    (side : Fin r → Bool) (b : Bool)
    {W : Type*} [Fintype W] (ν : W → ℝ) (a : W → (j : Fin r) → ↥(R j))
    (C : Finset (State r K R)) :
    (∑ ξ : State r K R, ∑ p : Fin r → Fin K, ∑ u : (j : Fin r) → ↥(R j), ∑ w : W,
      if overwrite side b ξ p u (a w) ∈ C then ν w else 0) =
      (K : ℝ) ^ r * (∏ j : Fin r, ((R j).card : ℝ)) * ∑ ξ ∈ C, margDens side b ν a ξ :=
        by
  have hKpos : (0 : ℝ) < (K : ℝ) ^ r := by positivity
  -- Swap sums so `p` and `w` are outermost, then count `(ξ, u)` hitting each `η ∈ C`.
  have hinner : ∀ (p : Fin r → Fin K) (w : W) (η : State r K R),
      ((Finset.univ.filter fun q : State r K R × ((j : Fin r) → ↥(R j)) =>
        overwrite side b q.1 p q.2 (a w) = η).card : ℝ) =
      (∏ j : Fin r, ((R j).card : ℝ)) * ∏ j : Fin r,
        slotScore side b j (p j) (a w j) (η j) := by
    intro p w η
    let e : (State r K R × ((j : Fin r) → ↥(R j))) ≃
        ((j : Fin r) → (Fin K → ↥(R j) × Bool) × ↥(R j)) :=
      { toFun := fun q j => (q.1 j, q.2 j)
        invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hpred : ∀ q : State r K R × ((j : Fin r) → ↥(R j)),
        (overwrite side b q.1 p q.2 (a w) = η) ↔
        ∀ j : Fin r, ∀ k : Fin K,
          (if k = p j then if side j = b then (a w j, true) else ((e q j).2, false)
            else (e q j).1 k) = η j k := by
      intro q
      constructor
      · intro h j k; exact congrFun (congrFun h j) k
      · intro h; funext j k; exact h j k
    have hcard : (Finset.univ.filter fun q : State r K R × ((j : Fin r) → ↥(R j)) =>
        overwrite side b q.1 p q.2 (a w) = η).card =
        ∏ j : Fin r, (Finset.univ.filter fun qj : (Fin K → ↥(R j) × Bool) × ↥(R j) =>
          ∀ k : Fin K, (if k = p j then if side j = b then (a w j, true) else (qj.2, false)
            else qj.1 k) = η j k).card := by
      let F := Finset.univ.filter fun q : State r K R × ((j : Fin r) → ↥(R j)) =>
        overwrite side b q.1 p q.2 (a w) = η
      let Fj (j : Fin r) := Finset.univ.filter fun qj : (Fin K → ↥(R j) × Bool) × ↥(R j) =>
        ∀ k : Fin K, (if k = p j then if side j = b then (a w j, true) else (qj.2, false)
          else qj.1 k) = η j k
      let eSub : ↥F ≃ ((j : Fin r) → ↥(Fj j)) :=
        { toFun := fun q j =>
            ⟨e q.1 j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hpred q.1).mp (Finset.mem_filter.mp q.2).2 j⟩⟩
          invFun := fun f =>
            ⟨e.symm (fun j => (f j).1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hpred _).mpr fun j => by simpa [e] using (Finset.mem_filter.mp (f j).2).2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      change F.card = ∏ j : Fin r, (Fj j).card
      rw [← Fintype.card_coe, Fintype.card_congr eSub, Fintype.card_pi]
      refine Finset.prod_congr rfl fun j _ => Fintype.card_coe _
    rw [hcard, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    -- Single coordinate count: `qj.1` is fixed at `k ≠ p j` and free at `p j` (`2 * |R j|`
    -- choices).
    have hcoord : (Finset.univ.filter fun qj : (Fin K → ↥(R j) × Bool) × ↥(R j) =>
        ∀ k : Fin K, (if k = p j then if side j = b then (a w j, true) else (qj.2, false)
          else qj.1 k) = η j k).card =
        if side j = b then
          if η j (p j) = (a w j, true) then (R j).card * (2 * (R j).card) else 0
        else
          if (η j (p j)).2 = false then (R j).card * 2 else 0 := by
      let S := Finset.univ.filter fun qj : (Fin K → ↥(R j) × Bool) × ↥(R j) =>
        ∀ k : Fin K, (if k = p j then if side j = b then (a w j, true) else (qj.2, false)
          else qj.1 k) = η j k
      by_cases hs : side j = b
      · by_cases hη : η j (p j) = (a w j, true)
        · rw [ite_eq_left hs, ite_eq_left hη]
          let e₁ : ↥S ≃ (↥(R j) × Bool) × ↥(R j) :=
            { toFun := fun q => (q.1.1 (p j), q.1.2)
              invFun := fun x => ⟨(fun k => if k = p j then x.1 else η j k, x.2),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => by
                  by_cases hk : k = p j <;> simp [hk, hs, hη]⟩⟩
              left_inv := fun q => by
                apply Subtype.ext
                refine Prod.ext ?_ rfl
                funext k
                by_cases hk : k = p j
                · simp [hk]
                · have := (Finset.mem_filter.mp q.2).2 k
                  simpa [hk] using this.symm
              right_inv := fun x => by simp }
          rw [← Fintype.card_coe, Fintype.card_congr e₁, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_coe, Fintype.card_bool]
          ring
        · rw [ite_eq_left hs, ite_eq_right hη, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro qj _ h
          exact hη (by simpa [hs] using (h (p j)).symm)
      · by_cases hη : (η j (p j)).2 = false
        · rw [ite_eq_right hs, ite_eq_left hη]
          let e₂ : ↥S ≃ (↥(R j) × Bool) :=
            { toFun := fun q => q.1.1 (p j)
              invFun := fun x => ⟨(fun k => if k = p j then x else η j k, (η j (p j)).1),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => by
                  by_cases hk : k = p j
                  · subst hk; simp only [↓reduceIte, hs]; exact Prod.ext rfl hη.symm
                  · simp [hk]⟩⟩
              left_inv := fun q => by
                apply Subtype.ext
                have hp := (Finset.mem_filter.mp q.2).2 (p j)
                simp only [↓reduceIte, hs] at hp
                refine Prod.ext ?_ (congrArg Prod.fst hp).symm
                funext k
                by_cases hk : k = p j
                · simp [hk]
                · have := (Finset.mem_filter.mp q.2).2 k
                  simpa [hk] using this.symm
              right_inv := fun x => by simp }
          rw [← Fintype.card_coe, Fintype.card_congr e₂, Fintype.card_prod, Fintype.card_coe,
            Fintype.card_bool]
        · rw [ite_eq_right hs, ite_eq_right hη, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro qj _ h
          have hp := h (p j)
          simp only [↓reduceIte, hs] at hp
          exact hη (congrArg Prod.snd hp.symm)
    rw [hcoord]
    unfold slotScore
    split_ifs <;> push_cast <;> ring
  -- Now reindex the LHS by `η ∈ C` and apply `hinner`.
  have hlhs : (∑ ξ : State r K R, ∑ p : Fin r → Fin K, ∑ u : (j : Fin r) →
      ↥(R j), ∑ w : W,
      if overwrite side b ξ p u (a w) ∈ C then ν w else 0) =
      ∑ η ∈ C, ∑ p : Fin r → Fin K, ∑ w : W,
        ν w * ((Finset.univ.filter fun q : State r K R × ((j : Fin r) → ↥(R j)) =>
          overwrite side b q.1 p q.2 (a w) = η).card : ℝ) := by
    have heach_left : ∀ (ξ : State r K R) (p : Fin r → Fin K) (u : (j :
      Fin r) → ↥(R j)) (w : W),
        (if overwrite side b ξ p u (a w) ∈ C then ν w else 0) =
        ∑ η ∈ C, if overwrite side b ξ p u (a w) = η then ν w else 0 := by
      intro ξ p u w
      by_cases h : overwrite side b ξ p u (a w) ∈ C
      · rw [ite_eq_left h, Finset.sum_ite_eq, ite_eq_left h]
      · rw [ite_eq_right h, Finset.sum_ite_eq, ite_eq_right h]
    simp_rw [heach_left]
    rw [Finset.sum_comm]
    have hswap1 : ∀ p : Fin r → Fin K,
        (∑ ξ : State r K R, ∑ u : (j : Fin r) → ↥(R j), ∑ w : W, ∑ η ∈ C,
          if overwrite side b ξ p u (a w) = η then ν w else 0) =
        ∑ η ∈ C, ∑ w : W, ν w *
          ((Finset.univ.filter fun q : State r K R × ((j : Fin r) → ↥(R j)) =>
            overwrite side b q.1 p q.2 (a w) = η).card : ℝ) := by
      intro p
      have hs1 : (∑ ξ : State r K R, ∑ u : (j : Fin r) → ↥(R j), ∑ w : W, ∑ η ∈ C,
          if overwrite side b ξ p u (a w) = η then ν w else 0) =
          ∑ q : State r K R × ((j : Fin r) → ↥(R j)), ∑ w : W, ∑ η ∈ C,
            if overwrite side b q.1 p q.2 (a w) = η then ν w else 0 := by
        rw [Fintype.sum_prod_type]
      rw [hs1, Finset.sum_comm]
      have hs2 : ∀ w : W,
          (∑ q : State r K R × ((j : Fin r) → ↥(R j)), ∑ η ∈ C,
            if overwrite side b q.1 p q.2 (a w) = η then ν w else 0) =
          ∑ η ∈
            C, ν w * ((Finset.univ.filter fun q : State r K R × ((j : Fin r) → ↥(R j)) =>
            overwrite side b q.1 p q.2 (a w) = η).card : ℝ) := by
        intro w
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp_rw [hs2]
      rw [Finset.sum_comm]
    simp_rw [hswap1]
    rw [Finset.sum_comm]
  rw [hlhs]
  simp_rw [hinner]
  unfold margDens
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hcancel : (K : ℝ) ^ r * (∏ j : Fin r, ((R j).card : ℝ)) *
      ((1 / (K : ℝ) ^ r) * ∑ p : Fin r → Fin K, ∑ w : W,
        ν w * ∏ j : Fin r, slotScore side b j (p j) (a w j) (η j)) =
      ∑ p : Fin r → Fin K, ∑ w : W,
        ν w * ((∏ j : Fin r, ((R j).card : ℝ)) *
          ∏ j : Fin r, slotScore side b j (p j) (a w j) (η j)) := by
    rw [← mul_assoc, mul_comm ((K : ℝ) ^ r * _), mul_assoc]
    have hK0 : (K : ℝ) ^ r ≠ 0 := hKpos.ne'
    have heach_left : 1 / (K : ℝ) ^ r * ((K : ℝ) ^ r * ∏ j : Fin r, ((R j).card : ℝ)) =
        ∏ j : Fin r, ((R j).card : ℝ) := by
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
    rw [← mul_assoc, heach_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  exact hcancel.symm

omit [AddCommGroup G] in
/-- Second moment of the normalized marginal density `q(b, ξ)` is at most `C * 3 ^ r * |Ω|`. -/
theorem second_moment_margDens
    {r K : ℕ} (hK : 1 ≤ K) {R : Fin r → Finset G} (hR : ∀ j, (R j).Nonempty)
    (side : Fin r → Bool) (b : Bool) {C : ℝ} (hC : 1 ≤ C)
    {W : Type*} [Fintype W] (ν : W →
      ℝ) (hν_nn : ∀ w, 0 ≤ ν w) (hν_sum : ∑ w, ν w = 1)
    (a : W → (j : Fin r) → ↥(R j))
    (hpres : ∀ (J : Finset (Fin r)), J.Nonempty → (∀ j ∈ J, side j = b) →
      ∀ t : (j : ↥J) → ↥(R j.val),
        ∑ w ∈ Finset.univ.filter (fun w => ∀ j : ↥J, a w j.val = t j), ν w ≤
          C * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R j).card : ℝ)) :
    ∑ ξ : State r K R, (margDens side b ν a ξ) ^ 2 ≤
      C * (3 : ℝ) ^ r * (Fintype.card (State r K R) : ℝ) := by
  let M : ℝ := (Fintype.card (State r K R) : ℝ)
  have hM_eq : M = ∏ j : Fin r, (2 * ((R j).card : ℝ)) ^ K := by
    dsimp only [M]; rw [card_state]; push_cast; rfl
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  -- Expand `(margDens)^2` into pairs `(p₁, p₂)` and `(w₁, w₂)`, then push `∑ ξ` inside
  -- via `Fintype.prod_sum`.
  have hexp : ∑ ξ : State r K R, (margDens side b ν a ξ) ^ 2 =
      (1 / (K : ℝ) ^ r) ^ 2 *
        ∑ p₁ : Fin r → Fin K, ∑ p₂ : Fin r → Fin K,
          ∑ w₁ : W, ∑ w₂ : W, (ν w₁ * ν w₂) *
            ∏ j : Fin r, ∑ ξj : Fin K → ↥(R j) × Bool,
              slotScore side b j (p₁ j) (a w₁ j) ξj *
                slotScore side b j (p₂ j) (a w₂ j) ξj := by
    have hsq : ∀ ξ : State r K R,
        (margDens side b ν a ξ) ^ 2 =
        (1 / (K : ℝ) ^ r) ^ 2 *
          ∑ p₁ : Fin r → Fin K, ∑ p₂ : Fin r → Fin K, ∑ w₁ : W, ∑ w₂ : W,
            (ν w₁ * ν w₂) * ∏ j : Fin r,
              (slotScore side b j (p₁ j) (a w₁ j) (ξ j) *
                slotScore side b j (p₂ j) (a w₂ j) (ξ j)) := by
      intro ξ
      unfold margDens
      rw [mul_pow, sq (∑ p : Fin r → Fin K, _), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [show (ν w₁ * ∏ j : Fin r, slotScore side b j (p₁ j) (a w₁ j) (ξ j)) *
            (ν w₂ * ∏ j : Fin r, slotScore side b j (p₂ j) (a w₂ j) (ξ j)) =
          (ν w₁ * ν w₂) * ((∏ j : Fin r, slotScore side b j (p₁ j) (a w₁ j) (ξ j)) *
            (∏ j : Fin r, slotScore side b j (p₂ j) (a w₂ j) (ξ j))) by ring,
        ← Finset.prod_mul_distrib]
    simp_rw [hsq, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact (Fintype.prod_sum fun j (ξj : Fin K → ↥(R j) × Bool) =>
      slotScore side b j (p₁ j) (a w₁ j) ξj * slotScore side b j (p₂ j) (a w₂ j) ξj).symm
  rw [hexp]
  -- Evaluate the inner product over `j : Fin r` using `sum_slotScore_mul`.
  have hprod_eval : ∀ (p₁ p₂ : Fin r → Fin K) (w₁ w₂ : W),
      (∏ j : Fin r, ∑ ξj : Fin K → ↥(R j) × Bool,
        slotScore side b j (p₁ j) (a w₁ j) ξj * slotScore side b j (p₂ j) (a w₂ j) ξj) =
      M * ∏ j : Fin r, (if p₁ j = p₂ j then
        if side j = b then (if a w₁ j = a w₂ j then 2 * ((R j).card : ℝ) else 0) else 2
      else 1) := by
    intro p₁ p₂ w₁ w₂
    simp_rw [sum_slotScore_mul hR side b]
    rw [Finset.prod_mul_distrib, ← hM_eq]
  simp_rw [hprod_eval]
  -- Bound the `(w₁, w₂)` sum for fixed `(p₁, p₂)` via `hpres` on `J_act = {j | p₁ j =
  -- p₂ j ∧ side j = b}`.
  have hw_bound : ∀ (p₁ p₂ : Fin r → Fin K),
      let J_eq := Finset.univ.filter fun j : Fin r => p₁ j = p₂ j
      (∑ w₁ : W, ∑ w₂ : W, (ν w₁ * ν w₂) *
        (M * ∏ j : Fin r, (if p₁ j = p₂ j then
          if side j = b then (if a w₁ j = a w₂ j then 2 * ((R j).card : ℝ) else 0) else 2
        else 1))) ≤
      M * (C * (2 : ℝ) ^ J_eq.card * (K : ℝ) ^ (J_eq.filter fun j => side j = b).card) := by
    intro p₁ p₂
    let J_eq := Finset.univ.filter fun j : Fin r => p₁ j = p₂ j
    let J_act := J_eq.filter fun j => side j = b
    let J_pas := J_eq.filter fun j => side j ≠ b
    have hdis : Disjoint J_act J_pas := Finset.disjoint_filter.mpr fun _ _ heq_left
      hallSpec => hallSpec heq_left
    have hunion : J_act ∪ J_pas = J_eq := by
      ext j; by_cases h : side j = b <;> simp [J_act, J_pas, h]
    have hcard_split : J_act.card + J_pas.card = J_eq.card := by
      rw [← Finset.card_union_of_disjoint hdis, hunion]
    have hprod_split : ∀ w₁ w₂ : W,
        (∏ j : Fin r, (if p₁ j = p₂ j then
          if side j = b then (if a w₁ j = a w₂ j then 2 * ((R j).card : ℝ) else 0) else 2
        else 1)) =
        (2 : ℝ) ^ J_eq.card * (∏ j ∈ J_act, ((R j).card : ℝ)) *
          (if ∀ j ∈ J_act, a w₁ j = a w₂ j then (1 : ℝ) else 0) := by
      intro w₁ w₂
      have hj_eq : (∏ j : Fin r, (if p₁ j = p₂ j then
          if side j = b then (if a w₁ j = a w₂ j then 2 * ((R j).card : ℝ) else 0) else 2
        else 1)) =
          ∏ j ∈ J_eq, (if side j = b
            then (if a w₁ j = a w₂ j then 2 * ((R j).card : ℝ) else 0) else 2) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      conv_lhs => rw [hj_eq, ← hunion, Finset.prod_union hdis]
      have hpas : (∏ j ∈ J_pas, (if side j = b
          then (if a w₁ j = a w₂ j then 2 * ((R j).card : ℝ) else 0) else 2)) =
          (2 : ℝ) ^ J_pas.card := by
        have hcongr : (∏ j ∈ J_pas, (if side j = b
            then (if a w₁ j = a w₂ j then 2 * ((R j).card : ℝ) else 0) else 2)) =
            ∏ _j ∈ J_pas, (2 : ℝ) :=
          Finset.prod_congr rfl fun j hj => by have h := (Finset.mem_filter.mp hj).2; simp [h]
        rw [hcongr, Finset.prod_const]
      rw [hpas]
      by_cases hall : ∀ j ∈ J_act, a w₁ j = a w₂ j
      · rw [ite_eq_left hall, mul_one]
        have hact : (∏ j ∈ J_act, (if side j = b
            then (if a w₁ j = a w₂ j then 2 * ((R j).card : ℝ) else 0) else 2)) =
            (2 : ℝ) ^ J_act.card * ∏ j ∈ J_act, ((R j).card : ℝ) := by
          have hcongr : (∏ j ∈ J_act, (if side j = b
              then (if a w₁ j = a w₂ j then 2 * ((R j).card : ℝ) else 0) else 2)) =
              ∏ j ∈ J_act, (2 * ((R j).card : ℝ)) :=
            Finset.prod_congr rfl fun j hj => by
              have hfilter := (Finset.mem_filter.mp hj).2
              have hallSpec := hall j hj
              simp [hfilter, hallSpec]
          rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const]
        rw [hact, ← hcard_split, pow_add]; ring
      · rw [ite_eq_right hall, mul_zero]
        push Not at hall
        obtain ⟨j, hj, hne⟩ := hall
        have hz : (∏ j ∈ J_act, (if side j = b
            then (if a w₁ j = a w₂ j then 2 * ((R j).card : ℝ) else 0) else 2)) = 0 :=
          Finset.prod_eq_zero hj (by
            have hfilter := (Finset.mem_filter.mp hj).2; simp [hfilter, hne])
        rw [hz, zero_mul]
    simp_rw [hprod_split]
    have hinner_w : ∀ w₁ : W,
        (∑ w₂ : W, (ν w₁ * ν w₂) *
          (M * ((2 : ℝ) ^ J_eq.card * (∏ j ∈ J_act, ((R j).card : ℝ)) *
            if ∀ j ∈ J_act, a w₁ j = a w₂ j then (1 : ℝ) else 0))) ≤
        ν w₁ * (M * (C * (2 : ℝ) ^ J_eq.card * (K : ℝ) ^ J_act.card)) := by
      intro w₁
      have hfactor : (∑ w₂ : W, (ν w₁ * ν w₂) *
          (M * ((2 : ℝ) ^ J_eq.card * (∏ j ∈ J_act, ((R j).card : ℝ)) *
            if ∀ j ∈ J_act, a w₁ j = a w₂ j then (1 : ℝ) else 0))) =
          ν w₁ * (M * (2 : ℝ) ^ J_eq.card * (∏ j ∈ J_act, ((R j).card : ℝ))) *
            ∑ w₂ ∈ Finset.univ.filter (fun w₂ =>
              ∀ j : ↥J_act, a w₂ j.val = a w₁ j.val), ν w₂ := by
        symm
        have hfeq : (Finset.univ.filter fun w₂ : W =>
            ∀ j : ↥J_act, a w₂ j.val = a w₁ j.val) =
            (Finset.univ.filter fun w₂ : W => ∀ j ∈ J_act, a w₁ j = a w₂ j) := by
          ext w₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall]
          exact ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
        rw [hfeq, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        by_cases h : ∀ j ∈ J_act, a w₁ j = a w₂ j
        · rw [ite_eq_left h, ite_eq_left h]; ring
        · rw [ite_eq_right h, ite_eq_right h]; ring
      rw [hfactor]
      have hprob : (∏ j ∈ J_act, ((R j).card : ℝ)) *
          ∑ w₂ ∈ Finset.univ.filter (fun w₂ =>
            ∀ j : ↥J_act, a w₂ j.val = a w₁ j.val), ν w₂ ≤
          C * (K : ℝ) ^ J_act.card := by
        rcases J_act.eq_empty_or_nonempty with hzero | hne
        · rw [hzero, Finset.prod_empty, one_mul, Finset.card_empty, pow_zero, mul_one]
          have hsub : ∑ w₂ ∈ Finset.univ.filter (fun w₂ : W =>
              ∀ j : ↥(∅ : Finset (Fin r)), a w₂ j.val = a w₁ j.val), ν w₂ ≤ 1 := by
            rw [← hν_sum]; exact Finset.sum_le_univ_sum_of_nonneg hν_nn
          exact hsub.trans hC
        · have hRprod_pos : 0 < ∏ j ∈ J_act, ((R j).card : ℝ) :=
            Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (hR j))
          have hside_act : ∀ j ∈ J_act, side j = b := fun j hj => (Finset.mem_filter.mp hj).2
          have hp := hpres J_act hne hside_act (fun j => a w₁ j.val)
          have hmul := mul_le_mul_of_nonneg_left hp hRprod_pos.le
          rwa [mul_div_cancel₀ _ hRprod_pos.ne'] at hmul
      have hnn : 0 ≤ ν w₁ * (M * (2 : ℝ) ^ J_eq.card) :=
          mul_nonneg (hν_nn w₁) (by positivity)
      calc ν w₁ * (M * (2 : ℝ) ^ J_eq.card * (∏ j ∈ J_act, ((R j).card : ℝ))) *
            ∑ w₂ ∈ Finset.univ.filter (fun w₂ =>
              ∀ j : ↥J_act, a w₂ j.val = a w₁ j.val), ν w₂
          = (ν w₁ * (M * (2 : ℝ) ^ J_eq.card)) * ((∏ j ∈ J_act, ((R j).card : ℝ)) *
              ∑ w₂ ∈ Finset.univ.filter (fun w₂ =>
                ∀ j : ↥J_act, a w₂ j.val = a w₁ j.val), ν w₂) := by
            ring
        _ ≤ (ν w₁ * (M * (2 : ℝ) ^ J_eq.card)) * (C * (K : ℝ) ^ J_act.card) :=
            mul_le_mul_of_nonneg_left hprob hnn
        _ = ν w₁ * (M * (C * (2 : ℝ) ^ J_eq.card * (K : ℝ) ^ J_act.card)) := by ring
    calc ∑ w₁ : W, ∑ w₂ : W, (ν w₁ * ν w₂) *
            (M * ((2 : ℝ) ^ J_eq.card * (∏ j ∈ J_act, ((R j).card : ℝ)) *
              if ∀ j ∈ J_act, a w₁ j = a w₂ j then (1 : ℝ) else 0))
        ≤ ∑ w₁ : W, ν w₁ * (M * (C * (2 : ℝ) ^ J_eq.card * (K : ℝ) ^ J_act.card)) :=
          Finset.sum_le_sum fun w₁ _ => hinner_w w₁
      _ = (∑ w₁ : W, ν w₁) * (M * (C * (2 : ℝ) ^ J_eq.card * (K : ℝ) ^ J_act.card)) := by
          rw [Finset.sum_mul]
      _ = M * (C * (2 : ℝ) ^ J_eq.card * (K : ℝ) ^ J_act.card) := by rw [hν_sum, one_mul]
  -- Now sum over `(p₁, p₂)` by factoring `2^{|J_eq|} * K^{|J_act|}` per coordinate `j : Fin r`.
  have hp_sum : ∑ p₁ : Fin r → Fin K, ∑ p₂ : Fin r → Fin K,
      ((2 : ℝ) ^ (Finset.univ.filter fun j : Fin r => p₁ j = p₂ j).card *
        (K : ℝ) ^ ((Finset.univ.filter fun j : Fin r => p₁ j = p₂ j).filter
          fun j => side j = b).card) ≤
      (3 : ℝ) ^ r * ((K : ℝ) ^ r) ^ 2 := by
    have hfactor : ∀ (p₁ p₂ : Fin r → Fin K),
        (2 : ℝ) ^ (Finset.univ.filter fun j : Fin r => p₁ j = p₂ j).card *
          (K : ℝ) ^ ((Finset.univ.filter fun j : Fin r => p₁ j = p₂ j).filter
            fun j => side j = b).card =
        ∏ j : Fin r, (if p₁ j = p₂ j then (if side j = b then 2 * (K : ℝ) else 2) else 1) :=
          by
      intro p₁ p₂
      let J_eq := Finset.univ.filter fun j : Fin r => p₁ j = p₂ j
      let J_act := J_eq.filter fun j => side j = b
      let J_pas := J_eq.filter fun j => side j ≠ b
      have hdis : Disjoint J_act J_pas := Finset.disjoint_filter.mpr fun _ _ heq_left
        hallSpec => hallSpec heq_left
      have hunion : J_act ∪ J_pas = J_eq := by
        ext j; by_cases h : side j = b <;> simp [J_act, J_pas, h]
      have hcard : J_act.card + J_pas.card = J_eq.card := by
        rw [← Finset.card_union_of_disjoint hdis, hunion]
      conv_rhs => rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
        show Finset.univ.filter (fun j : Fin r => p₁ j = p₂ j) = J_eq from rfl,
        ← hunion, Finset.prod_union hdis]
      have hact_p : (∏ j ∈ J_act, if side j = b then 2 * (K : ℝ) else 2) =
          (2 * (K : ℝ)) ^ J_act.card := by
        have hc : (∏ j ∈ J_act, if side j = b then 2 * (K : ℝ) else 2) =
            ∏ _j ∈ J_act, (2 * (K : ℝ)) :=
          Finset.prod_congr rfl fun j hj => by have h := (Finset.mem_filter.mp hj).2; simp [h]
        rw [hc, Finset.prod_const]
      have hpas_p : (∏ j ∈ J_pas, if side j = b then 2 * (K : ℝ) else 2) =
          (2 : ℝ) ^ J_pas.card := by
        have hc : (∏ j ∈ J_pas, if side j = b then 2 * (K : ℝ) else 2) =
            ∏ _j ∈ J_pas, (2 : ℝ) :=
          Finset.prod_congr rfl fun j hj => by have h := (Finset.mem_filter.mp hj).2; simp [h]
        rw [hc, Finset.prod_const]
      rw [hact_p, hpas_p, mul_pow,
        show (Finset.univ.filter fun j : Fin r => p₁ j = p₂ j).card = J_eq.card from rfl,
        show ((Finset.univ.filter fun j : Fin r => p₁ j = p₂ j).filter fun j =>
          side j = b).card =
          J_act.card from rfl, ← hcard, pow_add]
      ring
    simp_rw [hfactor]
    have hpi : (∑ p₁ : Fin r → Fin K, ∑ p₂ : Fin r → Fin K,
        ∏ j : Fin r, (if p₁ j = p₂ j then (if side j = b then 2 * (K : ℝ) else 2) else 1)) =
        ∏ j : Fin r, ∑ x : Fin K × Fin K,
          (if x.1 = x.2 then (if side j = b then 2 * (K : ℝ) else 2) else 1) := by
      rw [← Fintype.sum_prod_type']
      let e : ((Fin r → Fin K) × (Fin r → Fin K)) ≃ (Fin r → Fin K × Fin K) :=
        { toFun := fun p j => (p.1 j, p.2 j)
          invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e
        (fun p : (Fin r → Fin K) × (Fin r → Fin K) =>
          ∏ j : Fin r, if p.1 j = p.2 j then (if side j = b then 2 * (K : ℝ) else 2) else 1)
        (fun f : Fin r → Fin K × Fin K =>
          ∏ j : Fin r, if (f j).1 = (f j).2 then (if side j = b then 2 * (K : ℝ) else 2) else 1)
        (fun _ => rfl)]
      exact (Fintype.prod_sum fun j (x : Fin K × Fin K) =>
        if x.1 = x.2 then (if side j = b then 2 * (K : ℝ) else 2) else 1).symm
    rw [hpi]
    have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hcoord_le : ∀ j : Fin r,
        (∑ x : Fin K × Fin K,
          (if x.1 = x.2 then (if side j = b then 2 * (K : ℝ) else 2) else 1)) ≤
        3 * (K : ℝ) ^ 2 := by
      intro j
      rw [Fintype.sum_prod_type]
      have hrow : ∀ k₁ : Fin K,
          (∑ k₂ : Fin K, if k₁ =
            k₂ then (if side j = b then 2 * (K : ℝ) else 2) else 1) ≤
          3 * (K : ℝ) := by
        intro k₁
        have hsplit : ∀ k₂ : Fin K,
            (if k₁ = k₂ then (if side j = b then 2 * (K : ℝ) else 2) else (1 : ℝ)) =
            (1 : ℝ) + if k₁ =
              k₂ then ((if side j = b then 2 * (K : ℝ) else 2) - 1) else 0 := by
          intro k₂; by_cases h : k₁ = k₂ <;> simp [h]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases hs : side j = b <;> simp [hs] <;> linarith
      calc ∑ k₁ : Fin K, ∑ k₂ : Fin K,
              (if k₁ = k₂ then (if side j = b then 2 * (K : ℝ) else 2) else 1)
          ≤ ∑ _k₁ : Fin K, (3 * (K : ℝ)) := Finset.sum_le_sum fun k₁ _ => hrow k₁
        _ = 3 * (K : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hprod_mono : ∀ (S : Finset (Fin r)) (f g : Fin r → ℝ),
        (∀ j ∈ S, 0 ≤ f j) → (∀ j ∈ S, f j ≤ g j) →
          ∏ j ∈ S, f j ≤ ∏ j ∈ S, g j := by
      intro S f g
      induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s ha ih =>
        intro hf hfg
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
          (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
            (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
          (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
          ((hf a (Finset.mem_insert_self _ _)).trans (hfg a (Finset.mem_insert_self _ _)))
    calc ∏ j : Fin r, ∑ x : Fin K × Fin K,
            (if x.1 = x.2 then (if side j = b then 2 * (K : ℝ) else 2) else 1)
        ≤ ∏ _j : Fin r, (3 * (K : ℝ) ^ 2) :=
          hprod_mono Finset.univ _ _
            (fun j _ => Finset.sum_nonneg fun x _ => by split_ifs <;> positivity)
            (fun j _ => hcoord_le j)
      _ = (3 : ℝ) ^ r * ((K : ℝ) ^ r) ^ 2 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
            ← pow_mul, mul_comm 2 r]
  have hKpos : (0 : ℝ) < (K : ℝ) ^ r := by positivity
  calc (1 / (K : ℝ) ^ r) ^ 2 *
          ∑ p₁ : Fin r → Fin K, ∑ p₂ : Fin r →
            Fin K, ∑ w₁ : W, ∑ w₂ : W, (ν w₁ * ν w₂) *
            (M * ∏ j : Fin r, (if p₁ j = p₂ j then
              if side j = b then (if a w₁ j = a w₂ j then 2 * ((R j).card : ℝ) else 0) else 2
            else 1))
      ≤ (1 / (K : ℝ) ^ r) ^ 2 *
          ∑ p₁ : Fin r → Fin K, ∑ p₂ : Fin r → Fin K,
            M * (C * (2 : ℝ) ^ (Finset.univ.filter fun j : Fin r => p₁ j = p₂ j).card *
              (K : ℝ) ^ ((Finset.univ.filter fun j : Fin r => p₁ j = p₂ j).filter
                fun j => side j = b).card) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₁ _ =>
          Finset.sum_le_sum fun p₂ _ => hw_bound p₁ p₂) (by positivity)
    _ = (1 / (K : ℝ) ^ r) ^ 2 * (M * C) *
          ∑ p₁ : Fin r → Fin K, ∑ p₂ : Fin r → Fin K,
            ((2 : ℝ) ^ (Finset.univ.filter fun j : Fin r => p₁ j = p₂ j).card *
              (K : ℝ) ^ ((Finset.univ.filter fun j : Fin r => p₁ j = p₂ j).filter
                fun j => side j = b).card) := by
        rw [mul_assoc ((1 / (K : ℝ) ^ r) ^ 2)]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by ring
    _ ≤ (1 / (K : ℝ) ^ r) ^ 2 * (M * C) * ((3 : ℝ) ^ r * ((K : ℝ) ^ r) ^ 2) :=
        mul_le_mul_of_nonneg_left hp_sum (by positivity)
    _ = C * (3 : ℝ) ^ r * M := by field_simp

/-- Weighted supply from a multi-alphabet insertion witness. -/
theorem weightedSupply_of_insertion
    {r K : ℕ} (hK : 1 ≤ K) {R : Fin r → Finset G} (hR : ∀ j, (R j).Nonempty)
    (side : Fin r → Bool) {P : Finset G} {C : ℝ} (hC : 1 ≤ C) {z : G}
    {W : Type*} [Fintype W] (ν : W →
      ℝ) (hν_nn : ∀ w, 0 ≤ ν w) (hν_sum : ∑ w, ν w = 1)
    (a : W → (j : Fin r) → ↥(R j))
    (heq : ∀ w : W, 0 < ν w →
      z - ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a w j : G)) -
        (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a w j : G))) ∈ P)
    (hpres : ∀ (b : Bool) (J : Finset (Fin r)), J.Nonempty → (∀ j ∈ J, side j = b) →
      ∀ t : (j : ↥J) → ↥(R j.val),
        ∑ w ∈ Finset.univ.filter (fun w => ∀ j : ↥J, a w j.val = t j), ν w ≤
          C * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R j).card : ℝ)) :
    WeightedSupply (Finset.univ.image (stateSum (R := R) (K := K))) P
      (stateWeight (R := R) (K := K))
      (Nat.ceil ((Fintype.card (State r K R) : ℝ) / (4 * C * (3 : ℝ) ^ r))) z := by
  intro S hS
  let C' : Finset (State r K R) := Finset.univ.filter fun ξ => stateSum ξ ∈ S
  rw [← sum_stateWeight]
  -- Every realization `(ξ, p, u, w)` with `ν w > 0` hits `C'` at either endpoint.
  have hhit : ∀ (ξ : State r K R) (p : Fin r → Fin K) (u : (j : Fin r) → ↥(R j)) (w : W),
      ν w ≤ (if overwrite side true ξ p u (a w) ∈ C' then ν w else 0) +
        (if overwrite side false ξ p u (a w) ∈ C' then ν w else 0) := by
    intro ξ p u w
    by_cases hw : 0 < ν w
    · have hedge : Edge P z (stateSum (overwrite side true ξ p u (a w)))
          (stateSum (overwrite side false ξ p u (a w))) := by
        left; rw [stateSum_overwrite_sub]; exact heq w hw
      have hcov := hS _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hedge
      rcases hcov with hmem_left | hmem_right
      · have hmem_left' : overwrite side true ξ p u (a w) ∈ C' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_left⟩
        simp only [hmem_left', ↓reduceIte]
        have hnn : 0 ≤ if overwrite side false ξ p u (a w) ∈ C' then ν w else 0 := by
          split_ifs <;> linarith [hν_nn w]
        linarith
      · have hmem_right' : overwrite side false ξ p u (a w) ∈ C' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_right⟩
        simp only [hmem_right', ↓reduceIte]
        have hnn : 0 ≤ if overwrite side true ξ p u (a w) ∈ C' then ν w else 0 := by
          split_ifs <;> linarith [hν_nn w]
        linarith
    · have hz : ν w = 0 := le_antisymm (not_lt.mp hw) (hν_nn w)
      simp [hz]
  have htot := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) =>
    Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
        Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hhit ξ p u w
  simp only [Finset.sum_add_distrib] at htot
  rw [sum_overwrite_eq_margDens hK side true ν a C',
    sum_overwrite_eq_margDens hK side false ν a C'] at htot
  have hlhs_val : (∑ _ξ : State r K R, ∑ _p : Fin r → Fin K, ∑ _u : (j : Fin r) →
      ↥(R j),
      ∑ w : W, ν w) =
      (K : ℝ) ^ r * (∏ j : Fin r, ((R j).card : ℝ)) * (Fintype.card (State r K R) : ℝ) := by
    simp only [hν_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_pi, Fintype.card_coe, Fintype.card_fin, Finset.prod_const]
    push_cast; ring
  rw [hlhs_val, ← mul_add] at htot
  have hfac_pos : 0 < (K : ℝ) ^ r * ∏ j : Fin r, ((R j).card : ℝ) :=
    mul_pos (by positivity)
      (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (hR j)))
  have hsum_ge : (Fintype.card (State r K R) : ℝ) ≤
      (∑ ξ ∈ C', margDens side true ν a ξ) + (∑ ξ ∈ C', margDens side false ν a ξ) :=
    le_of_mul_le_mul_left htot hfac_pos
  -- Pick the larger of the two marginal sums and apply Cauchy-Schwarz.
  have hcs : ∀ b : Bool, (∑ ξ ∈ C', margDens side b ν a ξ) ^ 2 ≤
      (C'.card : ℝ) * (C * (3 : ℝ) ^ r * (Fintype.card (State r K R) : ℝ)) := by
    intro b
    calc (∑ ξ ∈ C', margDens side b ν a ξ) ^ 2
        = (∑ ξ ∈ C', (1 : ℝ) * margDens side b ν a ξ) ^ 2 := by simp
      _ ≤ (∑ _ξ ∈ C', (1 : ℝ) ^ 2) * ∑ ξ ∈ C', (margDens side b ν a ξ) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq C' (fun _ => (1 : ℝ)) (margDens side b ν a)
      _ = (C'.card : ℝ) * ∑ ξ ∈ C', (margDens side b ν a ξ) ^ 2 := by simp
      _ ≤ (C'.card : ℝ) * ∑ ξ : State r K R, (margDens side b ν a ξ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun ξ => sq_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (C'.card : ℝ) * (C * (3 : ℝ) ^ r * (Fintype.card (State r K R) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (second_moment_margDens hK hR side b hC ν hν_nn hν_sum a (hpres b))
            (Nat.cast_nonneg _)
  have hMpos : 0 < (Fintype.card (State r K R) : ℝ) := by
    rw [card_state]; push_cast
    exact Finset.prod_pos fun j _ => pow_pos (by
      have := Finset.card_pos.mpr (hR j); positivity) K
  have hge_half : ∃ b : Bool, (Fintype.card (State r K R) : ℝ) / 2 ≤
      ∑ ξ ∈ C', margDens side b ν a ξ := by
    by_cases hmem_left : (Fintype.card (State r K R) : ℝ) / 2 ≤
      ∑ ξ ∈ C', margDens side true ν a ξ
    · exact ⟨true, hmem_left⟩
    · exact ⟨false, by linarith⟩
  obtain ⟨b, hb⟩ := hge_half
  have hsq : ((Fintype.card (State r K R) : ℝ) / 2) ^ 2 ≤
      (C'.card : ℝ) * (C * (3 : ℝ) ^ r * (Fintype.card (State r K R) : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) hb 2).trans (hcs b)
  have hdiv : (Fintype.card (State r K R) : ℝ) / (4 * C * (3 : ℝ) ^ r) ≤ (C'.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hcard_le : (Fintype.card (State r K R) : ℝ) * (Fintype.card (State r K R) : ℝ) ≤
        ((C'.card : ℝ) * (4 * C * (3 : ℝ) ^ r)) * (Fintype.card (State r K R) : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right hcard_le hMpos
  exact Nat.ceil_le.mpr hdiv

/-- Random insertion extracts a common mark set `B ⊆ D` covering every shift `z ∈ D` admitting
a multi-alphabet insertion law. -/
theorem insertion_capture
    {r K : ℕ} (hK : 1 ≤ K) {R : Fin r → Finset G} (hR : ∀ j, (R j).Nonempty)
    (side : Fin r → Bool) {D P : Finset G} (hPsym : -P = P)
    {C : ℝ} (hC : 1 ≤ C)
    (hwit : ∀ z ∈ D, ∃ (W : Type) (_ : Fintype W) (ν : W → ℝ) (a : W → (j : Fin r) →
      ↥(R j)),
      (∀ w, 0 ≤ ν w) ∧ (∑ w, ν w = 1) ∧
      (∀ w, 0 < ν w →
        z - ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a w j : G)) -
          (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a w j : G))) ∈ P) ∧
      (∀ (b : Bool) (J : Finset (Fin r)), J.Nonempty → (∀ j ∈ J, side j = b) →
        ∀ t : (j : ↥J) → ↥(R j.val),
          ∑ w ∈ Finset.univ.filter (fun w => ∀ j : ↥J, a w j.val = t j), ν w ≤
            C * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R j).card : ℝ))) :
    ∃ B ⊆ D,
      (B.card : ℝ) ≤ 64 * (3 : ℝ) ^ r * C *
        (3 + 2 * (K : ℝ) * ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2) ∧
      D ⊆ ballOn B B.card + ballOn P (2 * D.card) := by
  let M_tot : ℕ := Fintype.card (State r K R)
  have hM_card : M_tot = ∏ j : Fin r, (2 * (R j).card) ^ K := card_state r K R
  have hM_pos : 1 ≤ M_tot := by
    rw [hM_card]
    exact Finset.one_le_prod fun j _ => Nat.one_le_pow K _
      (Nat.mul_pos (by decide) (Finset.card_pos.mpr (hR j)))
  let d : ℕ := Nat.ceil ((M_tot : ℝ) / (4 * C * (3 : ℝ) ^ r))
  have hd_pos : 1 ≤ d := Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (by positivity))
  have hsup : ∀ z ∈ D, WeightedSupply (Finset.univ.image (stateSum (R := R) (K := K))) P
      (stateWeight (R := R) (K := K)) d z := by
    intro z hz
    obtain ⟨W, _, ν, a, hnn, hsum, heq, hpres⟩ := hwit z hz
    exact weightedSupply_of_insertion hK hR side hC ν hnn hsum a heq hpres
  obtain ⟨B, hBD, hBcard, hBcov⟩ :=
    exists_basis_of_supply D P hPsym
      (Finset.univ.image (stateSum (R := R) (K := K)))
      (stateWeight (R := R) (K := K)) M_tot d sum_stateWeight_image.symm hM_pos hd_pos hsup
  refine ⟨B, hBD, ?_, hBcov⟩
  have hlogM : Real.log (M_tot : ℝ) =
      (K : ℝ) * ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) := by
    have hpos : ∀ j : Fin r, (2 * ((R j).card : ℝ)) ^ K ≠ 0 := fun j =>
      pow_ne_zero K (by have := Finset.card_pos.mpr (hR j); positivity)
    rw [hM_card, Nat.cast_prod, Real.log_prod fun j _ => by push_cast; exact hpos j]
    simp_rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow]
    rw [Finset.mul_sum]
  have hd_ge : (M_tot : ℝ) / (4 * C * (3 : ℝ) ^ r) ≤ (d : ℝ) := Nat.le_ceil _
  have hratio : 16 * (M_tot : ℝ) / (d : ℝ) ≤ 64 * (3 : ℝ) ^ r * C := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (d : ℝ))]
    have hmul :=
        mul_le_mul_of_nonneg_left hd_ge (show (0 : ℝ) ≤ 64 * (3 : ℝ) ^ r * C by positivity)
    have hsimp : 64 * (3 : ℝ) ^ r * C * ((M_tot : ℝ) / (4 * C * (3 : ℝ) ^ r)) =
        16 * (M_tot : ℝ) := by field_simp; ring
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbrack : 3 + 2 * Real.log (M_tot : ℝ) / Real.log 2 =
      3 + 2 * (K : ℝ) * ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2 := by
    rw [hlogM, ← Finset.sum_div]
    ring
  have hbrack_nn : 0 ≤ 3 + 2 * Real.log (M_tot : ℝ) / Real.log 2 := by
    have : 0 ≤ Real.log (M_tot : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
    positivity
  rw [← hbrack]
  exact hBcard.trans (mul_le_mul_of_nonneg_right hratio hbrack_nn)

end SecondMoment

end TripleSums
