/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Insertion

/-!
We construct a ball of marks for simultaneous insertion into two alphabets. (Section 5 of the
paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Canonical alphabet assignment for slot pattern `(n₁p, n₂p, n₁m,
  n₂m)` in `{W₁, W₂}`. -/
def slotAlphabet (W₁ W₂ : Finset G) (n₁p n₂p n₁m n₂m : ℕ)
    (j : Fin (n₁p + n₂p + n₁m + n₂m)) : Finset G :=
  if j.val < n₁p then W₁
  else if j.val < n₁p + n₂p then W₂
  else if j.val < n₁p + n₂p + n₁m then W₁
  else W₂

/-- Canonical side assignment for slot pattern `(n₁p, n₂p, n₁m,
  n₂m)`: first `n₁p + n₂p` slots
are `true`, remaining `n₁m + n₂m` slots are `false`. -/
def slotSign (n₁p n₂p n₁m n₂m : ℕ) (j : Fin (n₁p + n₂p + n₁m + n₂m)) : Bool :=
  decide (j.val < n₁p + n₂p)

/-- Existence of a multi-alphabet insertion witness for shift `z` with canonical two-alphabet
slot pattern `(n₁p, n₂p, n₁m, n₂m)`, error set `P`, list length `K`, and constant `C₀`. -/
def HasTwoAlphabetWitness (W₁ W₂ : Finset G) (K : ℕ) (P : Finset G) (C₀ : ℝ)
    (n₁p n₂p n₁m n₂m : ℕ) (z : G) : Prop :=
  let r := n₁p + n₂p + n₁m + n₂m
  let R := slotAlphabet W₁ W₂ n₁p n₂p n₁m n₂m
  let side := slotSign n₁p n₂p n₁m n₂m
  ∃ (W : Type) (_ : Fintype W) (ν : W → ℝ) (a : W → (j : Fin r) → ↥(R j)),
    (∀ w, 0 ≤ ν w) ∧ (∑ w, ν w = 1) ∧
    (∀ w, 0 < ν w →
      z - ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a w j : G)) -
        (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a w j : G))) ∈ P) ∧
    (∀ (b : Bool) (J : Finset (Fin r)), J.Nonempty → (∀ j ∈ J, side j = b) →
      ∀ t : (j : ↥J) → ↥(R j.val),
        ∑ w ∈ Finset.univ.filter (fun w => ∀ j : ↥J, a w j.val = t j), ν w ≤
          C₀ * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R j).card : ℝ))

/-- Convert any finite insertion witness whose slot alphabets lie in `{W₁, W₂}` into a
canonical `HasTwoAlphabetWitness` with the same total slot count. -/
lemma hasTwoAlphabetWitness_of_general
    {W₁ W₂ P : Finset G} {K r : ℕ} {C₀ : ℝ} {z : G}
    {R : Fin r → Finset G} (hR_in : ∀ j, R j = W₁ ∨ R j = W₂)
    (side : Fin r → Bool)
    {W : Type} [Fintype W] (ν : W → ℝ) (a : W → (j : Fin r) → ↥(R j))
    (hν_nn : ∀ w, 0 ≤ ν w) (hν_sum : ∑ w, ν w = 1)
    (herr : ∀ w, 0 < ν w →
      z - ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a w j : G)) -
        (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a w j : G))) ∈ P)
    (hpres : ∀ (b : Bool) (J : Finset (Fin r)), J.Nonempty → (∀ j ∈ J, side j = b) →
      ∀ t : (j : ↥J) → ↥(R j.val),
        ∑ w ∈ Finset.univ.filter (fun w => ∀ j : ↥J, a w j.val = t j), ν w ≤
          C₀ * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R j).card : ℝ)) :
    ∃ n₁p n₂p n₁m n₂m : ℕ, n₁p + n₂p + n₁m + n₂m = r ∧
      HasTwoAlphabetWitness W₁ W₂ K P C₀ n₁p n₂p n₁m n₂m z := by
  classical
  let S₁p := Finset.univ.filter fun j : Fin r => side j = true ∧ R j = W₁
  let S₂p := Finset.univ.filter fun j : Fin r => side j = true ∧ R j ≠ W₁
  let S₁m := Finset.univ.filter fun j : Fin r => side j = false ∧ R j = W₁
  let S₂m := Finset.univ.filter fun j : Fin r => side j = false ∧ R j ≠ W₁
  let n₁p := S₁p.card; let n₂p := S₂p.card; let n₁m := S₁m.card; let n₂m := S₂m.card
  have hpart : n₁p + n₂p + n₁m + n₂m = r := by
    have hd1 : Disjoint S₁p S₂p := disjoint_left.mpr fun j heq_left heq_right =>
      (Finset.mem_filter.mp heq_right).2.2 (Finset.mem_filter.mp heq_left).2.2
    have hd2 : Disjoint S₁m S₂m := disjoint_left.mpr fun j heq_left heq_right =>
      (Finset.mem_filter.mp heq_right).2.2 (Finset.mem_filter.mp heq_left).2.2
    have hd12 : Disjoint (S₁p ∪ S₂p) (S₁m ∪ S₂m) :=
      disjoint_left.mpr fun j heq_left heq_right => by
      have ht : side j = true := by
        rcases Finset.mem_union.mp heq_left with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have hf : side j = false := by
        rcases Finset.mem_union.mp heq_right with h | h <;> exact (Finset.mem_filter.mp h).2.1
      rw [ht] at hf; exact Bool.noConfusion hf
    have hun : (S₁p ∪ S₂p) ∪ (S₁m ∪ S₂m) = Finset.univ := by
      ext j; simp only [S₁p, S₂p, S₁m, S₂m, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      cases side j <;> by_cases h : R j = W₁ <;> simp [h]
    calc n₁p + n₂p + n₁m + n₂m = (S₁p ∪ S₂p).card + (S₁m ∪ S₂m).card := by
          rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; ring
      _ = ((S₁p ∪ S₂p) ∪ (S₁m ∪ S₂m)).card :=
          (Finset.card_union_of_disjoint hd12).symm
      _ = r := by rw [hun, Finset.card_univ, Fintype.card_fin]
  refine ⟨n₁p, n₂p, n₁m, n₂m, hpart, ?_⟩
  let e1 : Fin n₁p ≃ ↥S₁p := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁p)).symm
  let e2 : Fin n₂p ≃ ↥S₂p := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂p)).symm
  let e3 : Fin n₁m ≃ ↥S₁m := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁m)).symm
  let e4 : Fin n₂m ≃ ↥S₂m := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂m)).symm
  -- Build bijection `e : Fin (n₁p + n₂p + n₁m + n₂m) ≃ Fin r`.
  let toF (j : Fin (n₁p + n₂p + n₁m + n₂m)) : Fin r :=
    if heq_left : j.val < n₁p then (e1 ⟨j.val, heq_left⟩).val
    else if heq_right : j.val < n₁p + n₂p then (e2 ⟨j.val - n₁p, by omega⟩).val
    else if hj_lt : j.val < n₁p + n₂p + n₁m then (e3 ⟨j.val - (n₁p +
      n₂p), by omega⟩).val
    else (e4 ⟨j.val - (n₁p + n₂p + n₁m), by omega⟩).val
  have htoF_mem : ∀ j,
      (j.val < n₁p → toF j ∈ S₁p) ∧
      (¬ j.val < n₁p → j.val < n₁p + n₂p → toF j ∈ S₂p) ∧
      (¬ j.val < n₁p + n₂p → j.val < n₁p + n₂p + n₁m → toF j ∈ S₁m) ∧
      (¬ j.val < n₁p + n₂p + n₁m → toF j ∈ S₂m) := by
    intro j
    refine ⟨fun heq_left => by simp [toF, heq_left], fun heq_left heq_right => by simp [toF,
      heq_left, heq_right],
      fun heq_right hj_lt => by simp [toF, show ¬ j.val < n₁p by omega, heq_right, hj_lt],
      fun hj_lt => by simp [toF, show ¬ j.val < n₁p by omega,
        show ¬ j.val < n₁p + n₂p by omega, hj_lt]⟩
  have htoF_inj : Function.Injective toF := by
    intro j₁ j₂ heq
    have hdis : ∀ x : Fin r, (x ∈ S₁p → x ∉ S₂p ∧ x ∉ S₁m ∧ x ∉ S₂m) ∧
        (x ∈ S₂p → x ∉ S₁m ∧ x ∉ S₂m) ∧ (x ∈ S₁m → x ∉ S₂m) :=
          fun x => by
      simp only [S₁p, S₂p, S₁m, S₂m, Finset.mem_filter, Finset.mem_univ, true_and]
      cases side x <;> by_cases h : R x = W₁ <;> simp [h]
    apply Fin.ext
    by_cases a1 : j₁.val < n₁p <;> by_cases b1 : j₂.val < n₁p
    · have htoF_eq : toF j₁ = (e1 ⟨j₁.val, a1⟩).val := by simp [toF, a1]
      have htoF_eq' : toF j₂ = (e1 ⟨j₂.val, b1⟩).val := by simp [toF, b1]
      have := e1.injective (Subtype.ext (htoF_eq.symm.trans (heq.trans htoF_eq')))
      exact congrArg (Fin.val : Fin n₁p → ℕ) this
    · exfalso
      have hm1 := (htoF_mem j₁).1 a1
      rw [heq] at hm1
      by_cases b2 : j₂.val < n₁p + n₂p
      · exact (hdis _).1 hm1 |>.1 ((htoF_mem j₂).2.1 b1 b2)
      · by_cases b3 : j₂.val < n₁p + n₂p + n₁m
        · exact (hdis _).1 hm1 |>.2.1 ((htoF_mem j₂).2.2.1 b2 b3)
        · exact (hdis _).1 hm1 |>.2.2 ((htoF_mem j₂).2.2.2 b3)
    · exfalso
      have hm2 := (htoF_mem j₂).1 b1
      rw [← heq] at hm2
      by_cases a2 : j₁.val < n₁p + n₂p
      · exact (hdis _).1 hm2 |>.1 ((htoF_mem j₁).2.1 a1 a2)
      · by_cases a3 : j₁.val < n₁p + n₂p + n₁m
        · exact (hdis _).1 hm2 |>.2.1 ((htoF_mem j₁).2.2.1 a2 a3)
        · exact (hdis _).1 hm2 |>.2.2 ((htoF_mem j₁).2.2.2 a3)
    · by_cases a2 : j₁.val < n₁p + n₂p <;> by_cases b2 : j₂.val < n₁p + n₂p
      · have htoF_eq : toF j₁ = (e2 ⟨j₁.val - n₁p, by omega⟩).val := by simp [toF,
          a1, a2]
        have htoF_eq' : toF j₂ = (e2 ⟨j₂.val - n₁p, by omega⟩).val := by simp [toF,
          b1, b2]
        have := congrArg Fin.val (e2.injective (Subtype.ext (htoF_eq.symm.trans (heq.trans
          htoF_eq'))))
        dsimp only at this; omega
      · exfalso
        have hm1 := (htoF_mem j₁).2.1 a1 a2; rw [heq] at hm1
        by_cases b3 : j₂.val < n₁p + n₂p + n₁m
        · exact (hdis _).2.1 hm1 |>.1 ((htoF_mem j₂).2.2.1 b2 b3)
        · exact (hdis _).2.1 hm1 |>.2 ((htoF_mem j₂).2.2.2 b3)
      · exfalso
        have hm2 := (htoF_mem j₂).2.1 b1 b2; rw [← heq] at hm2
        by_cases a3 : j₁.val < n₁p + n₂p + n₁m
        · exact (hdis _).2.1 hm2 |>.1 ((htoF_mem j₁).2.2.1 a2 a3)
        · exact (hdis _).2.1 hm2 |>.2 ((htoF_mem j₁).2.2.2 a3)
      · by_cases a3 : j₁.val < n₁p + n₂p + n₁m <;> by_cases b3 : j₂.val <
          n₁p + n₂p + n₁m
        · have htoF_eq : toF j₁ = (e3 ⟨j₁.val - (n₁p + n₂p), by omega⟩).val := by
            simp [toF, a1, a2, a3]
          have htoF_eq' : toF j₂ = (e3 ⟨j₂.val - (n₁p + n₂p), by omega⟩).val := by
              simp [toF, b1, b2, b3]
          have := congrArg Fin.val (e3.injective (Subtype.ext (htoF_eq.symm.trans
            (heq.trans htoF_eq'))))
          dsimp only at this; omega
        · exfalso
          have hm1 := (htoF_mem j₁).2.2.1 a2 a3; rw [heq] at hm1
          exact (hdis _).2.2 hm1 ((htoF_mem j₂).2.2.2 b3)
        · exfalso
          have hm2 := (htoF_mem j₂).2.2.1 b2 b3; rw [← heq] at hm2
          exact (hdis _).2.2 hm2 ((htoF_mem j₁).2.2.2 a3)
        · have htoF_eq : toF j₁ = (e4 ⟨j₁.val - (n₁p + n₂p + n₁m), by omega⟩).val :=
            by
            simp [toF, a1, a2, a3]
          have htoF_eq' : toF j₂ = (e4 ⟨j₂.val - (n₁p + n₂p +
            n₁m), by omega⟩).val := by
            simp [toF, b1, b2, b3]
          have := congrArg Fin.val (e4.injective (Subtype.ext (htoF_eq.symm.trans
            (heq.trans htoF_eq'))))
          dsimp only at this; omega
  let e : Fin (n₁p + n₂p + n₁m + n₂m) ≃ Fin r :=
    Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
      ⟨htoF_inj, by simp [hpart]⟩)
  have hside_e : ∀ j, side (e j) = slotSign n₁p n₂p n₁m n₂m j := by
    intro j
    by_cases heq_left : j.val < n₁p
    · have := (Finset.mem_filter.mp ((htoF_mem j).1 heq_left)).2.1
      simp [e, slotSign, this, show j.val < n₁p + n₂p by omega]
    · by_cases heq_right : j.val < n₁p + n₂p
      · have := (Finset.mem_filter.mp ((htoF_mem j).2.1 heq_left heq_right)).2.1
        simp [e, slotSign, this, heq_right]
      · by_cases hj_lt : j.val < n₁p + n₂p + n₁m
        · have := (Finset.mem_filter.mp ((htoF_mem j).2.2.1 heq_right hj_lt)).2.1
          simp [e, slotSign, this, heq_right]
        · have := (Finset.mem_filter.mp ((htoF_mem j).2.2.2 hj_lt)).2.1
          simp [e, slotSign, this, heq_right]
  have hR_e : ∀ j, R (e j) = slotAlphabet W₁ W₂ n₁p n₂p n₁m n₂m j := by
    intro j
    by_cases heq_left : j.val < n₁p
    · have := (Finset.mem_filter.mp ((htoF_mem j).1 heq_left)).2.2
      simp [e, slotAlphabet, this, heq_left]
    · by_cases heq_right : j.val < n₁p + n₂p
      · have hne := (Finset.mem_filter.mp ((htoF_mem j).2.1 heq_left heq_right)).2.2
        have hW2 := (hR_in (toF j)).resolve_left hne
        simp [e, slotAlphabet, hW2, heq_left, heq_right]
      · by_cases hj_lt : j.val < n₁p + n₂p + n₁m
        · have := (Finset.mem_filter.mp ((htoF_mem j).2.2.1 heq_right hj_lt)).2.2
          simp [e, slotAlphabet, this, heq_left, heq_right, hj_lt]
        · have hne := (Finset.mem_filter.mp ((htoF_mem j).2.2.2 hj_lt)).2.2
          have hW2 := (hR_in (toF j)).resolve_left hne
          simp [e, slotAlphabet, hW2, heq_left, heq_right, hj_lt]
  let a' (w : W) (j : Fin (n₁p + n₂p + n₁m + n₂m)) :
      ↥(slotAlphabet W₁ W₂ n₁p n₂p n₁m n₂m j) :=
    ⟨(a w (e j)).val, hR_e j ▸ (a w (e j)).prop⟩
  refine ⟨W, inferInstance, ν, a', hν_nn, hν_sum, ?_, ?_⟩
  · intro w hw
    have hsum_b (b : Bool) :
        ∑ j ∈ Finset.univ.filter (fun j =>
          slotSign n₁p n₂p n₁m n₂m j = b), (a' w j : G) =
        ∑ j ∈ Finset.univ.filter (fun j => side j = b), (a w j : G) := by
      refine Finset.sum_bij (fun j _ => e j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hside_e j).trans (Finset.mem_filter.mp hj).2⟩
      · intro _ _ _ _ h; exact e.injective h
      · intro j hj
        refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          e.apply_symm_apply j⟩
        have := hside_e (e.symm j); rw [e.apply_symm_apply] at this
        exact this.symm.trans (Finset.mem_filter.mp hj).2
      · intro _ _; rfl
    rw [hsum_b true, hsum_b false]
    exact herr w hw
  · intro b J hJne hJside t
    let J' : Finset (Fin r) := J.map e.toEmbedding
    have hJ'ne : J'.Nonempty := hJne.map
    have hJ'side : ∀ j ∈ J', side j = b := by
      intro j hj
      obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
      exact (hside_e j₀).trans (hJside j₀ hj₀)
    let t' (j : ↥J') : ↥(R j.val) :=
      let j₀ : Fin (n₁p + n₂p + n₁m + n₂m) := e.symm j.val
      have hj₀ : j₀ ∈ J := by
        obtain ⟨k, hk, hke⟩ := Finset.mem_map.mp j.prop
        have : j₀ = k := by dsimp only [j₀]; rw [← hke]; exact e.symm_apply_apply k
        rwa [this]
      ⟨(t ⟨j₀, hj₀⟩).val, by
        have hsymm := hR_e j₀; dsimp only [j₀] at hsymm; rw [e.apply_symm_apply] at hsymm
        rw [hsymm]; exact (t ⟨j₀, hj₀⟩).prop⟩
    have hfilt : (Finset.univ.filter fun w : W => ∀ j : ↥J, a' w j.val = t j) =
        (Finset.univ.filter fun w : W => ∀ j : ↥J', a w j.val = t' j) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h ⟨j, hj⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
        apply Subtype.ext
        have hcongr := congrArg Subtype.val (h ⟨k, hk⟩)
        simp only [a', t', Equiv.coe_toEmbedding] at hcongr ⊢
        rw [hcongr]
        exact congrArg (fun x : ↥J => (t x).val) (Subtype.ext (e.symm_apply_apply k).symm)
      · intro h ⟨k, hk⟩
        apply Subtype.ext
        have hcongr := congrArg Subtype.val (h ⟨e k, Finset.mem_map.mpr ⟨k, hk, rfl⟩⟩)
        simp only [a', t'] at hcongr ⊢
        rw [hcongr]
        exact congrArg (fun x : ↥J => (t x).val) (Subtype.ext (e.symm_apply_apply k))
    rw [hfilt]
    have hp := hpres b J' hJ'ne hJ'side t'
    have hprod : ∏ j ∈ J', ((R j).card : ℝ) =
        ∏ j ∈ J, ((slotAlphabet W₁ W₂ n₁p n₂p n₁m n₂m j).card : ℝ) := by
      dsimp only [J']; rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ => by simp [hR_e j]
    have hcard : J'.card = J.card := Finset.card_map _
    rwa [hprod, hcard] at hp

/-- Reusable two-alphabet insertion ball: builds a SINGLE symmetric ball `ballOn F_D r_D`
depending ONLY on `(Target, W₁, W₂, F₀, r₀, K, R_max, rad_mult,
  C₀)` that captures every shift
`z ∈ Target` admitting a `HasTwoAlphabetWitness` with at most `R_max` slots and error `ballOn F₀
(rad_mult * r₀)`. -/
theorem exists_two_alphabet_insertion_ball
    (Target W₁ W₂ F₀ : Finset G) {r₀ K R_max rad_mult : ℕ} {C₀ : ℝ}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hr₀ : 1 ≤ r₀) (hK : 1 ≤
      K) (hC₀ : 1 ≤ C₀) :
    ∃ (F_D : Finset G) (r_D : ℕ),
      F₀ ⊆ F_D ∧ r₀ ≤ r_D ∧
      ((F_D \ F₀).card : ℝ) ≤
        ((R_max + 1 : ℕ) : ℝ) ^ 4 * (64 * (3 : ℝ) ^ R_max * C₀ *
          (3 + 2 * (K : ℝ) * (R_max : ℝ) *
            Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2)) ∧
      r_D ≤ F_D.card + 2 * Target.card * rad_mult * r₀ + r₀ ∧
      ∀ (n₁p n₂p n₁m n₂m : ℕ), n₁p + n₂p + n₁m + n₂m ≤ R_max →
        ∀ z ∈ Target,
          HasTwoAlphabetWitness W₁ W₂ K (ballOn F₀ (rad_mult * r₀)) C₀ n₁p n₂p n₁m
            n₂m z →
          z ∈ ballOn F_D r_D := by
  classical
  let P_err := ballOn F₀ (rad_mult * r₀)
  have hPsym : -P_err = P_err := neg_ballOn F₀ _
  let Pat := Fin (R_max + 1) × Fin (R_max + 1) × Fin (R_max + 1) × Fin (R_max + 1)
  let validPat (p : Pat) : Prop := p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val ≤ R_max
  let P_set : Finset Pat := Finset.univ.filter validPat
  let capSet (p : Pat) : Finset G :=
    Target.filter fun z =>
      HasTwoAlphabetWitness W₁ W₂ K P_err C₀ p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val z
  have hper_pat : ∀ p ∈ P_set, ∃ B_p ⊆ capSet p,
      (B_p.card : ℝ) ≤ 64 * (3 : ℝ) ^ R_max * C₀ *
        (3 + 2 * (K : ℝ) * (R_max : ℝ) *
          Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2) ∧
      capSet p ⊆ ballOn B_p B_p.card + ballOn P_err (2 * (capSet p).card) := by
    intro p hp
    have hsum_le : p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val ≤ R_max :=
      (Finset.mem_filter.mp hp).2
    let r := p.1.val + p.2.1.val + p.2.2.1.val + p.2.2.2.val
    let R := slotAlphabet W₁ W₂ p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val
    let side := slotSign p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val
    have hRne : ∀ j : Fin r, (R j).Nonempty := fun j => by
      dsimp only [R, slotAlphabet]; split_ifs <;> assumption
    obtain ⟨B, hBsub, hBcard, hBcov⟩ :=
      insertion_capture (R := R) hK hRne side hPsym hC₀
      (fun z hz => (Finset.mem_filter.mp hz).2)
    refine ⟨B, hBsub, ?_, hBcov⟩
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmax_pos : (1 : ℝ) ≤ (max W₁.card W₂.card : ℝ) := by
      have hcardW₁_one : 1 ≤ W₁.card := Finset.card_pos.mpr hW₁
      exact_mod_cast hcardW₁_one.trans (le_max_left _ _)
    have hlog_max_nn : 0 ≤ Real.log (2 * (max W₁.card W₂.card : ℝ)) :=
      Real.log_nonneg (by linarith)
    have hsum_log : ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2 ≤
        (R_max : ℝ) * Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2 := by
      have hterm (j : Fin r) : Real.log (2 * ((R j).card : ℝ)) / Real.log 2 ≤
          Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2 := by
        refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) hlog2_pos.le
        · have := Finset.card_pos.mpr (hRne j); positivity
        · have hle : (R j).card ≤ max W₁.card W₂.card := by
            dsimp only [R, slotAlphabet]; split_ifs
            · exact le_max_left _ _
            · exact le_max_right _ _
            · exact le_max_left _ _
            · exact le_max_right _ _
          have : ((R j).card : ℝ) ≤ (max W₁.card W₂.card : ℝ) := by exact_mod_cast hle
          linarith
      calc ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2
          ≤ ∑ _j : Fin r, Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2 :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (r : ℝ) * (Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (R_max : ℝ) * (Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_le)
              (div_nonneg hlog_max_nn hlog2_pos.le)
        _ = (R_max : ℝ) * Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2 := by ring
    have h3pow : (3 : ℝ) ^ r ≤ (3 : ℝ) ^ R_max := pow_le_pow_right₀ (by norm_num) hsum_le
    refine hBcard.trans ?_
    have hbrack_le :
        3 + 2 * (K : ℝ) * ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2 ≤
        3 + 2 * (K : ℝ) * (R_max : ℝ) * Real.log (2 * (max W₁.card W₂.card : ℝ)) /
          Real.log 2 := by
      have hm := mul_le_mul_of_nonneg_left hsum_log (show 0 ≤ 2 * (K : ℝ) by positivity)
      have hring :
          2 * (K : ℝ) *
            ((R_max : ℝ) * Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2) =
          2 * (K : ℝ) * (R_max : ℝ) *
            Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2 := by ring
      rw [hring] at hm
      linarith
    have hbrack_nn : 0 ≤ 3 + 2 * (K : ℝ) * ∑ j : Fin r,
        Real.log (2 * ((R j).card : ℝ)) / Real.log 2 := by
      have hsum_nn : 0 ≤ ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2 :=
        Finset.sum_nonneg fun j _ => div_nonneg (Real.log_nonneg (by
          have : (1 : ℝ) ≤ ((R j).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (hRne j)
          linarith)) hlog2_pos.le
      positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3pow (by norm_num))
      (by linarith)) hbrack_le hbrack_nn (by positivity)
  choose B_of hB_sub hB_card hB_cov using hper_pat
  let B_all : Finset G := P_set.attach.biUnion fun p => B_of p.val p.prop
  let F_D : Finset G := F₀ ∪ B_all
  let r_D : ℕ := F_D.card + 2 * Target.card * rad_mult * r₀ + r₀
  refine ⟨F_D, r_D, Finset.subset_union_left, by omega, ?_, le_rfl, ?_⟩
  · have hdiff_sub : F_D \ F₀ ⊆ B_all := fun x hx => by
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp hx1).resolve_left hx2
    have hBall_le : (B_all.card : ℝ) ≤
        ∑ p ∈ P_set.attach, ((B_of p.val p.prop).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hPset_card : (P_set.attach.card : ℝ) ≤ ((R_max + 1 : ℕ) : ℝ) ^ 4 := by
      rw [Finset.card_attach]
      have hcardP_le : P_set.card ≤ Fintype.card Pat := Finset.card_le_univ _
      have hcard_eq : Fintype.card Pat = (R_max + 1) ^ 4 := by
        dsimp only [Pat]
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring
      exact_mod_cast hcardP_le.trans_eq hcard_eq
    have hmax_pos : (1 : ℝ) ≤ (max W₁.card W₂.card : ℝ) := by
      have hcardW₁_one : 1 ≤ W₁.card := Finset.card_pos.mpr hW₁
      exact_mod_cast hcardW₁_one.trans (le_max_left _ _)
    have hrhs_nn : 0 ≤ 64 * (3 : ℝ) ^ R_max * C₀ *
        (3 + 2 * (K : ℝ) * (R_max : ℝ) *
          Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2) := by
      have hlog_nn : 0 ≤ Real.log (2 * (max W₁.card W₂.card : ℝ)) :=
          Real.log_nonneg (by linarith)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    calc ((F_D \ F₀).card : ℝ) ≤ (B_all.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hdiff_sub
      _ ≤ ∑ p ∈ P_set.attach, ((B_of p.val p.prop).card : ℝ) := hBall_le
      _ ≤ ∑ _p ∈ P_set.attach, (64 * (3 : ℝ) ^ R_max * C₀ *
            (3 + 2 * (K : ℝ) * (R_max : ℝ) *
              Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2)) :=
          Finset.sum_le_sum fun p _ => hB_card p.val p.prop
      _ = (P_set.attach.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((R_max + 1 : ℕ) : ℝ) ^ 4 * _ := mul_le_mul_of_nonneg_right hPset_card hrhs_nn
  · intro n₁p n₂p n₁m n₂m hsum z hzT hwit
    let p : Pat :=
        (⟨n₁p, by omega⟩, ⟨n₂p, by omega⟩, ⟨n₁m, by omega⟩, ⟨n₂m, by omega⟩)
    have hp : p ∈ P_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩
    have hz_cap : z ∈ capSet p := Finset.mem_filter.mpr ⟨hzT, hwit⟩
    have hz_add := hB_cov p hp hz_cap
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.mp hz_add
    have hBp_sub : B_of p hp ⊆ F_D := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, hx⟩)
    have hBp_card : (B_of p hp).card ≤ F_D.card := Finset.card_le_card hBp_sub
    have hb₁' : b₁ ∈ ballOn F_D F_D.card := ballOn_mono hBp_sub hBp_card hb₁
    have hcap_le : (capSet p).card ≤ Target.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hb₂_1 : b₂ ∈ ballOn F₀ (2 * (capSet p).card * (rad_mult * r₀)) :=
      ballOn_ballOn_subset F₀ (2 * (capSet p).card) (rad_mult * r₀) hb₂
    have hb₂' : b₂ ∈ ballOn F_D (2 * Target.card * rad_mult * r₀) := by
      have hmul : 2 * (capSet p).card * (rad_mult * r₀) ≤ 2 * Target.card * rad_mult * r₀ :=
          by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right r₀
          (Nat.mul_le_mul_right rad_mult (Nat.mul_le_mul_left 2 hcap_le))
      exact ballOn_mono Finset.subset_union_left hmul hb₂_1
    have hsum_mem := add_mem_ballOn hb₁' hb₂'
    exact ballOn_mono Subset.rfl (by dsimp only [r_D]; omega) hsum_mem

end TripleSums
