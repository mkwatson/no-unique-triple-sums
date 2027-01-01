/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Separation

/-!
We stabilize the clusters used to choose the local radices and prepare the simultaneous exit
argument. (Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section
/-! ### Pair-multiset combinatorial helpers -/

section

variable {α : Type*}

/-- The two entries of an ordered pair, counted with multiplicity. -/
def bag2 (p : α × α) : Multiset α := p.1 ::ₘ p.2 ::ₘ 0

lemma bag2_eq_iff (p : α × α) (a b : α) :
    bag2 p = a ::ₘ b ::ₘ 0 ↔ (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a) := by
  constructor
  · intro h
    have hm : p.1 ∈ (a ::ₘ b ::ₘ 0 : Multiset α) := by rw [← h]; simp [bag2]
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
    rcases hm with hleft | hleft
    · rw [bag2, hleft] at h
      exact .inl ⟨hleft, (Multiset.cons_inj_left _).mp ((Multiset.cons_inj_right _).mp h)⟩
    · rw [bag2, hleft, Multiset.cons_swap a b] at h
      exact .inr ⟨hleft, (Multiset.cons_inj_left _).mp ((Multiset.cons_inj_right _).mp h)⟩
  · rintro (⟨hleft, hright⟩ | ⟨hleft, hright⟩)
    · simp [bag2, hleft, hright]
    · simp only [bag2, hleft, hright]; exact Multiset.cons_swap b a 0

lemma bag2_comm (a b : α) : (a ::ₘ b ::ₘ 0 : Multiset α) = b ::ₘ a ::ₘ 0 :=
  Multiset.cons_swap a b 0

lemma bag2_add_three (p₁ p₂ p₃ : α × α) :
    bag2 p₁ + bag2 p₂ + bag2 p₃ =
      p₁.1 ::ₘ p₁.2 ::ₘ p₂.1 ::ₘ p₂.2 ::ₘ p₃.1 ::ₘ p₃.2 ::ₘ 0 := by
  simp only [bag2, Multiset.cons_add, Multiset.zero_add]

lemma bag2_mem_extract {p : α × α} {x : α} (hx : x ∈ bag2 p) :
    ∃ v : α, bag2 p = x ::ₘ v ::ₘ 0 := by
  simp only [bag2, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨p.2, rfl⟩
  · exact ⟨p.1, bag2_comm p.1 p.2⟩

lemma two_pairs_b3_x {p₁ p₂ : α × α} {b x : α}
    (h : bag2 p₁ + bag2 p₂ = b ::ₘ b ::ₘ b ::ₘ x ::ₘ 0) :
    (bag2 p₁ = b ::ₘ b ::ₘ 0 ∧ bag2 p₂ = b ::ₘ x ::ₘ 0) ∨
    (bag2 p₁ = b ::ₘ x ::ₘ 0 ∧ bag2 p₂ = b ::ₘ b ::ₘ 0) := by
  have hall3 : ∀ u₁ u₂ u₃ : α, u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0 =
    b ::ₘ b ::ₘ b ::ₘ 0 →
      u₁ = b ∧ u₂ = b ∧ u₃ = b := by
    intro u₁ u₂ u₃ he
    have hm : ∀ z ∈ (u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0 : Multiset α), z = b := fun z hz => by
      rw [he] at hz
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> rfl
    exact ⟨hm _ (by simp), hm _ (by simp), hm _ (by simp)⟩
  have hx : x ∈ bag2 p₁ + bag2 p₂ := by rw [h]; simp
  rcases Multiset.mem_add.mp hx with hleft | hright
  · obtain ⟨v, hv⟩ := bag2_mem_extract hleft
    rw [hv, show b ::ₘ b ::ₘ b ::ₘ x ::ₘ 0 = x ::ₘ b ::ₘ b ::ₘ b ::ₘ 0 by
      rw [Multiset.cons_swap b x, Multiset.cons_swap b x, Multiset.cons_swap b x]] at h
    simp only [bag2, Multiset.cons_add, Multiset.zero_add] at h
    obtain ⟨hv_eq, hp1, hp2⟩ := hall3 v p₂.1 p₂.2 ((Multiset.cons_inj_right x).mp h)
    exact .inr ⟨by rw [hv, hv_eq, bag2_comm], by simp [bag2, hp1, hp2]⟩
  · obtain ⟨v, hv⟩ := bag2_mem_extract hright
    rw [hv, add_comm, show b ::ₘ b ::ₘ b ::ₘ x ::ₘ 0 = x ::ₘ b ::ₘ b ::ₘ b ::ₘ 0 by
      rw [Multiset.cons_swap b x, Multiset.cons_swap b x, Multiset.cons_swap b x]] at h
    simp only [bag2, Multiset.cons_add, Multiset.zero_add] at h
    obtain ⟨hv_eq, hp1, hp2⟩ := hall3 v p₁.1 p₁.2 ((Multiset.cons_inj_right x).mp h)
    exact .inl ⟨by simp [bag2, hp1, hp2], by rw [hv, hv_eq, bag2_comm]⟩

/-- When `u ∈ bag2 p₁` and no pair equals `{b, u}` or `{b, w}`,
then `p₁ = {u, w}` and `{p₂, p₃} = {{b, b}, {b, c}}`. -/
lemma six_pair_extract_first {p₁ p₂ p₃ : α × α} {b u w c : α}
    (h : bag2 p₁ + bag2 p₂ + bag2 p₃ = b ::ₘ b ::ₘ b ::ₘ u ::ₘ w ::ₘ c ::ₘ 0)
    (hu : u ∈ bag2 p₁)
    (hno_u : bag2 p₁ ≠ b ::ₘ u ::ₘ 0)
    (hno_w₂ : bag2 p₂ ≠ b ::ₘ w ::ₘ 0) (hno_w₃ : bag2 p₃ ≠ b ::ₘ w ::ₘ 0) :
    bag2 p₁ = u ::ₘ w ::ₘ 0 ∧
    ((bag2 p₂ = b ::ₘ b ::ₘ 0 ∧ bag2 p₃ = b ::ₘ c ::ₘ 0) ∨
     (bag2 p₂ = b ::ₘ c ::ₘ 0 ∧ bag2 p₃ = b ::ₘ b ::ₘ 0)) := by
  obtain ⟨v, hv⟩ := bag2_mem_extract hu
  rw [hv, add_assoc] at h
  simp only [Multiset.cons_add, Multiset.zero_add] at h
  rw [show b ::ₘ b ::ₘ b ::ₘ u ::ₘ w ::ₘ c ::ₘ 0 =
    u ::ₘ b ::ₘ b ::ₘ b ::ₘ w ::ₘ c ::ₘ 0 by
    rw [Multiset.cons_swap b u, Multiset.cons_swap b u, Multiset.cons_swap b u]] at h
  have hfifth := (Multiset.cons_inj_right u).mp h
  have hv_mem : v ∈ (b ::ₘ b ::ₘ b ::ₘ w ::ₘ c ::ₘ 0 :
    Multiset α) := by rw [← hfifth]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hv_mem
  rcases hv_mem with rfl | rfl | rfl | rfl | rfl
  · exact (hno_u (by rw [hv, bag2_comm])).elim
  · exact (hno_u (by rw [hv, bag2_comm])).elim
  · exact (hno_u (by rw [hv, bag2_comm])).elim
  · refine ⟨hv, ?_⟩
    rw [show b ::ₘ b ::ₘ b ::ₘ v ::ₘ c ::ₘ 0 =
      v ::ₘ b ::ₘ b ::ₘ b ::ₘ c ::ₘ 0 by
      rw [Multiset.cons_swap b v, Multiset.cons_swap b v, Multiset.cons_swap b v]] at hfifth
    exact two_pairs_b3_x ((Multiset.cons_inj_right v).mp hfifth)
  · exfalso
    rw [show b ::ₘ b ::ₘ b ::ₘ w ::ₘ v ::ₘ 0 =
      v ::ₘ b ::ₘ b ::ₘ b ::ₘ w ::ₘ 0 by
      rw [Multiset.cons_swap w v, Multiset.cons_swap b v, Multiset.cons_swap b v,
        Multiset.cons_swap b v]] at hfifth
    rcases two_pairs_b3_x ((Multiset.cons_inj_right v).mp hfifth) with ⟨_,
      hthird⟩ | ⟨hright, _⟩
    · exact hno_w₃ hthird
    · exact hno_w₂ hright

/-- Unified 6-slot pairing lemma for Claims 1 and 2: if 3 pairs sum to `{b, b, b, u, w, c}` and
no pair equals `{b, u}` or `{b, w}`, then the 3 pairs match `({b, b}, {b, c}, {u, w})` in some
order! -/
lemma six_pair_extract {p₁ p₂ p₃ : α × α} {b u w c : α}
    (h : bag2 p₁ + bag2 p₂ + bag2 p₃ = b ::ₘ b ::ₘ b ::ₘ u ::ₘ w ::ₘ c ::ₘ 0)
    (hno_u : bag2 p₁ ≠ b ::ₘ u ::ₘ 0 ∧ bag2 p₂ ≠ b ::ₘ u ::ₘ 0 ∧
      bag2 p₃ ≠ b ::ₘ u ::ₘ 0)
    (hno_w : bag2 p₁ ≠ b ::ₘ w ::ₘ 0 ∧ bag2 p₂ ≠ b ::ₘ w ::ₘ 0 ∧
      bag2 p₃ ≠ b ::ₘ w ::ₘ 0) :
    ∃ σ : Equiv.Perm (Fin 3),
      let ps : Fin 3 → α × α := ![p₁, p₂, p₃]
      let targets : Fin 3 → Multiset α := ![b ::ₘ b ::ₘ 0,
        b ::ₘ c ::ₘ 0, u ::ₘ w ::ₘ 0]
      ∀ i : Fin 3, bag2 (ps i) = targets (σ i) := by
  have hu : u ∈ bag2 p₁ + bag2 p₂ + bag2 p₃ := by rw [h]; simp
  rcases Multiset.mem_add.mp hu with hu12 | hu3
  · rcases Multiset.mem_add.mp hu12 with hu1 | hu2
    · obtain ⟨hleft, hlastPair⟩ := six_pair_extract_first h hu1 hno_u.1 hno_w.2.1 hno_w.2.2
      rcases hlastPair with ⟨hright, hthird⟩ | ⟨hright, hthird⟩
      · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, fun i => by
          fin_cases i <;> simp [hleft, hright, hthird, Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 0 2, fun i => by
          fin_cases i <;> simp [hleft, hright, hthird, Equiv.swap_apply_def]⟩
    · have h' : bag2 p₂ + bag2 p₁ + bag2 p₃ =
        b ::ₘ b ::ₘ b ::ₘ u ::ₘ w ::ₘ c ::ₘ 0 := by
        rwa [add_comm (bag2 p₂) (bag2 p₁)]
      obtain ⟨hright, houterPair⟩ := six_pair_extract_first h' hu2 hno_u.2.1 hno_w.1 hno_w.2.2
      rcases houterPair with ⟨hleft, hthird⟩ | ⟨hleft, hthird⟩
      · exact ⟨Equiv.swap 1 2, fun i => by
          fin_cases i <;> simp [hleft, hright, hthird, Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun i => by
          fin_cases i <;> simp [hleft, hright, hthird, Equiv.swap_apply_def]⟩
  · have h' : bag2 p₃ + bag2 p₁ + bag2 p₂ =
      b ::ₘ b ::ₘ b ::ₘ u ::ₘ w ::ₘ c ::ₘ 0 := by
      rw [← h]; ac_rfl
    obtain ⟨hthird, hfirstPair⟩ := six_pair_extract_first h' hu3 hno_u.2.2 hno_w.1 hno_w.2.1
    rcases hfirstPair with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
    · exact ⟨Equiv.refl _, fun i => by fin_cases i <;> simp [hleft, hright, hthird]⟩
    · exact ⟨Equiv.swap 0 1, fun i => by
        fin_cases i <;> simp [hleft, hright, hthird, Equiv.swap_apply_def]⟩

/-- If 3 pairs sum to `{b₁, b₁, b₁, b₂, y,
  c}` and no pair equals `{b₁,
y}`, then EITHER some pair equals `{y, b₂}`, OR the 3 pairs match `({b₁,
  b₁}, {b₁, b₂}, {y,
c})`. -/
lemma six_pair_force_adj_first {p₁ p₂ p₃ : α × α} {b₁ b₂ y c : α}
    (h : bag2 p₁ + bag2 p₂ + bag2 p₃ =
      b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ y ::ₘ c ::ₘ 0)
    (hy : y ∈ bag2 p₁) (hno : bag2 p₁ ≠ b₁ ::ₘ y ::ₘ 0) :
    bag2 p₁ = y ::ₘ b₂ ::ₘ 0 ∨
    (bag2 p₁ = y ::ₘ c ::ₘ 0 ∧
      ((bag2 p₂ = b₁ ::ₘ b₁ ::ₘ 0 ∧ bag2 p₃ = b₁ ::ₘ b₂ ::ₘ 0) ∨
       (bag2 p₂ = b₁ ::ₘ b₂ ::ₘ 0 ∧ bag2 p₃ = b₁ ::ₘ b₁ ::ₘ 0))) := by
  obtain ⟨v, hv⟩ := bag2_mem_extract hy
  rw [hv, add_assoc] at h
  simp only [Multiset.cons_add, Multiset.zero_add] at h
  rw [show b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ y ::ₘ c ::ₘ 0 =
    y ::ₘ b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ c ::ₘ 0 by
    rw [Multiset.cons_swap b₂ y, Multiset.cons_swap b₁ y, Multiset.cons_swap b₁ y,
      Multiset.cons_swap b₁ y]] at h
  have hfifth := (Multiset.cons_inj_right y).mp h
  have hv_mem : v ∈ (b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ c ::ₘ 0 :
    Multiset α) := by rw [← hfifth]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hv_mem
  rcases hv_mem with rfl | rfl | rfl | rfl | rfl
  · exact (hno (by rw [hv, bag2_comm])).elim
  · exact (hno (by rw [hv, bag2_comm])).elim
  · exact (hno (by rw [hv, bag2_comm])).elim
  · exact .inl hv
  · right
    refine ⟨hv, ?_⟩
    rw [show b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ v ::ₘ 0 =
      v ::ₘ b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ 0 by
      rw [Multiset.cons_swap b₂ v, Multiset.cons_swap b₁ v, Multiset.cons_swap b₁ v,
        Multiset.cons_swap b₁ v]] at hfifth
    exact two_pairs_b3_x ((Multiset.cons_inj_right v).mp hfifth)

lemma six_pair_force_adj {p₁ p₂ p₃ : α × α} {b₁ b₂ y c : α}
    (h : bag2 p₁ + bag2 p₂ + bag2 p₃ =
      b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ y ::ₘ c ::ₘ 0)
    (hno : bag2 p₁ ≠ b₁ ::ₘ y ::ₘ 0 ∧ bag2 p₂ ≠ b₁ ::ₘ y ::ₘ 0 ∧
      bag2 p₃ ≠ b₁ ::ₘ y ::ₘ 0) :
    (bag2 p₁ = y ::ₘ b₂ ::ₘ 0 ∨ bag2 p₂ = y ::ₘ b₂ ::ₘ 0 ∨
      bag2 p₃ = y ::ₘ b₂ ::ₘ 0) ∨
    (∃ σ : Equiv.Perm (Fin 3),
      let ps : Fin 3 → α × α := ![p₁, p₂, p₃]
      let targets : Fin 3 → Multiset α := ![b₁ ::ₘ b₁ ::ₘ 0,
        b₁ ::ₘ b₂ ::ₘ 0, y ::ₘ c ::ₘ 0]
      ∀ i : Fin 3, bag2 (ps i) = targets (σ i)) := by
  have hy : y ∈ bag2 p₁ + bag2 p₂ + bag2 p₃ := by rw [h]; simp
  rcases Multiset.mem_add.mp hy with hy12 | hy3
  · rcases Multiset.mem_add.mp hy12 with hy1 | hy2
    · rcases six_pair_force_adj_first h hy1 hno.1 with hleft | ⟨hleft, hlastPair⟩
      · exact .inl (.inl hleft)
      · right
        rcases hlastPair with ⟨hright, hthird⟩ | ⟨hright, hthird⟩
        · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, fun i => by
            fin_cases i <;> simp [hleft, hright, hthird, Equiv.swap_apply_def]⟩
        · exact ⟨Equiv.swap 0 2, fun i => by
            fin_cases i <;> simp [hleft, hright, hthird, Equiv.swap_apply_def]⟩
    · have h' : bag2 p₂ + bag2 p₁ + bag2 p₃ =
        b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ y ::ₘ c ::ₘ 0 := by
        rwa [add_comm (bag2 p₂) (bag2 p₁)]
      rcases six_pair_force_adj_first h' hy2 hno.2.1 with hright | ⟨hright, houterPair⟩
      · exact .inl (.inr (.inl hright))
      · right
        rcases houterPair with ⟨hleft, hthird⟩ | ⟨hleft, hthird⟩
        · exact ⟨Equiv.swap 1 2, fun i => by
            fin_cases i <;> simp [hleft, hright, hthird, Equiv.swap_apply_def]⟩
        · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun i => by
            fin_cases i <;> simp [hleft, hright, hthird, Equiv.swap_apply_def]⟩
  · have h' : bag2 p₃ + bag2 p₁ + bag2 p₂ =
      b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ y ::ₘ c ::ₘ 0 := by
      rw [← h]; ac_rfl
    rcases six_pair_force_adj_first h' hy3 hno.2.2 with hthird | ⟨hthird, hfirstPair⟩
    · exact .inl (.inr (.inr hthird))
    · right
      rcases hfirstPair with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
      · exact ⟨Equiv.refl _, fun i => by fin_cases i <;> simp [hleft, hright, hthird]⟩
      · exact ⟨Equiv.swap 0 1, fun i => by
          fin_cases i <;> simp [hleft, hright, hthird, Equiv.swap_apply_def]⟩

/-- If 3 pairs sum to `{b, b, b, y₁, y₂,
  y₃}` where `y₁, y₂, y₃`
are pairwise distinct and distinct from `b`, and no pair equals `{y₁, y₂}`, `{y₁, y₃}`, or
`{y₂, y₃}`, then the 3 pairs match `({b, y₁}, {b, y₂}, {b, y₃})` in some order! -/
lemma six_pair_indep_triple {p₁ p₂ p₃ : α × α} {b y₁ y₂ y₃ : α}
    (h : bag2 p₁ + bag2 p₂ + bag2 p₃ =
      b ::ₘ b ::ₘ b ::ₘ y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0)
    (hno12 : bag2 p₁ ≠ y₁ ::ₘ y₂ ::ₘ 0 ∧
      bag2 p₂ ≠ y₁ ::ₘ y₂ ::ₘ 0 ∧ bag2 p₃ ≠ y₁ ::ₘ y₂ ::ₘ 0)
    (hno13 : bag2 p₁ ≠ y₁ ::ₘ y₃ ::ₘ 0 ∧
      bag2 p₂ ≠ y₁ ::ₘ y₃ ::ₘ 0 ∧ bag2 p₃ ≠ y₁ ::ₘ y₃ ::ₘ 0)
    (hno23 : bag2 p₁ ≠ y₂ ::ₘ y₃ ::ₘ 0 ∧
      bag2 p₂ ≠ y₂ ::ₘ y₃ ::ₘ 0 ∧ bag2 p₃ ≠ y₂ ::ₘ y₃ ::ₘ 0) :
    ∃ σ : Equiv.Perm (Fin 3),
      let ps : Fin 3 → α × α := ![p₁, p₂, p₃]
      let targets : Fin 3 → Multiset α := ![b ::ₘ y₁ ::ₘ 0,
        b ::ₘ y₂ ::ₘ 0, b ::ₘ y₃ ::ₘ 0]
      ∀ i : Fin 3, bag2 (ps i) = targets (σ i) := by
  have hun : p₁.1 ::ₘ p₁.2 ::ₘ p₂.1 ::ₘ p₂.2 ::ₘ p₃.1 ::ₘ p₃.2 ::ₘ 0 =
      b ::ₘ b ::ₘ b ::ₘ y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0 := by
    rw [← bag2_add_three]; exact h
  have h2pairs_no (q₁ q₂ : α × α) (he : bag2 q₁ + bag2 q₂ =
    b ::ₘ y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0)
      (hbag2_ne : bag2 q₁ ≠ y₁ ::ₘ y₂ ::ₘ 0 ∧ bag2 q₂ ≠ y₁ ::ₘ y₂ ::ₘ 0)
      (hbag2_ne'' : bag2 q₁ ≠ y₁ ::ₘ y₃ ::ₘ 0 ∧ bag2 q₂ ≠ y₁ ::ₘ y₃ ::ₘ 0)
      (hbag2_ne' : bag2 q₁ ≠ y₂ ::ₘ y₃ ::ₘ 0 ∧
        bag2 q₂ ≠ y₂ ::ₘ y₃ ::ₘ 0) : False := by
    have hkill (r₁ r₂ : α × α) (hre : bag2 r₁ + bag2 r₂ =
      b ::ₘ y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0)
        (hb : b ∈ bag2 r₁)
        (hr12 : bag2 r₂ ≠ y₁ ::ₘ y₂ ::ₘ 0) (hr13 :
          bag2 r₂ ≠ y₁ ::ₘ y₃ ::ₘ 0)
        (hr23 : bag2 r₂ ≠ y₂ ::ₘ y₃ ::ₘ 0) : False := by
      obtain ⟨v, hv⟩ := bag2_mem_extract hb
      rw [hv] at hre
      simp only [Multiset.cons_add, Multiset.zero_add] at hre
      have hreSpec := (Multiset.cons_inj_right b).mp hre
      have hvm : v ∈ (y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0 :
        Multiset α) := by rw [← hreSpec]; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hvm
      rcases hvm with rfl | rfl | rfl
      · exact hr23 ((Multiset.cons_inj_right v).mp hreSpec)
      · rw [Multiset.cons_swap y₁ v] at hreSpec
        exact hr13 ((Multiset.cons_inj_right v).mp hreSpec)
      · rw [Multiset.cons_swap y₂ v, Multiset.cons_swap y₁ v] at hreSpec
        exact hr12 ((Multiset.cons_inj_right v).mp hreSpec)
    have hb : b ∈ bag2 q₁ + bag2 q₂ := by rw [he]; simp
    rcases Multiset.mem_add.mp hb with hb1 | hb2
    · exact hkill q₁ q₂ he hb1 hbag2_ne.2 hbag2_ne''.2 hbag2_ne'.2
    · exact hkill q₂ q₁ (by rwa [add_comm]) hb2 hbag2_ne.1 hbag2_ne''.1 hbag2_ne'.1
  rcases three_pairs_loop_or_match (p := ![p₁, p₂, p₃]) hun with ⟨i,
    hi1, hi2⟩ | ⟨q, hq_pair, hq_bag⟩
  · exfalso
    fin_cases i
    · dsimp at hi1 hi2
      have hbb : bag2 p₁ = b ::ₘ b ::ₘ 0 := by simp [bag2, hi1, hi2]
      rw [hbb, add_assoc] at h
      simp only [Multiset.cons_add, Multiset.zero_add] at h
      exact h2pairs_no p₂ p₃ ((Multiset.cons_inj_right b).mp ((Multiset.cons_inj_right b).mp h))
        ⟨hno12.2.1, hno12.2.2⟩ ⟨hno13.2.1, hno13.2.2⟩ ⟨hno23.2.1, hno23.2.2⟩
    · dsimp at hi1 hi2
      have hbb : bag2 p₂ = b ::ₘ b ::ₘ 0 := by simp [bag2, hi1, hi2]
      have h' : bag2 p₂ + (bag2 p₁ + bag2 p₃) =
        b ::ₘ b ::ₘ b ::ₘ y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0 := by
        rw [← h]; ac_rfl
      rw [hbb] at h'
      simp only [Multiset.cons_add, Multiset.zero_add] at h'
      exact h2pairs_no p₁ p₃ ((Multiset.cons_inj_right b).mp
        ((Multiset.cons_inj_right b).mp h'))
        ⟨hno12.1, hno12.2.2⟩ ⟨hno13.1, hno13.2.2⟩ ⟨hno23.1, hno23.2.2⟩
    · dsimp at hi1 hi2
      have hbb : bag2 p₃ = b ::ₘ b ::ₘ 0 := by simp [bag2, hi1, hi2]
      have h' : bag2 p₃ + (bag2 p₁ + bag2 p₂) =
        b ::ₘ b ::ₘ b ::ₘ y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0 := by
        rw [← h]; ac_rfl
      rw [hbb] at h'
      simp only [Multiset.cons_add, Multiset.zero_add] at h'
      exact h2pairs_no p₁ p₂ ((Multiset.cons_inj_right b).mp
        ((Multiset.cons_inj_right b).mp h'))
        ⟨hno12.1, hno12.2.1⟩ ⟨hno13.1, hno13.2.1⟩ ⟨hno23.1, hno23.2.1⟩
  · -- Extract permutation `σ : Equiv.Perm (Fin 3)` with `q i = ![y₁, y₂, y₃] (σ i)`.
    have hpair2 : ∀ a₁ a₂ c₁ c₂ : α,
      a₁ ::ₘ a₂ ::ₘ 0 = c₁ ::ₘ c₂ ::ₘ 0 →
        (a₁ = c₁ ∧ a₂ = c₂) ∨ (a₁ = c₂ ∧ a₂ = c₁) :=
          fun a₁ a₂ c₁ c₂ h => by
      have hm : a₁ ∈ (c₁ ::ₘ c₂ ::ₘ 0 : Multiset α) := by rw [← h]; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
      rcases hm with rfl | rfl
      · exact .inl ⟨rfl, (Multiset.cons_inj_left _).mp ((Multiset.cons_inj_right _).mp h)⟩
      · rw [Multiset.cons_swap c₁ a₁] at h
        exact .inr ⟨rfl, (Multiset.cons_inj_left _).mp ((Multiset.cons_inj_right _).mp h)⟩
    have hbag_of (i : Fin 3) : bag2 ((![p₁, p₂, p₃] : Fin 3 →
      α × α) i) = b ::ₘ q i ::ₘ 0 := by
      exact (bag2_eq_iff _ b (q i)).mpr (hq_pair i)
    have hperm : ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, q i = (![y₁,
      y₂, y₃] : Fin 3 → α) (σ i) := by
      have hm0 : q 0 ∈ (y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0 :
        Multiset α) := by rw [← hq_bag]; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm0
      rcases hm0 with e0 | e0 | e0
      · rw [e0] at hq_bag
        rcases hpair2 _ _ _ _ ((Multiset.cons_inj_right _).mp hq_bag) with ⟨e1,
          e2⟩ | ⟨e1, e2⟩
        · exact ⟨Equiv.refl _, fun i => by fin_cases i <;> simp [e0, e1, e2]⟩
        · exact ⟨Equiv.swap 1 2, fun i => by fin_cases i <;> simp [e0,
            e1, e2, Equiv.swap_apply_def]⟩
      · rw [e0, Multiset.cons_swap y₁ y₂] at hq_bag
        rcases hpair2 _ _ _ _ ((Multiset.cons_inj_right _).mp hq_bag) with ⟨e1,
          e2⟩ | ⟨e1, e2⟩
        · exact ⟨Equiv.swap 0 1, fun i => by fin_cases i <;> simp [e0,
            e1, e2, Equiv.swap_apply_def]⟩
        · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun i => by
            fin_cases i <;> simp [e0, e1, e2, Equiv.swap_apply_def]⟩
      · rw [e0, show y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0 = y₃ ::ₘ y₁ ::ₘ y₂ ::ₘ 0 by
          rw [Multiset.cons_swap y₂ y₃, Multiset.cons_swap y₁ y₃]] at hq_bag
        rcases hpair2 _ _ _ _ ((Multiset.cons_inj_right _).mp hq_bag) with ⟨e1,
          e2⟩ | ⟨e1, e2⟩
        · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, fun i => by
            fin_cases i <;> simp [e0, e1, e2, Equiv.swap_apply_def]⟩
        · exact ⟨Equiv.swap 0 2, fun i => by fin_cases i <;> simp [e0,
            e1, e2, Equiv.swap_apply_def]⟩
    obtain ⟨σ, hσ⟩ := hperm
    refine ⟨σ, fun i => ?_⟩
    rw [hbag_of i, hσ i]
    generalize σ i = j
    fin_cases j <;> rfl

/-- Converting `∀ u₁ ∈ F 0, ∀ u₂ ∈ F 1, ∀ u₃ ∈ F 2, {x 0, x 1, x 2} ≠ {u₁,
  u₂, u₃}` into
non-existence of a matching permutation `σ : Equiv.Perm (Fin 3)`. -/
lemma not_perm_match_of_exit {x : Fin 3 → α} {F : Fin 3 → Finset α}
    (hex : ∀ u₀ ∈ F 0, ∀ u₁ ∈ F 1, ∀ u₂ ∈ F 2,
      ({x 0, x 1, x 2} : Multiset α) ≠ {u₀, u₁, u₂}) :
    ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, x i ∈ F (σ i) := by
  rintro ⟨σ, hσ⟩
  have hF_mem'' : x (σ.symm 0) ∈ F 0 := by simpa using hσ (σ.symm 0)
  have hF_mem : x (σ.symm 1) ∈ F 1 := by simpa using hσ (σ.symm 1)
  have hF_mem' : x (σ.symm 2) ∈ F 2 := by simpa using hσ (σ.symm 2)
  apply hex (x (σ.symm 0)) hF_mem'' (x (σ.symm 1)) hF_mem (x (σ.symm 2)) hF_mem'
  have hmap : ({0, 1, 2} : Multiset (Fin 3)) = {σ.symm 0, σ.symm 1, σ.symm 2} := by
    have hfin : (univ : Finset (Fin 3)) = univ.image σ.symm := by
      ext j; simp only [mem_univ, mem_image, true_and, true_iff]
      exact ⟨σ j, by simp⟩
    have hv := congrArg Finset.val hfin
    rw [Finset.image_val_of_injOn σ.symm.injective.injOn] at hv
    have huniv : (univ : Finset (Fin 3)).val = {0, 1, 2} := by decide
    rw [huniv] at hv
    simpa [Multiset.insert_eq_cons] using hv
  have := congrArg (Multiset.map x) hmap
  simpa [Multiset.insert_eq_cons] using this

end

/-! ### Stabilized cluster exits and `B₄` dichotomy on a `CleanState` -/

section StabilizedExits

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]

/-- Shorthand for the current error ball `errors = signedBall st.R₀ st.D₀ + signedBall st.R₁
st.S₁`. -/
abbrev cleanE {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) : Finset G :=
  signedBall st.R₀ st.D₀ + signedBall st.R₁ st.S₁

/-- Shorthand for the Level-3 peeling ball `F₃ = r3 6 • cleanE st + signedBall (r3 6)
st.suite.P₃`. -/
abbrev cleanF3 {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) : Finset G :=
  (r3 6) • cleanE st + signedBall (r3 6) st.suite.P₃

/-- Single-pair fibre `A ∩ (u + v + cleanE st)`. -/
def pairFibre {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) (u v : G) : Finset G :=
  A ∩ ((cleanE st).image fun e => u + v + e)

/-- Exchanging the two letters leaves the pair fibre unchanged. -/
lemma pairFibre_comm {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) (u v : G) :
    pairFibre st u v = pairFibre st v u := by
  simp [pairFibre, add_comm u v]

open scoped Classical in
/-- Package of stabilized cluster fibres, simultaneous triple exits on all single-pair and
stabilized cluster fibres, and the `B₄` local radix dichotomy on `st.Y'`. -/
structure StabilizedExits {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) where
  /-- The stabilized cluster of a letter. -/
  Cl : G → Finset G
  hCl_sub : ∀ b ∈ st.V, Cl b ⊆ st.V
  hCl_self : ∀ b ∈ st.V, b ∈ Cl b
  hCl_diam : ∀ b ∈ st.V, ∀ v ∈ Cl b, v - b ∈ V_max • cleanF3 st
  hCl_stab : ∀ b ∈ st.V, ∀ v ∈ Cl b, ∀ a ∈ st.V,
    Cost2 (cleanE st) st.suite.P₃ (r3 6) (v - a) → a ∈ Cl b
  /-- A representative in the cluster of the chosen neighbour. -/
  vtilde : G → G → G
  /-- An element of `A` near the sum of a letter and its representative. -/
  atilde : G → G → G
  hvtilde_mem : ∀ y ∈ st.Y', ∀ b ∈ st.partners y, vtilde y b ∈ Cl b
  hatilde_mem : ∀ y ∈ st.Y', ∀ b ∈ st.partners y,
    atilde y b ∈ A ∧ atilde y b - (y + vtilde y b) ∈ cleanE st
  hvtilde_sep : ∀ y ∈ st.Y', ∀ b₁ ∈ st.partners y,
    ∀ b₂ ∈ st.partners y, b₁ ≠ b₂ →
    ¬ Cost2 (cleanE st) st.suite.P₃ (2 * r3 6) (vtilde y b₁ - vtilde y b₂)
  /-- A symmetric choice from each nonempty pair fibre. -/
  apair : G → G → G
  hapair_comm : ∀ u v, apair u v = apair v u
  hapair_mem : ∀ u ∈ st.Y', ∀ v ∈ st.Y', (pairFibre st u v).Nonempty →
    apair u v ∈ pairFibre st u v
  /-- Simultaneous exit for three fibres chosen from `Utilde` or `pairFibre`. -/
  hexit_gen : ∀ (a₁ a₂ a₃ : G) (F₁ F₂ F₃ : Finset G),
    ((∃ y ∈ st.Y', ∃ b ∈ st.partners y, a₁ = atilde y b ∧
        F₁ = (Cl b).biUnion fun v => pairFibre st y v) ∨
      (∃ u ∈ st.Y', ∃ v ∈ st.Y', (pairFibre st u v).Nonempty ∧
        a₁ = apair u v ∧ F₁ = pairFibre st u v)) →
    ((∃ y ∈ st.Y', ∃ b ∈ st.partners y, a₂ = atilde y b ∧
        F₂ = (Cl b).biUnion fun v => pairFibre st y v) ∨
      (∃ u ∈ st.Y', ∃ v ∈ st.Y', (pairFibre st u v).Nonempty ∧
        a₂ = apair u v ∧ F₂ = pairFibre st u v)) →
    ((∃ y ∈ st.Y', ∃ b ∈ st.partners y, a₃ = atilde y b ∧
        F₃ = (Cl b).biUnion fun v => pairFibre st y v) ∨
      (∃ u ∈ st.Y', ∃ v ∈ st.Y', (pairFibre st u v).Nonempty ∧
        a₃ = apair u v ∧ F₃ = pairFibre st u v)) →
    ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A,
      x₁ + x₂ + x₃ = a₁ + a₂ + a₃ ∧
      ∀ u₁ ∈ F₁, ∀ u₂ ∈ F₂, ∀ u₃ ∈ F₃, ({x₁,
        x₂, x₃} : Multiset G) ≠ {u₁, u₂, u₃}
  /-- `B₄ := {y ∈ Y' : HasNo3Tuple V errors P₃ (2 * r3 6) y}`. -/
  B₄ : Finset G
  hB4_def : B₄ = st.Y'.filter fun y => HasNo3Tuple st.V (cleanE st) st.suite.P₃ (2 * r3 6) y
  hB4_loop : ∀ y ∈ B₄, (pairFibre st y y).Nonempty
  hB4_5tuple : ∀ y ∈ B₄, ∃ u₁ ∈ st.V, ∃ u₂ ∈ st.V,
    ∃ u₃ ∈ st.V, ∃ u₄ ∈ st.V, ∃ u₅ ∈ st.V,
    ¬ (u₁ = y ∧ u₂ = y ∧ u₃ = y ∧ u₄ = y ∧ u₅ = y) ∧
    Cost2 (cleanE st) st.suite.P₃ (2 * r3 6) ((5 : ℕ) • y - (u₁ +
      u₂ + u₃ + u₄ + u₅))

/-- `cleanF3 st` is contained in the isolation ball `D_star` of `st` (and so is any `k •
cleanF3 st` for `k ≤ 4 * (V_max + 1)`). -/
lemma nsmul_cleanF3_sub_Dstar {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    {k : ℕ} (hk : k ≤ 4 * (V_max + 1)) :
    k • cleanF3 st ⊆
      signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * st.R₀)
          (groupFractions st.D₀ (6 ^ d)) +
        signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * (st.R₁ + 1))
          (groupFractions (st.S₁ ∪ st.suite.P₃) (6 ^ d)) := by
  have hk_ge1 : 1 ≤ 6 ^ d := Nat.one_le_pow d 6 (by decide)
  have hP_gt1 : 1 < (Nat.card G).minFac := by
    have : 1 < 6 ^ d := one_lt_pow₀ (by decide) hd.ne'; omega
  have hr3_6 : r3 6 = 171 := (r_chain_mono 6).2.2.2.2.2.2
  have hL : k * r3 6 ≤ max (684 * 42 ^ d) (4 * (V_max + 1) * 171) := by
    have hk_le : k * r3 6 ≤ 4 * (V_max + 1) * 171 := by
      rw [hr3_6]
      exact Nat.mul_le_mul_right 171 hk
    exact hk_le.trans (le_max_right _ _)
  intro x hx
  dsimp only [cleanF3] at hx
  rw [nsmul_add, ← mul_nsmul, mul_comm (r3 6), signedBall_nsmul, nsmul_twoPoolBall] at hx
  obtain ⟨e, he, p, hp, rfl⟩ := mem_add.mp hx
  obtain ⟨e₀, he₀, e₁, he₁, rfl⟩ := mem_add.mp he
  rw [show e₀ + e₁ + p = e₀ + (e₁ + p) by abel]
  refine add_mem_add ?_ ?_
  · exact signedBall_subset_signedBall (groupFractions_subset_self st.D₀ hk_ge1 hP_gt1)
      (signedBall_mono_radius (Nat.mul_le_mul_right st.R₀ hL) st.D₀ he₀)
  · have he₁' : e₁ ∈ signedBall (k * r3 6 * st.R₁) (st.S₁ ∪ st.suite.P₃) :=
      signedBall_subset_signedBall subset_union_left he₁
    have hp' : p ∈ signedBall (k * r3 6) (st.S₁ ∪ st.suite.P₃) :=
      signedBall_subset_signedBall subset_union_right hp
    have hsum := signedBall_add_mem he₁' hp'
    rw [show k * r3 6 * st.R₁ + k * r3 6 = k * r3 6 * (st.R₁ + 1) by ring] at hsum
    exact signedBall_subset_signedBall (groupFractions_subset_self _ hk_ge1 hP_gt1)
      (signedBall_mono_radius (Nat.mul_le_mul_right (st.R₁ + 1) hL) _ hsum)

/-- Every `y ∈ st.Y` is isolated from all `v ∈ st.V` at radius `k • cleanF3 st` (`k ≤ 4 *
(V_max + 1)`). In particular `y ≠ 0` and `¬ Cost2 E P₃ (2 * r3 6) (y - v)` for `v ≠ y`. -/
lemma isolated_of_mem_Y {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    {y v : G} (hy : y ∈ st.Y) (hv : v ∈ st.V) (hne : y ≠ v)
    {k : ℕ} (hk : k ≤ 4 * (V_max + 1)) :
    y - v ∉ k • cleanF3 st :=
  fun hmem => st.hiso y hy v hv hne (nsmul_cleanF3_sub_Dstar st hd hP_den hk hmem)

/-- If `y ∈ st.Y'`, `a ∈ st.V`, and `Cost2 (cleanE st) st.suite.P₃ (r3 6) (y - a)`, then `a =
y`. -/
lemma eq_of_cost2_Y' {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    {y a : G} (hy : y ∈ st.Y') (ha : a ∈ st.V)
    (hc : Cost2 (cleanE st) st.suite.P₃ (r3 6) (y - a)) : a = y := by
  by_contra hne
  have hyY : y ∈ st.Y := by rw [st.hY'_eq] at hy; exact (mem_sdiff.mp hy).1
  have hcleanF3_mem : y - a ∈ (1 : ℕ) • cleanF3 st := by rw [one_nsmul]; exact hc
  exact isolated_of_mem_Y st hd hP_den hyY ha (Ne.symm hne) (by omega : 1 ≤ 4 * (V_max +
    1)) hcleanF3_mem

/-- If `y ∈ st.Y'`, then `y ≠ 0` and `¬ Cost2 (cleanE st) st.suite.P₃ (r3 6) y`. -/
lemma not_cost2_zero_Y' {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    {y : G} (hy : y ∈ st.Y') :
    y ≠ 0 ∧ ¬ Cost2 (cleanE st) st.suite.P₃ (r3 6) y := by
  have hyY : y ∈ st.Y := by rw [st.hY'_eq] at hy; exact (mem_sdiff.mp hy).1
  have hy0 : y ≠ 0 := by
    rw [st.hY_eq] at hyY
    intro hzero; exact (mem_sdiff.mp hyY).2 (hzero ▸ st.h0B)
  refine ⟨hy0, fun hc => ?_⟩
  have h0eq : (0 : G) = y := eq_of_cost2_Y' st hd hP_den hy st.h0V (by simpa using hc)
  exact hy0 h0eq.symm

/-- `setup_stabilized_exits`. On any `CleanState` (`2 ≤ V_max`, `3 * (2 * m + 1) ^ 6 + 4 <
tau_weak`), applies the score dichotomy once to the ball `signedBall L₀ st.D₀ + signedBall L₁
(st.S₁ ∪ st.suite.P₃)` (`L₀ = (2 V_max + 2) * r3 6 * R₀`, `L₁ = (2 V_max +
  2) * r3 6 * (R₁ +
1)`), returning EITHER a cyclic orbit in its linear dilate OR a full `StabilizedExits st`
package! -/
theorem setup_stabilized_exits {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    (hV2 : 2 ≤ V_max) (hU32 : Uniform A 3 2)
    (htau_big : 3 * (2 * (7 * d_ss ^ 7) + 1) ^ 6 + 4 < tau_weak) :
    let L₀ := (2 * V_max + 2) * r3 6 * st.R₀
    let L₁ := (2 * V_max + 2) * r3 6 * (st.R₁ + 1)
    let D₁ := st.S₁ ∪ st.suite.P₃
    (∃ x ∈ A - A, x ≠ 0 ∧ ∀ m : ℤ,
      m • x ∈ signedBall (3 * L₀ * (st.D₀.card + D₁.card)) st.D₀ +
        signedBall (3 * L₁ * (st.D₀.card + D₁.card)) D₁) ∨
    Nonempty (StabilizedExits st) := by
  classical
  intro L₀ L₁ D₁
  let errors := cleanE st
  let F₃ := cleanF3 st
  have h0E : (0 : G) ∈ errors := zero_mem_twoPoolBall st.D₀ st.S₁ st.R₀ st.R₁
  have hsymE : ∀ x ∈ errors, -x ∈ errors := fun _ hx => neg_mem_twoPoolBall hx
  have h0F3 : (0 : G) ∈ F₃ := by
    have hzero := add_mem_add (zero_mem_nsmul_of_zero h0E (r3 6))
      (zero_mem_signedBall (r3 6) st.suite.P₃)
    simpa only [add_zero] using hzero
  have hsymF3 : ∀ x ∈ F₃, -x ∈ F₃ := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    rw [neg_add]; exact add_mem_add (neg_mem_nsmul_of_symm hsymE ha) (neg_mem_signedBall hb)
  -- stabilized cluster `Cl b = V_{j(b)}(b)` for every `b ∈ st.V`.
  have hYB_union : st.Y ∪ st.pairSet = st.V := by
    rw [st.hY_eq, sdiff_union_of_subset st.hB_sub]
  have hB_le_V : st.pairSet.card ≤ V_max := (card_le_card st.hB_sub).trans st.hV_le
  have hstab_ex (b : G) : ∃ j : ℕ, b ∈ st.V → j ≤ st.pairSet.card ∧
      st.V.filter (fun v => v - b ∈ (j + 1) • F₃) = st.V.filter (fun v =>
        v - b ∈ j • F₃) := by
    by_cases hb : b ∈ st.V
    · have hD_sub : ∀ j ≤ st.pairSet.card + 1, j • F₃ ⊆
          signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * st.R₀)
              (groupFractions st.D₀ (6 ^ d)) +
            signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * (st.R₁ + 1))
              (groupFractions (st.S₁ ∪ st.suite.P₃) (6 ^ d)) := fun j hj =>
        nsmul_cleanF3_sub_Dstar st hd hP_den (by omega)
      obtain ⟨j, hj, heq⟩ := stabilized_cluster_chain st.Y st.pairSet F₃ _ h0F3 hsymF3
        hD_sub (fun y hy v hv hne => st.hiso y hy v (hYB_union ▸ hv) hne) b (hYB_union ▸ hb)
      rw [hYB_union] at heq
      exact ⟨j, fun _ => ⟨hj, heq⟩⟩
    · exact ⟨0, fun h => (hb h).elim⟩
  choose jb hjb using hstab_ex
  let Cl (b : G) : Finset G := st.V.filter fun v => v - b ∈ (jb b) • F₃
  have hCl_sub (b : G) (_ : b ∈ st.V) : Cl b ⊆ st.V := filter_subset _ _
  have hCl_self (b : G) (hb : b ∈ st.V) : b ∈ Cl b :=
    mem_filter.mpr ⟨hb, by rw [sub_self]; exact zero_mem_nsmul_of_zero h0F3 _⟩
  have hCl_diam (b : G) (hb : b ∈ st.V) (v : G) (hv : v ∈ Cl b) : v - b ∈ V_max • F₃ :=
    nsmul_subset_nsmul_of_zero h0F3 ((hjb b hb).1.trans hB_le_V) (mem_filter.mp hv).2
  have hCl_stab (b : G) (hb : b ∈ st.V) (v : G) (hv : v ∈ Cl b) (a : G) (ha : a ∈ st.V)
      (hc : Cost2 errors st.suite.P₃ (r3 6) (v - a)) : a ∈ Cl b := by
    have hv_b : v - b ∈ (jb b) • F₃ := (mem_filter.mp hv).2
    have ha_v : a - v ∈ F₃ := by
      have : -(v - a) ∈ F₃ := hsymF3 _ hc
      simpa [neg_sub] using this
    have ha_b : a - b ∈ (jb b + 1) • F₃ := by
      rw [succ_nsmul, show a - b = (v - b) + (a - v) by abel]
      exact add_mem_add hv_b ha_v
    have hmem : a ∈ st.V.filter fun w => w - b ∈ (jb b + 1) • F₃ :=
      mem_filter.mpr ⟨ha, ha_b⟩
    rw [(hjb b hb).2] at hmem
    exact hmem
  -- apply `two_pool_rational_score_dichotomy` at `(L₀, L₁)`.
  rcases two_pool_rational_score_dichotomy A st.D₀ D₁ L₀ L₁ with horb | ⟨f_sc,
    hsep, htri⟩
  · exact .inl horb
  right
  let F_ball := signedBall L₀ st.D₀ + signedBall L₁ D₁
  have h0Fb : (0 : G) ∈ F_ball := zero_mem_twoPoolBall st.D₀ D₁ L₀ L₁
  have hF3_diam (k : ℕ) (hk : k ≤ 2 * V_max + 2) : k • F₃ ⊆ F_ball := by
    intro x hx
    dsimp only [F₃, cleanF3] at hx
    rw [nsmul_add, ← mul_nsmul, mul_comm (r3 6), signedBall_nsmul, nsmul_twoPoolBall] at hx
    obtain ⟨e, he, p, hp, rfl⟩ := mem_add.mp hx
    obtain ⟨e₀, he₀, e₁, he₁, rfl⟩ := mem_add.mp he
    rw [show e₀ + e₁ + p = e₀ + (e₁ + p) by abel]
    have hkr : k * r3 6 ≤ (2 * V_max + 2) * r3 6 := Nat.mul_le_mul_right _ hk
    refine add_mem_add (signedBall_mono_radius (Nat.mul_le_mul_right st.R₀ hkr) st.D₀ he₀) ?_
    have he₁' : e₁ ∈ signedBall (k * r3 6 * st.R₁) D₁ :=
      signedBall_subset_signedBall subset_union_left he₁
    have hp' : p ∈ signedBall (k * r3 6) D₁ :=
      signedBall_subset_signedBall subset_union_right hp
    have hsum := signedBall_add_mem he₁' hp'
    rw [show k * r3 6 * st.R₁ + k * r3 6 = k * r3 6 * (st.R₁ + 1) by ring] at hsum
    exact signedBall_mono_radius (Nat.mul_le_mul_right (st.R₁ + 1) hkr) D₁ hsum
  have hE_sub_F3 : errors ⊆ F₃ := by
    intro e he
    have hr1 : 1 ≤ r3 6 := by have := (r_chain_mono 6).2.2.2.2.2.2; omega
    have hr3_mem : e ∈ (r3 6) • errors := nsmul_subset_nsmul_of_zero h0E hr1 (by simpa using he)
    have hadd := add_mem_add hr3_mem (zero_mem_signedBall (r3 6) st.suite.P₃)
    simpa only [add_zero] using hadd
  -- build unified index type `Idx = IdxCl ⊕ IdxPr` and apply `simultaneous_exits_of_score`.
  let Utilde (y b : G) : Finset G := (Cl b).biUnion fun v => pairFibre st y v
  let IdxCl := {p : G × G // p.1 ∈ st.Y' ∧ p.2 ∈ st.partners p.1}
  let IdxPr := {s : Finset G // ∃ u ∈ st.Y', ∃ v ∈ st.Y', s = {u,
    v} ∧ (pairFibre st u v).Nonempty}
  -- Extract canonical pair `(u, v)` from `s : IdxPr` (`pairFibre st u v` is independent of the
  -- choice!).
  have hpair_well : ∀ {u₁ v₁ u₂ v₂ : G}, ({u₁, v₁} : Finset G) = {u₂,
    v₂} → u₁ + v₁ = u₂ + v₂ := by
    intro u₁ v₁ u₂ v₂ heq
    have hu₂_mem : u₁ ∈ ({u₂, v₂} : Finset G) := by rw [← heq]; simp
    have hu₂_mem' : v₁ ∈ ({u₂, v₂} : Finset G) := by rw [← heq]; simp
    have hu₁_mem' : u₂ ∈ ({u₁, v₁} : Finset G) := by rw [heq]; simp
    have hu₁_mem : v₂ ∈ ({u₁, v₁} : Finset G) := by rw [heq]; simp
    simp only [mem_insert, mem_singleton] at hu₂_mem hu₂_mem' hu₁_mem' hu₁_mem
    rcases hu₂_mem with rfl | rfl <;> rcases hu₂_mem' with rfl | rfl
    · rcases hu₁_mem with rfl | rfl <;> abel
    · abel
    · abel
    · rcases hu₁_mem' with rfl | rfl <;> abel
  let fibPr (s : IdxPr) : Finset G :=
    let u := Classical.choose s.2
    let v := Classical.choose (Classical.choose_spec s.2).2
    pairFibre st u v
  have hfibPr_eq (s : IdxPr) {u v : G} (hs : s.1 = {u, v}) : fibPr s = pairFibre st u v := by
    have hr3_mem := (Classical.choose_spec (Classical.choose_spec s.2).2).2.1
    have hsum := hpair_well (hr3_mem.symm.trans hs)
    have heq_fn : ∀ u₁ v₁ u₂ v₂ : G, u₁ + v₁ = u₂ + v₂ →
      pairFibre st u₁ v₁ = pairFibre st u₂ v₂ :=
      fun _ _ _ _ h => by simp only [pairFibre, h]
    exact heq_fn _ _ _ _ hsum
  let Fib : IdxCl ⊕ IdxPr → Finset G
    | .inl p => Utilde p.1.1 p.1.2
    | .inr s => fibPr s
  have hFib_sub (i : IdxCl ⊕ IdxPr) : Fib i ⊆ A := by
    cases i with
    | inl p =>
      intro x hx
      obtain ⟨v, _, hxv⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxv).1
    | inr s => exact inter_subset_left
  have hFib_ne (i : IdxCl ⊕ IdxPr) : (Fib i).Nonempty := by
    cases i with
    | inl p =>
      obtain ⟨a, ha⟩ := st.hZy_occ p.1.1 p.2.1 p.1.2 p.2.2
      exact ⟨a, mem_biUnion.mpr ⟨p.1.2, hCl_self p.1.2 (st.hZy_sub p.1.1 p.2.1 p.2.2), ha⟩⟩
    | inr s =>
      exact (Classical.choose_spec (Classical.choose_spec s.2).2).2.2
  have hFib_diam (i : IdxCl ⊕ IdxPr) : Fib i - Fib i ⊆ F_ball := by
    cases i with
    | inl p =>
      intro d hd
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := mem_sub.mp hd
      obtain ⟨v₁, hv₁, hxv₁⟩ := mem_biUnion.mp hx₁
      obtain ⟨v₂, hv₂, hxv₂⟩ := mem_biUnion.mp hx₂
      obtain ⟨e₁, he₁, rfl⟩ := mem_image.mp (mem_inter.mp hxv₁).2
      obtain ⟨e₂, he₂, rfl⟩ := mem_image.mp (mem_inter.mp hxv₂).2
      have hbV : p.1.2 ∈ st.V := st.hZy_sub p.1.1 p.2.1 p.2.2
      have hV_mem : v₁ - p.1.2 ∈ V_max • F₃ := hCl_diam p.1.2 hbV v₁ hv₁
      have hV_mem' : -(v₂ - p.1.2) ∈ V_max • F₃ :=
        neg_mem_nsmul_of_symm hsymF3 (hCl_diam p.1.2 hbV v₂ hv₂)
      have hF₃_mem : e₁ + -e₂ ∈ (2 : ℕ) • F₃ := by
        rw [two_nsmul]; exact add_mem_add (hE_sub_F3 he₁) (hsymF3 _ (hE_sub_F3 he₂))
      have hmem : (p.1.1 + v₁ + e₁) - (p.1.1 + v₂ + e₂) ∈ (2 * V_max + 2) • F₃ := by
        rw [show (p.1.1 + v₁ + e₁) - (p.1.1 + v₂ + e₂) =
            ((v₁ - p.1.2) + -(v₂ - p.1.2)) + (e₁ + -e₂) by abel,
          add_nsmul, two_mul, add_nsmul]
        exact add_mem_add (add_mem_add hV_mem hV_mem') hF₃_mem
      exact hF3_diam _ le_rfl hmem
    | inr s =>
      intro d hd
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := mem_sub.mp hd
      obtain ⟨e₁, he₁, rfl⟩ := mem_image.mp (mem_inter.mp hx₁).2
      obtain ⟨e₂, he₂, rfl⟩ := mem_image.mp (mem_inter.mp hx₂).2
      have hmem : (e₁ + -e₂) ∈ (2 : ℕ) • F₃ := by
        rw [two_nsmul]; exact add_mem_add (hE_sub_F3 he₁) (hsymF3 _ (hE_sub_F3 he₂))
      rw [show _ + e₁ - (_ + e₂) = e₁ + -e₂ by abel]
      exact hF3_diam 2 (by omega) hmem
  obtain ⟨a_ex, ha_ex_mem, hex_score⟩ :=
    simultaneous_exits_of_score h0Fb hU32 hsep htri Fib hFib_sub hFib_ne hFib_diam
  -- Define `atilde`, `vtilde`, `apair`.
  let atilde (y b : G) : G :=
    if h : y ∈ st.Y' ∧ b ∈ st.partners y then a_ex (.inl ⟨(y, b), h⟩) else 0
  have hv_ex (y b : G) : ∃ v : G, y ∈ st.Y' → b ∈ st.partners y →
      v ∈ Cl b ∧ atilde y b ∈ pairFibre st y v := by
    by_cases h : y ∈ st.Y' ∧ b ∈ st.partners y
    · have hmem : atilde y b ∈ Utilde y b := by
        simpa [atilde, h, Fib] using ha_ex_mem (.inl ⟨(y, b), h⟩)
      obtain ⟨v, hv, hxv⟩ := mem_biUnion.mp hmem
      exact ⟨v, fun _ _ => ⟨hv, hxv⟩⟩
    · exact ⟨0, fun hr3_mem hadd => (h ⟨hr3_mem, hadd⟩).elim⟩
  choose vtilde hvtilde using hv_ex
  let apair (u v : G) : G :=
    if h : ∃ u' ∈ st.Y', ∃ v' ∈ st.Y', ({u, v} : Finset G) = {u',
      v'} ∧ (pairFibre st u' v').Nonempty
    then a_ex (.inr ⟨{u, v}, h⟩) else 0
  have hapair_comm (u v : G) : apair u v = apair v u := by
    have hcomm : ({u, v} : Finset G) = {v, u} := pair_comm u v
    simp only [apair, hcomm]
  have hapair_mem (u : G) (hu : u ∈ st.Y') (v : G) (hv : v ∈ st.Y') (hne :
    (pairFibre st u v).Nonempty) :
      apair u v ∈ pairFibre st u v := by
    have hcond : ∃ u' ∈ st.Y', ∃ v' ∈ st.Y', ({u, v} : Finset G) = {u',
      v'} ∧ (pairFibre st u' v').Nonempty :=
      ⟨u, hu, v, hv, rfl, hne⟩
    have hm := ha_ex_mem (.inr ⟨{u, v}, hcond⟩)
    rw [show apair u v = a_ex (.inr ⟨{u, v}, hcond⟩) by simp [apair, hcond]]
    simpa [Fib, hfibPr_eq ⟨{u, v}, hcond⟩ rfl] using hm
  have hvtilde_sep (y : G) (hy : y ∈ st.Y') (b₁ : G) (hb₁ : b₁ ∈ st.partners y) (b₂ : G)
      (hb₂ : b₂ ∈ st.partners y) (hne : b₁ ≠ b₂) :
      ¬ Cost2 errors st.suite.P₃ (2 * r3 6) (vtilde y b₁ - vtilde y b₂) := by
    intro hc
    have hV_mem : vtilde y b₁ - b₁ ∈ V_max • F₃ :=
      hCl_diam b₁ (st.hZy_sub y hy hb₁) _ (hvtilde y b₁ hy hb₁).1
    have hV_mem' : vtilde y b₂ - b₂ ∈ V_max • F₃ :=
      hCl_diam b₂ (st.hZy_sub y hy hb₂) _ (hvtilde y b₂ hy hb₂).1
    have hc2 : vtilde y b₁ - vtilde y b₂ ∈ (2 : ℕ) • F₃ := by
      dsimp only [F₃, cleanF3]
      rw [nsmul_add, ← mul_nsmul, mul_comm (r3 6), signedBall_nsmul]
      exact hc
    have hdiff : b₁ - b₂ ∈ (2 * V_max + 2) • F₃ := by
      rw [show b₁ - b₂ = (-(vtilde y b₁ - b₁) + (vtilde y b₂ -
        b₂)) + (vtilde y b₁ - vtilde y b₂) by abel,
        add_nsmul, two_mul, add_nsmul]
      exact add_mem_add (add_mem_add (neg_mem_nsmul_of_symm hsymF3 hV_mem) hV_mem') hc2
    exact st.hZy_sep y hy b₁ hb₁ b₂ hb₂ hne
      (nsmul_subset_nsmul_of_zero h0F3 (by omega : 2 * V_max + 2 ≤ 3 * V_max) hdiff)
  have hexit_gen : ∀ (a₁ a₂ a₃ : G) (F₁ F₂ finalMarks : Finset G),
      ((∃ y ∈ st.Y', ∃ b ∈ st.partners y, a₁ = atilde y b ∧ F₁ = Utilde y b) ∨
        (∃ u ∈ st.Y', ∃ v ∈ st.Y', (pairFibre st u v).Nonempty ∧
          a₁ = apair u v ∧ F₁ = pairFibre st u v)) →
      ((∃ y ∈ st.Y', ∃ b ∈ st.partners y, a₂ = atilde y b ∧ F₂ = Utilde y b) ∨
        (∃ u ∈ st.Y', ∃ v ∈ st.Y', (pairFibre st u v).Nonempty ∧
          a₂ = apair u v ∧ F₂ = pairFibre st u v)) →
      ((∃ y ∈ st.Y', ∃ b ∈ st.partners y, a₃ = atilde y b ∧ finalMarks = Utilde y b) ∨
        (∃ u ∈ st.Y', ∃ v ∈ st.Y', (pairFibre st u v).Nonempty ∧
          a₃ = apair u v ∧ finalMarks = pairFibre st u v)) →
      ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A,
        x₁ + x₂ + x₃ = a₁ + a₂ + a₃ ∧
        ∀ u₁ ∈ F₁, ∀ u₂ ∈ F₂, ∀ u₃ ∈ finalMarks, ({x₁,
          x₂, x₃} : Multiset G) ≠ {u₁, u₂, u₃} := by
    have hidx (a : G) (F : Finset G)
        (h : (∃ y ∈ st.Y', ∃ b ∈ st.partners y, a = atilde y b ∧ F = Utilde y b) ∨
          (∃ u ∈ st.Y', ∃ v ∈ st.Y', (pairFibre st u v).Nonempty ∧
            a = apair u v ∧ F = pairFibre st u v)) :
        ∃ i : IdxCl ⊕ IdxPr, a_ex i = a ∧ Fib i = F := by
      rcases h with ⟨y, hy, b, hb, rfl, rfl⟩ | ⟨u, hu, v, hv, hne, rfl, rfl⟩
      · exact ⟨.inl ⟨(y, b), ⟨hy, hb⟩⟩, by simp [atilde, hy, hb], rfl⟩
      · have hcond : ∃ u' ∈ st.Y', ∃ v' ∈ st.Y', ({u, v} : Finset G) = {u', v'} ∧
            (pairFibre st u' v').Nonempty := ⟨u, hu, v, hv, rfl, hne⟩
        exact ⟨.inr ⟨{u, v}, hcond⟩, by simp [apair, hcond],
          hfibPr_eq ⟨{u, v}, hcond⟩ rfl⟩
    intro a₁ a₂ a₃ F₁ F₂ finalMarks hr3_mem hadd hu₁_mem'
    obtain ⟨i₁, rfl, rfl⟩ := hidx a₁ F₁ hr3_mem
    obtain ⟨i₂, rfl, rfl⟩ := hidx a₂ F₂ hadd
    obtain ⟨i₃, rfl, rfl⟩ := hidx a₃ finalMarks hu₁_mem'
    exact hex_score i₁ i₂ i₃
  -- apply `local_radix_dichotomy` to every `y ∈ B₄`.
  let B₄ := st.Y'.filter fun y => HasNo3Tuple st.V errors st.suite.P₃ (2 * r3 6) y
  have hB4_props (y : G) (hyB4 : y ∈ B₄) :
      (pairFibre st y y).Nonempty ∧
      ∃ u₁ ∈ st.V, ∃ u₂ ∈ st.V, ∃ u₃ ∈ st.V, ∃ u₄ ∈ st.V, ∃ u₅ ∈ st.V,
        ¬ (u₁ = y ∧ u₂ = y ∧ u₃ = y ∧ u₄ = y ∧ u₅ = y) ∧
        Cost2 errors st.suite.P₃ (2 * r3 6) ((5 : ℕ) • y - (u₁ +
          u₂ + u₃ + u₄ + u₅)) := by
    obtain ⟨hyY', hno3⟩ := mem_filter.mp hyB4
    have hyY : y ∈ st.Y := by rw [st.hY'_eq] at hyY'; exact (mem_sdiff.mp hyY').1
    have hyV : y ∈ st.V := by rw [st.hY_eq] at hyY; exact (mem_sdiff.mp hyY).1
    have hy0 : y ≠ 0 := (not_cost2_zero_Y' st hd hP_den hyY').1
    have hE1 : (1 : ℕ) • errors + signedBall 1 (∅ : Finset G) = errors := by
      ext x; simp [mem_add, signedBall]
    have hcov1 : A ⊆ (st.V + st.V) + ((1 : ℕ) • errors + signedBall 1 (∅ : Finset G)) := by
      rw [hE1]; exact st.hcov
    have hres := local_radix_dichotomy (r_E := 1) (r₀ := 6) st.suite h0E hsymE st.h0V (by decide)
      hcov1 hyV hy0 (st.partners y) (lt_of_lt_of_le htau_big (st.hZy_card y hyY'))
      (vtilde y) (fun b hb => hCl_sub b (st.hZy_sub y hyY' hb) (hvtilde y b hyY' hb).1)
      (hvtilde_sep y hyY') (atilde y)
      (fun b hb => by
        have hm := (hvtilde y b hyY' hb).2
        obtain ⟨haA, he⟩ := mem_inter.mp hm
        obtain ⟨e, heE, heq⟩ := mem_image.mp he
        refine ⟨haA, ?_⟩
        rw [← heq, add_sub_cancel_left, hE1]
        exact heE)
      (fun b => Utilde y b)
      (fun b hb a haV hcost x hxA hxe => by
        have haCl : a ∈ Cl b :=
          hCl_stab b (st.hZy_sub y hyY' hb) (vtilde y b) (hvtilde y b hyY' hb).1 a haV hcost
        rw [hE1] at hxe
        exact mem_biUnion.mpr ⟨a, haCl, mem_inter.mpr ⟨hxA,
          mem_image.mpr ⟨_, hxe, by abel⟩⟩⟩)
      (fun b₁ hb₁ b₂ hb₂ b₃ hb₃ => by
        obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hsum, hex⟩ := hexit_gen
          (atilde y b₁) (atilde y b₂) (atilde y b₃) (Utilde y b₁)
            (Utilde y b₂) (Utilde y b₃)
          (.inl ⟨y, hyY', b₁, hb₁, rfl, rfl⟩)
          (.inl ⟨y, hyY', b₂, hb₂, rfl, rfl⟩)
          (.inl ⟨y, hyY', b₃, hb₃, rfl, rfl⟩)
        refine ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hsum, ?_⟩
        have hnot := not_perm_match_of_exit (x := ![x₁, x₂, x₃])
          (F := ![Utilde y b₁, Utilde y b₂, Utilde y b₃]) hex
        rintro ⟨σ, hσ⟩
        apply hnot
        refine ⟨σ, fun i => ?_⟩
        have hi := hσ i
        generalize hsi : σ i = j at hi ⊢
        fin_cases j <;> simpa using hi)
      (fun a2y ha2yA ha2yE => by
        have hne_yy : (pairFibre st y y).Nonempty := by
          rw [hE1] at ha2yE
          exact ⟨a2y, mem_inter.mpr ⟨ha2yA, mem_image.mpr ⟨_, ha2yE, by abel⟩⟩⟩
        have hloop := hapair_mem y hyY' y hyY' hne_yy
        obtain ⟨hlA, hlE⟩ := mem_inter.mp hloop
        obtain ⟨e, heE, heq⟩ := mem_image.mp hlE
        refine ⟨apair y y, hlA, by rw [← heq, add_sub_cancel_left, hE1]; exact heE,
          fun b hb => ?_⟩
        obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hsum, hex⟩ := hexit_gen
          (apair y y) (apair y y) (atilde y b) (pairFibre st y y) (pairFibre st y y) (Utilde y b)
          (.inr ⟨y, hyY', y, hyY', hne_yy, rfl, rfl⟩)
          (.inr ⟨y, hyY', y, hyY', hne_yy, rfl, rfl⟩)
          (.inl ⟨y, hyY', b, hb, rfl, rfl⟩)
        refine ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hsum, ?_⟩
        rintro ⟨i, hiCl, hrest⟩
        have hxU (j : Fin 3) (hj : j ≠ i) : (![x₁, x₂, x₃] : Fin 3 →
          G) j ∈ pairFibre st y y := by
          have hjA : (![x₁, x₂, x₃] : Fin 3 → G) j ∈ A := by fin_cases j <;> assumption
          have hje := hrest j hj
          rw [hE1] at hje
          exact mem_inter.mpr ⟨hjA, mem_image.mpr ⟨_, hje, by abel⟩⟩
        fin_cases i
        · exact hex x₂ (hxU 1 (by decide)) x₃ (hxU 2 (by decide)) x₁ hiCl
            (by change x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ 0 = x₂ ::ₘ x₃ ::ₘ x₁ ::ₘ 0
                rw [Multiset.cons_swap x₁ x₂, Multiset.cons_swap x₁ x₃])
        · exact hex x₁ (hxU 0 (by decide)) x₃ (hxU 2 (by decide)) x₂ hiCl
            (by change x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ 0 = x₁ ::ₘ x₃ ::ₘ x₂ ::ₘ 0
                rw [Multiset.cons_swap x₂ x₃])
        · exact hex x₁ (hxU 0 (by decide)) x₂ (hxU 1 (by decide)) x₃ hiCl rfl)
    rcases hres with hnot | ⟨hloop, hfifth⟩
    · exact (hnot hno3).elim
    · refine ⟨?_, hfifth⟩
      rw [hE1] at hloop
      exact hloop
  exact ⟨{
    Cl := Cl, hCl_sub := hCl_sub, hCl_self := hCl_self, hCl_diam := hCl_diam, hCl_stab := hCl_stab,
    vtilde := vtilde, atilde := atilde,
    hvtilde_mem := fun y hy b hb => (hvtilde y b hy hb).1,
    hatilde_mem := fun y hy b hb => by
      obtain ⟨haA, he⟩ := mem_inter.mp (hvtilde y b hy hb).2
      obtain ⟨e, heE, heq⟩ := mem_image.mp he
      exact ⟨haA, by rw [← heq, add_sub_cancel_left]; exact heE⟩,
    hvtilde_sep := hvtilde_sep,
    apair := apair, hapair_comm := hapair_comm, hapair_mem := hapair_mem,
    hexit_gen := hexit_gen,
    B₄ := B₄, hB4_def := rfl,
    hB4_loop := fun y hy => (hB4_props y hy).1,
    hB4_5tuple := fun y hy => (hB4_props y hy).2
  }⟩

end StabilizedExits

end

end TripleSums
