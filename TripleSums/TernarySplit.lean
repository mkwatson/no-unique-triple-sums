/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Cancellation

/-!
We fix a child and a split event on a window of three consecutive levels of a ternary tree.
(Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section SplitEventExtraction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Probability `q_k(m) = Pr(|chosenMax m ω| = k)` under `unif3 α m`. -/
noncomputable def qProb (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (m k : ℕ) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω : Tree3 α m => (chosenMax T E_3 s lam δ m ω).card = k),
    unif3 α m ω

lemma qProb_sum_three (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (E_3 : Finset (Fin 3 → α)) {s lam δ : ℝ} (hs : 1 < s) (hlam : 2 < 3 * lam) (hδ : 0 ≤
      δ)
    (hcard : (Fintype.card α : ℝ) ≤ s ^ 2) (m : ℕ) :
    qProb T E_3 s lam δ m 0 + qProb T E_3 s lam δ m 1 + qProb T E_3 s lam δ m 2 = 1 := by
  let S (k : ℕ) := Finset.univ.filter fun ω : Tree3 α m =>
    (chosenMax T E_3 s lam δ m ω).card = k
  have hd01 : Disjoint (S 0) (S 1) := disjoint_left.mpr fun ω hzero hleft => by
    have := (Finset.mem_filter.mp hzero).2; have := (Finset.mem_filter.mp hleft).2; omega
  have hd012 : Disjoint (S 0 ∪ S 1) (S 2) := disjoint_left.mpr fun ω hzeroOne hright => by
    have hright' := (Finset.mem_filter.mp hright).2
    rcases Finset.mem_union.mp hzeroOne with hzero | hleft
    · have := (Finset.mem_filter.mp hzero).2; omega
    · have := (Finset.mem_filter.mp hleft).2; omega
  have hunion : S 0 ∪ S 1 ∪ S 2 = Finset.univ := by
    ext ω; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hle := (chosenMax_spec hne T E_3 hs hlam hδ hcard m ω).1
    omega
  unfold qProb
  change (∑ ω ∈ S 0, unif3 α m ω) + (∑ ω ∈ S 1, unif3 α m ω) +
    (∑ ω ∈ S 2, unif3 α m ω) = 1
  rw [← Finset.sum_union hd01, ← Finset.sum_union hd012, hunion, unif3_sum hne m]

/-- Probability that all three children at level `m + 1` have `|chosenMax| = k` equals
`q_k(m)^3`. -/
lemma prob_all_children_card_eq (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (m k : ℕ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Tree3 α (m + 1) =>
        ∀ b : Fin 3, (chosenMax T E_3 s lam δ m (child3 ω b)).card = k),
      unif3 α (m + 1) ω = (qProb T E_3 s lam δ m k) ^ 3 := by
  let e : Tree3 α m × (Tree3 α m × Tree3 α m) ≃ Tree3 α (m + 1) :=
    { toFun := fun p => .node p.1 p.2.1 p.2.2
      invFun := fun t => (child3 t 0, (child3 t 1, child3 t 2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun t => by cases t; rfl }
  have hν : ∀ p, unif3 α (m + 1) (e p) =
      unif3 α m p.1 * (unif3 α m p.2.1 * unif3 α m p.2.2) := by
    intro p; unfold unif3
    rw [card_tree3, card_tree3, pow_succ', ← mul_inv, ← mul_inv, ← Nat.cast_mul,
      ← Nat.cast_mul, ← pow_add, ← pow_add]; ring_nf
  let Sk := Finset.univ.filter fun ω : Tree3 α m => (chosenMax T E_3 s lam δ m ω).card = k
  rw [Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsplit : ∀ x y z : Tree3 α m,
      (if ∀ b : Fin 3, (chosenMax T E_3 s lam δ m (child3 (e (x, y, z)) b)).card = k
        then unif3 α (m + 1) (e (x, y, z)) else 0) =
      (if (chosenMax T E_3 s lam δ m x).card = k then unif3 α m x else 0) *
        ((if (chosenMax T E_3 s lam δ m y).card = k then unif3 α m y else 0) *
         (if (chosenMax T E_3 s lam δ m z).card = k then unif3 α m z else 0)) := by
    intro x y z
    have hiff : (∀ b : Fin 3, (chosenMax T E_3 s lam δ m (child3 (e (x, y, z)) b)).card = k) ↔
        ((chosenMax T E_3 s lam δ m x).card = k ∧ (chosenMax T E_3 s lam δ m y).card = k ∧
         (chosenMax T E_3 s lam δ m z).card = k) := by
      constructor
      · intro h; exact ⟨h 0, h 1, h 2⟩
      · rintro ⟨hzero, hleft, hright⟩ b; fin_cases b
        · exact hzero
        · exact hleft
        · exact hright
    rw [hν]
    by_cases hx : (chosenMax T E_3 s lam δ m x).card = k <;>
      by_cases hy : (chosenMax T E_3 s lam δ m y).card = k <;>
      by_cases hz : (chosenMax T E_3 s lam δ m z).card = k <;>
      simp [hiff, hx, hy, hz]
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.sum_filter]
  unfold qProb; ring

/-- Probability that `|clippedMax m a ω| = k` equals `q_k(m + 1)` identically. -/
lemma prob_clippedMax_card_eq (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (m k : ℕ) (a : Fin 3) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Tree3 α (m + 1) =>
        (clippedMax T E_3 s lam δ m a ω).card = k),
      unif3 α (m + 1) ω = qProb T E_3 s lam δ (m + 1) k := by
  let e := permNode3 (α := α) (l := m) (shiftFin3 a)
  unfold qProb
  rw [Finset.sum_filter, Finset.sum_filter]
  have hrew : ∑ ω : Tree3 α (m + 1),
      (if (clippedMax T E_3 s lam δ m a ω).card = k then unif3 α (m + 1) ω else 0) =
      ∑ ω : Tree3 α (m + 1),
      (if (chosenMax T E_3 s lam δ (m + 1) (e ω)).card = k then unif3 α (m + 1) (e ω) else 0) :=
    Finset.sum_congr rfl fun ω _ => by simp [clippedMax, e, unif3]
  exact hrew.trans (Equiv.sum_comp e
    (fun ω => if (chosenMax T E_3 s lam δ (m + 1) ω).card = k then unif3 α (m + 1) ω else 0))

private lemma mem_cancelEvent_iff (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (m : ℕ) (a b : Fin 3) (S_b : Finset (Leaf3 m)) (ω : Tree3 α (m + 1)) :
    ω ∈ cancelEvent T E_3 s lam δ m a b S_b ↔
      ω ∈ goodEvent3Sym T E_3 m s δ ∧ loss3 T s lam ω < 1 / 10 ∧
      clippedMax T E_3 s lam δ m a ω = embedChildLeaves b S_b ∧
      chosenMax T E_3 s lam δ m (child3 ω b) = S_b ∧
      outTriple T ω a ≠ inTriple T ω b := by
  classical
  unfold cancelEvent; simp [Finset.mem_filter]

private lemma mem_exactPartEvent3_iff (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (m : ℕ) (ω : Tree3 α (m + 1)) :
    ω ∈ exactPartEvent3 T E_3 s lam δ m ↔
      ω ∈ goodEvent3Sym T E_3 m s δ ∧ loss3 T s lam ω < 1 / 10 ∧
      ∑ a : Fin 3, (clippedMax T E_3 s lam δ m a ω).card =
        ∑ b : Fin 3, (chosenMax T E_3 s lam δ m (child3 ω b)).card := by
  classical
  unfold exactPartEvent3; simp [Finset.mem_filter]

private lemma goodEvent3Sym_inE3 (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (m : ℕ) (s δ : ℝ) {ω : Tree3 α (m + 1)} (h : ω ∈ goodEvent3Sym T E_3 m s δ) :
    inTriple T ω ∈ E_3 := by
  classical
  exact (Finset.mem_filter.mp (goodEvent3Sym_subset T E_3 m s δ h)).2.1

private lemma mem_childrenUnion_leaf3 (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (m : ℕ) (ω : Tree3 α (m + 1)) (b : Fin 3) (j : Leaf3 m)
    (h : ((b, j) : Leaf3 (m + 1)) ∈ childrenUnion T E_3 s lam δ m ω) :
    j ∈ chosenMax T E_3 s lam δ m (child3 ω b) := by
  unfold childrenUnion at h
  rcases Finset.mem_union.mp h with hzeroOne | hright
  · rcases Finset.mem_union.mp hzeroOne with hzero | hleft
    · obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hzero
      have hb : (0 : Fin 3) = b := (Prod.mk.inj heq).1
      have hj : j' = j := (Prod.mk.inj heq).2
      subst hb; subst hj; exact hj'
    · obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hleft
      have hb : (1 : Fin 3) = b := (Prod.mk.inj heq).1
      have hj : j' = j := (Prod.mk.inj heq).2
      subst hb; subst hj; exact hj'
  · obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hright
    have hb : (2 : Fin 3) = b := (Prod.mk.inj heq).1
    have hj : j' = j := (Prod.mk.inj heq).2
    subst hb; subst hj; exact hj'

lemma mem_pair_leaf3 {l : ℕ} (x y z : Leaf3 (l + 1)) :
    z ∈ ({x, y} : Finset (Leaf3 (l + 1))) ↔ z = x ∨ z = y := by
  rw [@Finset.mem_insert (Leaf3 (l + 1)) (instDecEqLeaf3 (l + 1)), Finset.mem_singleton]

lemma card_pair_leaf3 {l : ℕ} {x y : Leaf3 (l + 1)} (h : x ≠ y) :
    ({x, y} : Finset (Leaf3 (l + 1))).card = 2 :=
  Finset.card_pair (α := Leaf3 (l + 1)) h

private lemma disjoint_of_fin3_pairs {β : Type*} {S : Fin 3 → Finset β}
    (hzeroOne : Disjoint (S 0) (S 1)) (hzeroTwo : Disjoint (S 0) (S 2)) (hfirstPair :
      Disjoint (S 1) (S 2))
    {a₁ a₂ : Fin 3} (hne : a₁ ≠ a₂) : Disjoint (S a₁) (S a₂) := by
  fin_cases a₁ <;> fin_cases a₂
  · exact absurd rfl hne
  · exact hzeroOne
  · exact hzeroTwo
  · exact hzeroOne.symm
  · exact absurd rfl hne
  · exact hfirstPair
  · exact hzeroTwo.symm
  · exact hfirstPair.symm
  · exact absurd rfl hne

lemma goodEvent3Sym_leaf_loss (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (l : ℕ) (s δ : ℝ) {ω : Tree3 α (l + 1)} (h : ω ∈ goodEvent3Sym T E_3 l s δ)
    (a : Fin 3) (e f : Leaf3 (l + 1)) :
    hN s (unif3 α (l + 1)) (fun u => (inTriple T u, leafAt u e, leafAt u f)) ω +
      hN s (unif3 α (l + 1)) (fun u => (outTriple T u a, leafAt u f)) ω ≤
      hN s (unif3 α (l + 1)) (fun u => (outTriple T u a, leafAt u e, leafAt u f)) ω +
      hN s (unif3 α (l + 1)) (fun u => (inTriple T u, leafAt u f)) ω + δ := by
  classical
  exact (Finset.mem_filter.mp (goodEvent3Sym_subset T E_3 l s δ h)).2.2.2.2.2.2.2.1 a e f

lemma goodEvent3Sym_input_loss (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (l : ℕ) (s δ : ℝ) {ω : Tree3 α (l + 1)} (h : ω ∈ goodEvent3Sym T E_3 l s δ)
    (a b : Fin 3) (J : Finset (Leaf3 (l + 1))) (hJc : J.card ≤ 2) :
    let otherIn (u : Tree3 α (l + 1)) : {i : Fin 3 // i ≠ b} → α :=
        fun i => inTriple T u i.val
    hN s (unif3 α (l + 1)) (fun u => (outTriple T u a, otherIn u, leafSub J u)) ω +
      hN s (unif3 α (l + 1)) (leafSub J) ω ≤
      hN s (unif3 α (l + 1)) (fun u => (outTriple T u a, leafSub J u)) ω +
      hN s (unif3 α (l + 1)) (fun u => (otherIn u, leafSub J u)) ω + δ := by
  classical
  exact (Finset.mem_filter.mp (goodEvent3Sym_subset T E_3 l s δ h)).2.2.2.2.2.2.2.2 a b J
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJc⟩)

/-- Upper bound `q₀(m)^3 ≤ badProb3 m + 2 * ρ_min` when every cancellation event has mass `<
ρ_min`. -/
lemma q0_cube_le (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (E_3 : Finset (Fin 3 → α))
    (hE3_inj : ∀ u ∈ E_3, ∀ i j : Fin 3, i ≠ j → u i ≠ u j)
    {s lam δ ρ_min : ℝ} (m : ℕ)
    (hcancel : ∀ a b : Fin 3, ∀ S_b : Finset (Leaf3 m), S_b.card ≤ 2 →
      ∑ ω ∈ cancelEvent T E_3 s lam δ m a b S_b, unif3 α (m + 1) ω ≤ ρ_min) :
    (qProb T E_3 s lam δ m 0) ^ 3 ≤ badProb3 T E_3 s lam δ m + 2 * ρ_min := by
  have hν_nn : ∀ ω : Tree3 α (m + 1), 0 ≤ unif3 α (m + 1) ω :=
      fun ω => (unif3_pos hne _ ω).le
  rw [← prob_all_children_card_eq T E_3 s lam δ m 0]
  let A0 := Finset.univ.filter fun ω : Tree3 α (m + 1) =>
    ∀ b : Fin 3, (chosenMax T E_3 s lam δ m (child3 ω b)).card = 0
  let Bbad := Finset.univ \ exactPartEvent3 T E_3 s lam δ m
  let C0 := cancelEvent T E_3 s lam δ m 0 0 ∅
  let C1 := cancelEvent T E_3 s lam δ m 0 1 ∅
  have hcov : A0 ⊆ Bbad ∪ (C0 ∪ C1) := by
    intro ω hω
    by_cases hex : ω ∈ exactPartEvent3 T E_3 s lam δ m
    · refine Finset.mem_union_right _ ?_
      obtain ⟨hgood, hloss, hsum_eq⟩ := (mem_exactPartEvent3_iff T E_3 s lam δ m ω).mp hex
      have hch0 : ∀ b : Fin 3, chosenMax T E_3 s lam δ m (child3 ω b) = ∅ := fun b =>
        Finset.card_eq_zero.mp ((Finset.mem_filter.mp hω).2 b)
      have hcl0 : clippedMax T E_3 s lam δ m 0 ω = ∅ := by
        have hcardb_eq : ∑ b : Fin 3, (chosenMax T E_3 s lam δ m (child3 ω b)).card = 0 := by
          simp [hch0]
        rw [hcardb_eq, Fin.sum_univ_three] at hsum_eq
        exact Finset.card_eq_zero.mp (by omega)
      have hinE3 : inTriple T ω ∈ E_3 := goodEvent3Sym_inE3 T E_3 m s δ hgood
      have hne01 : inTriple T ω 0 ≠ inTriple T ω 1 := hE3_inj _ hinE3 0 1 (by decide)
      have hem : embedChildLeaves (l := m) 0 ∅ = ∅ := Finset.image_empty _
      have hem1 : embedChildLeaves (l := m) 1 ∅ = ∅ := Finset.image_empty _
      by_cases hcardb_eq : outTriple T ω 0 ≠ inTriple T ω 0
      · exact Finset.mem_union_left _ ((mem_cancelEvent_iff ..).mpr
          ⟨hgood, hloss, by rw [hcl0, hem], hch0 0, hcardb_eq⟩)
      · push Not at hcardb_eq
        have houtTriple_ne : outTriple T ω 0 ≠ inTriple T ω 1 := by rw [hcardb_eq]; exact hne01
        exact Finset.mem_union_right _ ((mem_cancelEvent_iff ..).mpr
          ⟨hgood, hloss, by rw [hcl0, hem1], hch0 1, houtTriple_ne⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hex⟩)
  have hBbad_eq : ∑ ω ∈ Bbad, unif3 α (m + 1) ω = badProb3 T E_3 s lam δ m := rfl
  have hc0 := hcancel 0 0 ∅ (by simp)
  have hc1 := hcancel 0 1 ∅ (by simp)
  calc ∑ ω ∈ A0, unif3 α (m + 1) ω
      ≤ ∑ ω ∈ Bbad ∪ (C0 ∪ C1), unif3 α (m + 1) ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => hν_nn _
    _ ≤ (∑ ω ∈ Bbad, unif3 α (m + 1) ω) + ∑ ω ∈ C0 ∪ C1, unif3 α (m + 1) ω :=
        sum_union_le_of_nonneg hν_nn
    _ ≤ badProb3 T E_3 s lam δ m + ((∑ ω ∈ C0, unif3 α (m + 1) ω) +
          ∑ ω ∈ C1, unif3 α (m + 1) ω) := by
        rw [hBbad_eq]; exact add_le_add le_rfl (sum_union_le_of_nonneg hν_nn)
    _ ≤ badProb3 T E_3 s lam δ m + 2 * ρ_min := by linarith only [hc0, hc1]

/-- Upper bound `q₁(m)^3 ≤ badProb3 m + 3 * q₀(m + 1) + 9 * 3^m * ρ_min`. -/
lemma q1_cube_le (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → α))
    (hE3_ne : ∀ u ∈ E_3, Finset.univ.image u ≠ Finset.univ.image (T u))
    {s lam δ ρ_min : ℝ} (hs : 1 < s) (hlam9 : 9 / 10 < lam) (hδ : 0 ≤ δ)
    (hcard : (Fintype.card α : ℝ) ≤ s ^ 2)
    (m : ℕ) (hδ_small : 15 * (4 : ℝ) ^ m * δ < 1 / 10)
    (hcancel : ∀ a b : Fin 3, ∀ S_b : Finset (Leaf3 m), S_b.card ≤ 2 →
      ∑ ω ∈ cancelEvent T E_3 s lam δ m a b S_b, unif3 α (m + 1) ω ≤ ρ_min) :
    (qProb T E_3 s lam δ m 1) ^ 3 ≤
      badProb3 T E_3 s lam δ m + 3 * qProb T E_3 s lam δ (m + 1) 0 +
        9 * (3 : ℝ) ^ m * ρ_min := by
  have hν_nn : ∀ ω : Tree3 α (m + 1), 0 ≤ unif3 α (m + 1) ω :=
      fun ω => (unif3_pos hne _ ω).le
  rw [← prob_all_children_card_eq T E_3 s lam δ m 1]
  let A1 := Finset.univ.filter fun ω : Tree3 α (m + 1) =>
    ∀ b : Fin 3, (chosenMax T E_3 s lam δ m (child3 ω b)).card = 1
  let Bbad := Finset.univ \ exactPartEvent3 T E_3 s lam δ m
  let Bz : Finset (Tree3 α (m + 1)) :=
    (Finset.univ : Finset (Fin 3)).biUnion fun a =>
      Finset.univ.filter fun ω => (clippedMax T E_3 s lam δ m a ω).card = 0
  let Idx := (Finset.univ : Finset (Fin 3 × Fin 3)) ×ˢ (Finset.univ : Finset (Leaf3 m))
  let Bc : Finset (Tree3 α (m + 1)) :=
    Idx.biUnion fun t => cancelEvent T E_3 s lam δ m t.1.1 t.1.2 {t.2}
  have hcov : A1 ⊆ Bbad ∪ (Bz ∪ Bc) := by
    intro ω hω
    by_cases hex : ω ∈ exactPartEvent3 T E_3 s lam δ m
    · refine Finset.mem_union_right _ ?_
      by_cases hzero : ∃ a : Fin 3, (clippedMax T E_3 s lam δ m a ω).card = 0
      · obtain ⟨a, ha⟩ := hzero
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)
      push Not at hzero
      refine Finset.mem_union_right _ ?_
      obtain ⟨hgood, hloss, hsum_eq⟩ := (mem_exactPartEvent3_iff T E_3 s lam δ m ω).mp hex
      have hch1 := (Finset.mem_filter.mp hω).2
      have hsum3 : ∑ a : Fin 3, (clippedMax T E_3 s lam δ m a ω).card = 3 := by
        rw [hsum_eq]; simp [hch1]
      have hcl1 : ∀ a : Fin 3, (clippedMax T E_3 s lam δ m a ω).card = 1 := by
        rw [Fin.sum_univ_three] at hsum3
        have hcard_pos'' : 0 < (clippedMax T E_3 s lam δ m 0 ω).card :=
          Nat.pos_of_ne_zero (hzero 0)
        have hcard_pos : 0 < (clippedMax T E_3 s lam δ m 1 ω).card := Nat.pos_of_ne_zero (hzero 1)
        have hcard_pos' : 0 < (clippedMax T E_3 s lam δ m 2 ω).card :=
          Nat.pos_of_ne_zero (hzero 2)
        intro a; fin_cases a
        · change (clippedMax T E_3 s lam δ m 0 ω).card = 1; omega
        · change (clippedMax T E_3 s lam δ m 1 ω).card = 1; omega
        · change (clippedMax T E_3 s lam δ m 2 ω).card = 1; omega
      have hlam3 : 2 < 3 * lam := by linarith only [hlam9]
      have hsp (a : Fin 3) := clippedMax_spec hne T hTeq E_3 hs hlam3 hδ hcard m a ω
      -- Every `clippedMax a` is a singleton `{x_a} ⊆ childrenUnion`, so `x_a = (π a, j_{π a})`.
      have hmatch : ∀ a : Fin 3, ∃ b : Fin 3, ∃ j : Leaf3 m,
          chosenMax T E_3 s lam δ m (child3 ω b) = {j} ∧
          clippedMax T E_3 s lam δ m a ω = embedChildLeaves b {j} := by
        intro a
        obtain ⟨⟨b, j⟩, hcl_eq⟩ := Finset.card_eq_one.mp (hcl1 a)
        have hmem : ((b, j) : Leaf3 (m + 1)) ∈ childrenUnion T E_3 s lam δ m ω :=
          (hsp a).2.2 ⟨hgood, hloss⟩ (hcl_eq ▸ Finset.mem_singleton_self _)
        have hj_mem : j ∈ chosenMax T E_3 s lam δ m (child3 ω b) :=
          mem_childrenUnion_leaf3 T E_3 s lam δ m ω b j hmem
        obtain ⟨j', hj'_eq⟩ := Finset.card_eq_one.mp (hch1 b)
        rw [hj'_eq, Finset.mem_singleton] at hj_mem
        subst hj_mem
        exact ⟨b, j, hj'_eq, by rw [hcl_eq]; exact (Finset.image_singleton _ _).symm⟩
      choose π j_of hch_eq hcl_eq using hmatch
      -- `π : Fin 3 → Fin 3` is injective by pairwise disjointness of `clippedMax a`.
      have hdisj := (loss3_and_disjoint_on_good hne T hTeq E_3 hs hlam9 hδ hδ_small hcard ω
        hgood).2 hloss
      have hπ_inj : Function.Injective π := by
        intro a₁ a₂ hπeq
        by_contra hne'
        have hdis : Disjoint (clippedMax T E_3 s lam δ m a₁ ω)
            (clippedMax T E_3 s lam δ m a₂ ω) :=
          disjoint_of_fin3_pairs (S := fun a => clippedMax T E_3 s lam δ m a ω)
            hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2 hne'
        have hj_eq : j_of a₁ = j_of a₂ := by
          have hcard_pos := hch_eq a₁; rw [hπeq, hch_eq a₂] at hcard_pos
          exact Finset.singleton_injective hcard_pos.symm
        have hmem1 : (π a₁, j_of a₁) ∈ clippedMax T E_3 s lam δ m a₁ ω := by
          rw [hcl_eq a₁]; exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
        have hmem2 : (π a₁, j_of a₁) ∈ clippedMax T E_3 s lam δ m a₂ ω := by
          rw [hcl_eq a₂, ← hπeq, ← hj_eq]
          exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
        exact disjoint_left.mp hdis hmem1 hmem2
      have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ_inj
      -- By `inTriple T ω ∈ E_3`, some `a` must satisfy `outTriple T ω a ≠ inTriple T ω (π
      -- a)`.
      have hex_ne : ∃ a : Fin 3, outTriple T ω a ≠ inTriple T ω (π a) := by
        by_contra hall; push Not at hall
        have hinE3 : inTriple T ω ∈ E_3 := goodEvent3Sym_inE3 T E_3 m s δ hgood
        apply hE3_ne (inTriple T ω) hinE3
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b, rfl⟩
          obtain ⟨a, rfl⟩ := hπ_surj b
          exact ⟨a, hall a⟩
        · rintro ⟨a, rfl⟩
          exact ⟨π a, (hall a).symm⟩
      obtain ⟨a, ha_ne⟩ := hex_ne
      exact Finset.mem_biUnion.mpr ⟨((a, π a), j_of a), Finset.mem_univ _,
        (mem_cancelEvent_iff ..).mpr ⟨hgood, hloss, hcl_eq a, hch_eq a, ha_ne⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hex⟩)
  have hBz_le : ∑ ω ∈ Bz, unif3 α (m + 1) ω ≤ 3 * qProb T E_3 s lam δ (m + 1) 0 := by
    calc ∑ ω ∈ Bz, unif3 α (m + 1) ω
        ≤ ∑ a : Fin 3, ∑ ω ∈ Finset.univ.filter (fun ω : Tree3 α (m + 1) =>
            (clippedMax T E_3 s lam δ m a ω).card = 0), unif3 α (m + 1) ω :=
          sum_biUnion_le_of_nonneg hν_nn
      _ = ∑ _a : Fin 3, qProb T E_3 s lam δ (m + 1) 0 :=
          Finset.sum_congr rfl fun a _ => prob_clippedMax_card_eq T E_3 s lam δ m 0 a
      _ = 3 * qProb T E_3 s lam δ (m + 1) 0 := by rw [Fin.sum_univ_three]; ring
  have hBc_le : ∑ ω ∈ Bc, unif3 α (m + 1) ω ≤ 9 * (3 : ℝ) ^ m * ρ_min := by
    have hcard_idx : (Idx.card : ℝ) = 9 * (3 : ℝ) ^ m := by
      dsimp only [Idx]
      rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, card_leaf3]
      push_cast; ring
    calc ∑ ω ∈ Bc, unif3 α (m + 1) ω
        ≤ ∑ t ∈ Idx, ∑ ω ∈ cancelEvent T E_3 s lam δ m t.1.1 t.1.2 {t.2},
            unif3 α (m + 1) ω :=
          sum_biUnion_le_of_nonneg hν_nn
      _ ≤ ∑ _t ∈ Idx, ρ_min := Finset.sum_le_sum fun t _ =>
          hcancel t.1.1 t.1.2 {t.2} (by simp)
      _ = (Idx.card : ℝ) * ρ_min := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 9 * (3 : ℝ) ^ m * ρ_min := by rw [hcard_idx]
  have hBbad_eq : ∑ ω ∈ Bbad, unif3 α (m + 1) ω = badProb3 T E_3 s lam δ m := rfl
  calc ∑ ω ∈ A1, unif3 α (m + 1) ω
      ≤ ∑ ω ∈ Bbad ∪ (Bz ∪ Bc), unif3 α (m + 1) ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => hν_nn _
    _ ≤ (∑ ω ∈ Bbad, unif3 α (m + 1) ω) + ∑ ω ∈ Bz ∪ Bc, unif3 α (m + 1) ω :=
        sum_union_le_of_nonneg hν_nn
    _ ≤ badProb3 T E_3 s lam δ m + ((∑ ω ∈ Bz, unif3 α (m + 1) ω) +
          ∑ ω ∈ Bc, unif3 α (m + 1) ω) := by
        rw [hBbad_eq]; exact add_le_add le_rfl (sum_union_le_of_nonneg hν_nn)
    _ ≤ badProb3 T E_3 s lam δ m + 3 * qProb T E_3 s lam δ (m + 1) 0 +
          9 * (3 : ℝ) ^ m * ρ_min := by linarith only [hBz_le, hBc_le]

/-- Given an opaque split event `E_split` of mass `≥ 7
/ 10`, extract a fixed split configuration `(b, a₁, a₂, a₃, j₁, j₂, f₁,
  f₂, A₃)` with mass at
least `(7 / 10) / (18 * 3 ^ (6 * (l + 1)))`. -/
private lemma exists_fixed_split_of_Esplit (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → α))
    {s lam δ : ℝ} (hs : 1 < s) (hlam9 : 9 / 10 < lam) (hδ : 0 ≤ δ)
    (hcard : (Fintype.card α : ℝ) ≤ s ^ 2)
    (l : ℕ) (hδ_l : 15 * (4 : ℝ) ^ l * δ < 1 / 10)
    (E_split : Finset (Tree3 α (l + 1)))
    (hEsplit_mem : ∀ ω ∈ E_split,
      ω ∈ exactPartEvent3 T E_3 s lam δ l ∧
      (∀ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card = 2) ∧
      (∀ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card = 2) ∧
      ¬ (∀ a : Fin 3, ∃ b : Fin 3,
        clippedMax T E_3 s lam δ l a ω =
          embedChildLeaves b (chosenMax T E_3 s lam δ l (child3 ω b))))
    (hEsplit_mass : (7 / 10 : ℝ) ≤ ∑ ω ∈ E_split, unif3 α (l + 1) ω) :
    ∃ (b a₁ a₂ a₃ : Fin 3) (j₁ j₂ : Leaf3 l) (f₁ f₂ : Leaf3 (l + 1)) (A₃ :
      Finset (Leaf3 (l + 1))),
      a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ j₁ ≠ j₂ ∧
      f₁.1 ≠ b ∧ f₂.1 ≠ b ∧ A₃.card = 2 ∧ (∀ x ∈ A₃, x.1 ≠ b) ∧
      let E_cfg := Finset.univ.filter fun ω : Tree3 α (l + 1) =>
        ω ∈ goodEvent3Sym T E_3 l s δ ∧
        loss3 T s lam ω < 1 / 10 ∧
        chosenMax T E_3 s lam δ l (child3 ω b) = {j₁, j₂} ∧
        clippedMax T E_3 s lam δ l a₁ ω = {(b, j₁), f₁} ∧
        clippedMax T E_3 s lam δ l a₂ ω = {(b, j₂), f₂} ∧
        clippedMax T E_3 s lam δ l a₃ ω = A₃
      (7 / 10 : ℝ) / (18 * (3 : ℝ) ^ (6 * (l + 1))) ≤ ∑ ω ∈ E_cfg, unif3 α (l + 1) ω :=
        by
  classical
  have hν_nn : ∀ ω : Tree3 α (l + 1), 0 ≤ unif3 α (l + 1) ω :=
      fun ω => (unif3_pos hne (l + 1) ω).le
  let CfgType := Fin 3 × Equiv.Perm (Fin 3) × (Leaf3 l × Leaf3 l) ×
    (Leaf3 (l + 1) × Leaf3 (l + 1)) × (Leaf3 (l + 1) × Leaf3 (l + 1))
  let validCfg (c : CfgType) : Prop :=
    c.2.2.1.1 ≠ c.2.2.1.2 ∧
    c.2.2.2.1.1.1 ≠ c.1 ∧ c.2.2.2.1.2.1 ≠ c.1 ∧
    c.2.2.2.2.1 ≠ c.2.2.2.2.2 ∧ c.2.2.2.2.1.1 ≠ c.1 ∧ c.2.2.2.2.2.1 ≠ c.1
  let matchesCfg (c : CfgType) (ω : Tree3 α (l + 1)) : Prop :=
    ω ∈ goodEvent3Sym T E_3 l s δ ∧
    loss3 T s lam ω < 1 / 10 ∧
    chosenMax T E_3 s lam δ l (child3 ω c.1) = {c.2.2.1.1, c.2.2.1.2} ∧
    clippedMax T E_3 s lam δ l (c.2.1 0) ω = {(c.1, c.2.2.1.1), c.2.2.2.1.1} ∧
    clippedMax T E_3 s lam δ l (c.2.1 1) ω = {(c.1, c.2.2.1.2), c.2.2.2.1.2} ∧
    clippedMax T E_3 s lam δ l (c.2.1 2) ω = {c.2.2.2.2.1, c.2.2.2.2.2}
  let ValidCfgs : Finset CfgType := Finset.univ.filter validCfg
  have hex_cfg : ∀ ω ∈ E_split, ∃ cfg ∈ ValidCfgs, matchesCfg cfg ω := by
    intro ω hω
    obtain ⟨hex, hch2, hcl2, hnotall⟩ := hEsplit_mem ω hω
    obtain ⟨hgood, hloss, hsum_eq⟩ := (mem_exactPartEvent3_iff T E_3 s lam δ l ω).mp hex
    push Not at hnotall
    obtain ⟨a₁, ha₁_not⟩ := hnotall
    have hsp (a : Fin 3) :=
      clippedMax_spec hne T hTeq E_3 hs (by linarith only [hlam9] : 2 < 3 * lam) hδ hcard l a ω
    have hdisj := (loss3_and_disjoint_on_good hne T hTeq E_3 hs hlam9 hδ hδ_l
      hcard ω hgood).2 hloss
    have hdis_pair : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ →
        Disjoint (clippedMax T E_3 s lam δ l c₁ ω) (clippedMax T E_3 s lam δ l c₂ ω) :=
      fun _ _ hne' => disjoint_of_fin3_pairs (S := fun a => clippedMax T E_3 s lam δ l a ω)
        hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2 hne'
    have hunion_eq : clippedMax T E_3 s lam δ l 0 ω ∪ clippedMax T E_3 s lam δ l 1 ω ∪
        clippedMax T E_3 s lam δ l 2 ω = childrenUnion T E_3 s lam δ l ω := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_union.mp hx with hzeroOne | heq_right
        · rcases Finset.mem_union.mp hzeroOne with hzero | hle_left
          · exact (hsp 0).2.2 ⟨hgood, hloss⟩ hzero
          · exact (hsp 1).2.2 ⟨hgood, hloss⟩ hle_left
        · exact (hsp 2).2.2 ⟨hgood, hloss⟩ heq_right
      · rw [← hdisj.1]; dsimp only
        rw [← Fin.sum_univ_three (fun a => (clippedMax T E_3 s lam δ l a ω).card), hsum_eq,
          ← card_childrenUnion]
    obtain ⟨x₁, f₁, hxf_ne, ha₁_eq⟩ := Finset.card_eq_two.mp (hcl2 a₁)
    have hmem_emb (x : Leaf3 (l + 1)) (hx : x ∈ childrenUnion T E_3 s lam δ l ω) :
        x ∈ embedChildLeaves x.1 (chosenMax T E_3 s lam δ l (child3 ω x.1)) := by
      rcases x with ⟨c, j⟩
      dsimp only [childrenUnion, embedChildLeaves] at hx ⊢
      rcases Finset.mem_union.mp hx with hzeroOne | heq_right
      · rcases Finset.mem_union.mp hzeroOne with hzero | hle_left
        · obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hzero
          obtain ⟨hle_left', heq_right'⟩ := Prod.mk.inj heq
          exact Finset.mem_image.mpr ⟨j', by rw [← hle_left']; exact hj',
            Prod.ext rfl heq_right'⟩
        · obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hle_left
          obtain ⟨hle_left', heq_right'⟩ := Prod.mk.inj heq
          exact Finset.mem_image.mpr ⟨j', by rw [← hle_left']; exact hj',
            Prod.ext rfl heq_right'⟩
      · obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp heq_right
        obtain ⟨hle_left', heq_right'⟩ := Prod.mk.inj heq
        exact Finset.mem_image.mpr ⟨j', by rw [← hle_left']; exact hj',
          Prod.ext rfl heq_right'⟩
    have hxf_diff : x₁.1 ≠ f₁.1 := by
      intro hsame
      apply ha₁_not x₁.1
      have hsub_x1 : x₁ ∈ childrenUnion T E_3 s lam δ l ω :=
        (hsp a₁).2.2 ⟨hgood, hloss⟩ (ha₁_eq ▸ Finset.mem_insert_self _ _)
      have hsub_f1 : f₁ ∈ childrenUnion T E_3 s lam δ l ω :=
        (hsp a₁).2.2 ⟨hgood,
          hloss⟩ (ha₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hsub_a1 : clippedMax T E_3 s lam δ l a₁ ω ⊆
          embedChildLeaves x₁.1 (chosenMax T E_3 s lam δ l (child3 ω x₁.1)) := by
        intro z hz; rw [ha₁_eq] at hz
        rcases Finset.mem_insert.mp hz with hz1 | hz'
        · rw [hz1]; exact hmem_emb x₁ hsub_x1
        · rw [Finset.mem_singleton.mp hz', hsame]; exact hmem_emb f₁ hsub_f1
      refine Finset.eq_of_subset_of_card_le hsub_a1 ?_
      have hcard_emb :
          (embedChildLeaves x₁.1 (chosenMax T E_3 s lam δ l (child3 ω x₁.1))).card =
          (chosenMax T E_3 s lam δ l (child3 ω x₁.1)).card :=
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      rw [hcard_emb, hch2 x₁.1, hcl2 a₁]
    rcases x₁ with ⟨b, j₁⟩
    dsimp only at hxf_diff
    have hj1_mem : j₁ ∈ chosenMax T E_3 s lam δ l (child3 ω b) := by
      have hx1 : (b, j₁) ∈ childrenUnion T E_3 s lam δ l ω :=
        (hsp a₁).2.2 ⟨hgood, hloss⟩ (ha₁_eq ▸ Finset.mem_insert_self _ _)
      have hemb := hmem_emb (b, j₁) hx1
      obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hemb
      exact (Prod.mk.inj heq).2 ▸ hj'
    obtain ⟨j₁', j₂', hj'_ne, hSb_eq⟩ := Finset.card_eq_two.mp (hch2 b)
    have hex_j2 : ∃ j₂ : Leaf3 l, j₁ ≠ j₂ ∧
        chosenMax T E_3 s lam δ l (child3 ω b) = {j₁, j₂} := by
      rw [hSb_eq, Finset.mem_insert, Finset.mem_singleton] at hj1_mem
      rcases hj1_mem with rfl | rfl
      · exact ⟨j₂', hj'_ne, hSb_eq⟩
      · exact ⟨j₁', hj'_ne.symm, by rw [hSb_eq, Finset.pair_comm]⟩
    obtain ⟨j₂, hj12, hSb_pair⟩ := hex_j2
    have hbj2_in : (b, j₂) ∈ clippedMax T E_3 s lam δ l 0 ω ∪
        clippedMax T E_3 s lam δ l 1 ω ∪ clippedMax T E_3 s lam δ l 2 ω := by
      rw [hunion_eq]
      have hmem_emb' : (b, j₂) ∈
          embedChildLeaves b (chosenMax T E_3 s lam δ l (child3 ω b)) :=
        Finset.mem_image.mpr ⟨j₂, by rw [hSb_pair]; simp, rfl⟩
      dsimp only [childrenUnion]
      fin_cases b
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem_emb')
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem_emb')
      · exact Finset.mem_union_right _ hmem_emb'
    have hex_a2 : ∃ a₂ : Fin 3, (b, j₂) ∈ clippedMax T E_3 s lam δ l a₂ ω := by
      rcases Finset.mem_union.mp hbj2_in with hzeroOne | heq_right
      · rcases Finset.mem_union.mp hzeroOne with hzero | hle_left
        · exact ⟨0, hzero⟩
        · exact ⟨1, hle_left⟩
      · exact ⟨2, heq_right⟩
    obtain ⟨a₂, ha₂_mem⟩ := hex_a2
    have ha12 : a₁ ≠ a₂ := by
      intro heq; subst heq; rw [ha₁_eq] at ha₂_mem
      rcases Finset.mem_insert.mp ha₂_mem with hle_left | heq_right
      · exact hj12 (congrArg Prod.snd hle_left).symm
      · exact hxf_diff (congrArg Prod.fst (Finset.mem_singleton.mp heq_right))
    obtain ⟨y₁, y₂, hy_ne, ha₂_pair⟩ := Finset.card_eq_two.mp (hcl2 a₂)
    have hex_f2 : ∃ f₂ : Leaf3 (l + 1), (b, j₂) ≠ f₂ ∧
        clippedMax T E_3 s lam δ l a₂ ω = {(b, j₂), f₂} := by
      rw [ha₂_pair] at ha₂_mem
      rcases Finset.mem_insert.mp ha₂_mem with hle_left | heq_right
      · refine ⟨y₂, hle_left ▸ hy_ne, ?_⟩
        rw [ha₂_pair, hle_left]; ext z; rw [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · intro hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_singleton.mp hz')
      · have heq_right' : ((b, j₂) : Leaf3 (l + 1)) = y₂ := Finset.mem_singleton.mp heq_right
        refine ⟨y₁, heq_right' ▸ hy_ne.symm, ?_⟩
        rw [ha₂_pair, heq_right']; ext z; rw [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact Finset.mem_insert_self _ _
        · intro hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Or.inr rfl
          · exact Or.inl (Finset.mem_singleton.mp hz')
    obtain ⟨f₂, hbf2_ne, ha₂_eq⟩ := hex_f2
    have hf2_out : f₂.1 ≠ b := by
      intro hfb
      have hf2_ch : f₂ ∈ childrenUnion T E_3 s lam δ l ω :=
        (hsp a₂).2.2 ⟨hgood,
          hloss⟩ (ha₂_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hf2_j : f₂.2 ∈ chosenMax T E_3 s lam δ l (child3 ω b) := by
        have hemb := hmem_emb f₂ hf2_ch
        rw [hfb] at hemb
        obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hemb
        exact (Prod.mk.inj heq).2 ▸ hj'
      rw [hSb_pair, Finset.mem_insert, Finset.mem_singleton] at hf2_j
      rcases hf2_j with hle_left | heq_right
      · have heq : f₂ = (b, j₁) := Prod.ext hfb hle_left
        have hmem1 : f₂ ∈ clippedMax T E_3 s lam δ l a₁ ω := by
          rw [ha₁_eq, heq]; exact Finset.mem_insert_self _ _
        have hmem2 : f₂ ∈ clippedMax T E_3 s lam δ l a₂ ω := by
          rw [ha₂_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact disjoint_left.mp (hdis_pair a₁ a₂ ha12) hmem1 hmem2
      · exact hbf2_ne (Prod.ext hfb.symm heq_right.symm)
    have hx_ne : ∀ x y : Fin 3, x ≠ y →
        -(x + y) ≠ x ∧ -(x + y) ≠ y ∧ ∀ z : Fin 3, z ≠ x → z ≠ y → z = -(x + y) :=
          by decide
    let a₃ : Fin 3 := -(a₁ + a₂)
    have ha31 : a₃ ≠ a₁ := (hx_ne a₁ a₂ ha12).1
    have ha32 : a₃ ≠ a₂ := (hx_ne a₁ a₂ ha12).2.1
    obtain ⟨g₁, g₂, hg_ne, ha₃_eq⟩ := Finset.card_eq_two.mp (hcl2 a₃)
    have hg_out : ∀ x ∈ clippedMax T E_3 s lam δ l a₃ ω, x.1 ≠ b := by
      intro x hx hxb
      have hx_ch : x ∈ childrenUnion T E_3 s lam δ l ω := (hsp a₃).2.2 ⟨hgood, hloss⟩ hx
      have hx_j : x.2 ∈ chosenMax T E_3 s lam δ l (child3 ω b) := by
        have hemb := hmem_emb x hx_ch
        rw [hxb] at hemb
        obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hemb
        exact (Prod.mk.inj heq).2 ▸ hj'
      rw [hSb_pair, Finset.mem_insert, Finset.mem_singleton] at hx_j
      rcases hx_j with hle_left | heq_right
      · have heq : x = (b, j₁) := Prod.ext hxb hle_left
        exact disjoint_left.mp (hdis_pair a₃ a₁ ha31) hx
          (by rw [ha₁_eq, heq]; exact Finset.mem_insert_self _ _)
      · have heq : x = (b, j₂) := Prod.ext hxb heq_right
        exact disjoint_left.mp (hdis_pair a₃ a₂ ha32) hx
          (by rw [ha₂_eq, heq]; exact Finset.mem_insert_self _ _)
    let σ : Equiv.Perm (Fin 3) :=
      { toFun := ![a₁, a₂, a₃]
        invFun := fun i => if i = a₁ then 0 else if i = a₂ then 1 else 2
        left_inv := fun i => by fin_cases i <;> simp [ha12.symm, ha31, ha32]
        right_inv := fun i => by
          by_cases hle_left : i = a₁
          · subst hle_left; simp
          · by_cases heq_right : i = a₂
            · subst heq_right; simp [hle_left]
            · have hi_eq : i = a₃ := (hx_ne a₁ a₂ ha12).2.2 i hle_left heq_right
              subst hi_eq; simp [hle_left, heq_right] }
    let cfg : CfgType := (b, σ, (j₁, j₂), (f₁, f₂), (g₁, g₂))
    refine ⟨cfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hj12, hxf_diff.symm, hf2_out, hg_ne,
      hg_out g₁ (ha₃_eq ▸ Finset.mem_insert_self _ _),
      hg_out g₂ (ha₃_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩,
      hgood, hloss, hSb_pair,
      by dsimp only [cfg, σ]; exact ha₁_eq,
      by dsimp only [cfg, σ]; exact ha₂_eq,
      by dsimp only [cfg, σ]; exact ha₃_eq⟩
  have hEsplit_ne : E_split.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hEsplit_mass; linarith
  obtain ⟨ω₀, hω₀⟩ := hEsplit_ne
  obtain ⟨cfg₀, hcfg₀_v, _⟩ := hex_cfg ω₀ hω₀
  have hne_valid : ValidCfgs.Nonempty := ⟨cfg₀, hcfg₀_v⟩
  let pickCfg (ω : Tree3 α (l + 1)) : CfgType :=
    if h : ω ∈ E_split then (hex_cfg ω h).choose else cfg₀
  have hcard_valid : (ValidCfgs.card : ℝ) ≤ 18 * (3 : ℝ) ^ (6 * (l + 1)) := by
    have hcard_le' : ValidCfgs.card ≤ Fintype.card CfgType := Finset.card_le_univ _
    have hcard_eq : Fintype.card CfgType = 18 * (3 ^ l) ^ 2 * (3 ^ (l + 1)) ^ 4 := by
      dsimp only [CfgType]
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        show Fintype.card (Equiv.Perm (Fin 3)) = 6 by decide, card_leaf3, card_leaf3]
      ring
    have hl_le : (3 ^ l) ^ 2 ≤ (3 ^ (l + 1)) ^ 2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ l)) 2
    have hcard_le : Fintype.card CfgType ≤ 18 * 3 ^ (6 * (l + 1)) := by
      rw [hcard_eq, show 6 * (l + 1) = (l + 1) * 6 by ring, pow_mul]
      calc 18 * (3 ^ l) ^ 2 * (3 ^ (l + 1)) ^ 4
          ≤ 18 * (3 ^ (l + 1)) ^ 2 * (3 ^ (l + 1)) ^ 4 := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 18 hl_le)
        _ = 18 * (3 ^ (l + 1)) ^ 6 := by ring
    exact_mod_cast hcard_le'.trans hcard_le
  obtain ⟨cfg, hcfg_v, hcfg_max⟩ := ValidCfgs.exists_max_image
    (fun c => ∑ ω ∈ E_split.filter fun ω => pickCfg ω = c, unif3 α (l + 1) ω) hne_valid
  have hfib_mass : (7 / 10 : ℝ) / (18 * (3 : ℝ) ^ (6 * (l + 1))) ≤
      ∑ ω ∈ E_split.filter fun ω => pickCfg ω = cfg, unif3 α (l + 1) ω := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := E_split) (t := ValidCfgs) (g := pickCfg)
      (f := unif3 α (l + 1)) fun ω hω => by
        dsimp only [pickCfg]; rw [dite_eq_left hω]; exact (hex_cfg ω hω).choose_spec.1).symm
    have htot : (7 / 10 : ℝ) ≤
        (ValidCfgs.card : ℝ) * ∑ ω ∈ E_split.filter fun ω =>
          pickCfg ω = cfg, unif3 α (l + 1) ω := by
      calc (7 / 10 : ℝ) ≤ ∑ ω ∈ E_split, unif3 α (l + 1) ω := hEsplit_mass
        _ = ∑ c ∈ ValidCfgs, ∑ ω ∈ E_split.filter fun ω =>
            pickCfg ω = c, unif3 α (l + 1) ω := hfib
        _ ≤ ∑ _c ∈ ValidCfgs, ∑ ω ∈ E_split.filter fun ω =>
            pickCfg ω = cfg, unif3 α (l + 1) ω :=
            Finset.sum_le_sum hcfg_max
        _ = (ValidCfgs.card : ℝ) *
              ∑ ω ∈ E_split.filter fun ω => pickCfg ω = cfg, unif3 α (l + 1) ω := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hnn_max : 0 ≤ ∑ ω ∈ E_split.filter fun ω =>
        pickCfg ω = cfg, unif3 α (l + 1) ω :=
      Finset.sum_nonneg fun _ _ => hν_nn _
    have htot2 : (7 / 10 : ℝ) ≤
        (18 * (3 : ℝ) ^ (6 * (l + 1))) *
          ∑ ω ∈ E_split.filter fun ω => pickCfg ω = cfg, unif3 α (l + 1) ω :=
      htot.trans (mul_le_mul_of_nonneg_right hcard_valid hnn_max)
    exact (div_le_iff₀' (by positivity)).mpr htot2
  obtain ⟨hj12, hf1b, hf2b, hg12, hg1b, hg2b⟩ := (Finset.mem_filter.mp hcfg_v).2
  refine ⟨cfg.1, cfg.2.1 0, cfg.2.1 1, cfg.2.1 2, cfg.2.2.1.1, cfg.2.2.1.2,
    cfg.2.2.2.1.1, cfg.2.2.2.1.2, {cfg.2.2.2.2.1, cfg.2.2.2.2.2},
    fun h => absurd (cfg.2.1.injective h) (by decide),
    fun h => absurd (cfg.2.1.injective h) (by decide),
    fun h => absurd (cfg.2.1.injective h) (by decide),
    hj12, hf1b, hf2b, Finset.card_pair hg12, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hg1b
    · rw [Finset.mem_singleton.mp hx']; exact hg2b
  · refine hfib_mass.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hν_nn _)
    intro ω hω
    obtain ⟨hωE, hpick⟩ := Finset.mem_filter.mp hω
    have hm : matchesCfg cfg ω := by
      rw [← hpick]
      dsimp only [pickCfg]; rw [dite_eq_left hωE]; exact (hex_cfg ω hωE).choose_spec.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩

/-- Split configuration extracted from a 3-level good window `l`: a fixed child `b : Fin 3`,
two distinct leaves `j₁ ≠ j₂` in child `b`, three distinct outputs `a₁,
  a₂, a₃`, two leaves
`f₁, f₂` outside child `b`, and a pair `A₃` outside child `b`, with subevent
  mass at least `0.7
/ (18 * (3 ^ (l + 1)) ^ 6)`. -/
theorem exists_fixed_split_event (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → α))
    (hE3_inj : ∀ u ∈ E_3, ∀ i j : Fin 3, i ≠ j → u i ≠ u j)
    (hE3_ne : ∀ u ∈ E_3, Finset.univ.image u ≠ Finset.univ.image (T u))
    {s lam δ ρ_min : ℝ} (hs : 1 < s) (hlam9 : 9 / 10 < lam) (hδ : 0 ≤ δ)
    (hcard : (Fintype.card α : ℝ) ≤ s ^ 2)
    (l : ℕ) (hδ_small : 15 * (4 : ℝ) ^ (l + 2) * δ < 1 / 10)
    (hwin : badProb3 T E_3 s lam δ l + badProb3 T E_3 s lam δ (l + 1) +
      badProb3 T E_3 s lam δ (l + 2) ≤ 10 ^ (-16 : ℤ))
    (hρ_small : 9 * (3 : ℝ) ^ (2 * (l + 2)) * ρ_min ≤ 10 ^ (-16 : ℤ))
    (hρ_nn : 0 ≤ ρ_min)
    (hcancel : ∀ m : ℕ, m ≤ l + 2 →
      ∀ a b : Fin 3, ∀ S_b : Finset (Leaf3 m), S_b.card ≤ 2 →
      ∑ ω ∈ cancelEvent T E_3 s lam δ m a b S_b, unif3 α (m + 1) ω ≤ ρ_min) :
    ∃ (b a₁ a₂ a₃ : Fin 3) (j₁ j₂ : Leaf3 l) (f₁ f₂ : Leaf3 (l + 1)) (A₃ :
      Finset (Leaf3 (l + 1))),
      a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ j₁ ≠ j₂ ∧
      f₁.1 ≠ b ∧ f₂.1 ≠ b ∧ A₃.card = 2 ∧ (∀ x ∈ A₃, x.1 ≠ b) ∧
      let E_cfg := Finset.univ.filter fun ω : Tree3 α (l + 1) =>
        ω ∈ goodEvent3Sym T E_3 l s δ ∧
        loss3 T s lam ω < 1 / 10 ∧
        chosenMax T E_3 s lam δ l (child3 ω b) = {j₁, j₂} ∧
        clippedMax T E_3 s lam δ l a₁ ω = {(b, j₁), f₁} ∧
        clippedMax T E_3 s lam δ l a₂ ω = {(b, j₂), f₂} ∧
        clippedMax T E_3 s lam δ l a₃ ω = A₃
      (7 / 10 : ℝ) / (18 * (3 : ℝ) ^ (6 * (l + 1))) ≤ ∑ ω ∈ E_cfg, unif3 α (l + 1) ω :=
        by
  have hν_nn : ∀ m (ω : Tree3 α m), 0 ≤ unif3 α m ω := fun m ω => (unif3_pos hne m ω).le
  have hbp_nn : ∀ m, 0 ≤ badProb3 T E_3 s lam δ m := fun m =>
    Finset.sum_nonneg fun ω _ => hν_nn (m + 1) ω
  have hbp_le : ∀ m, m ∈ ({l, l + 1, l + 2} : Finset ℕ) →
      badProb3 T E_3 s lam δ m ≤ 10 ^ (-16 : ℤ) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm
    · rw [hm]; linarith only [hwin, hbp_nn (l + 1), hbp_nn (l + 2)]
    · rw [hm]; linarith only [hwin, hbp_nn l, hbp_nn (l + 2)]
    · rw [hm]; linarith only [hwin, hbp_nn l, hbp_nn (l + 1)]
  have hδ_m : ∀ m, m ≤ l + 2 → 15 * (4 : ℝ) ^ m * δ < 1 / 10 := fun m hm => by
    have hm_le : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (l + 2) := pow_le_pow_right₀ (by norm_num) hm
    nlinarith
  have hρ_le_16 : ρ_min ≤ 10 ^ (-16 : ℤ) := by
    have hl_one : (1 : ℝ) ≤ 9 * (3 : ℝ) ^ (2 * (l + 2)) := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (2 * (l + 2)) := one_le_pow₀ (by norm_num)
      linarith
    nlinarith
  -- `q₀(m) ≤ 10⁻⁵` for `m ∈ {l, l+1, l+2}`.
  have hq0 : ∀ m, m ∈ ({l, l + 1, l + 2} : Finset ℕ) →
      qProb T E_3 s lam δ m 0 ≤ 10 ^ (-5 : ℤ) := by
    intro m hm
    have hmle : m ≤ l + 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> omega
    have hcube := q0_cube_le hne T E_3 hE3_inj m (hcancel m hmle)
    have hqProb_le : (qProb T E_3 s lam δ m 0) ^ 3 ≤ (10 ^ (-5 : ℤ) : ℝ) ^ 3 := by
      have hbp := hbp_le m hm
      have hnum : (10 ^ (-16 : ℤ) : ℝ) + 2 * (10 ^ (-16 : ℤ) : ℝ) ≤
          (10 ^ (-5 : ℤ) : ℝ) ^ 3 := by
        norm_num
      linarith only [hcube, hbp, hρ_le_16, hnum]
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge hqProb_le (pow_lt_pow_left₀ hlt (by norm_num) (by decide : 3 ≠ 0))
  -- `q₁(m) ≤ 0.04` for `m ∈ {l, l+1}`.
  have hq1 : ∀ m, m ∈ ({l, l + 1} : Finset ℕ) → qProb T E_3 s lam δ m 1 ≤ 4 / 100 := by
    intro m hm
    have hmle : m ≤ l + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> omega
    have hcube := q1_cube_le hne T hTeq E_3 hE3_ne hs hlam9 hδ hcard m (hδ_m m (by omega))
      (hcancel m (by omega))
    have h3le : 9 * (3 : ℝ) ^ m * ρ_min ≤ 10 ^ (-16 : ℤ) := by
      have hpow : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (2 * (l + 2)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hbp : badProb3 T E_3 s lam δ m ≤ 10 ^ (-16 : ℤ) :=
      hbp_le m (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
    have hq0_next : qProb T E_3 s lam δ (m + 1) 0 ≤ 10 ^ (-5 : ℤ) :=
      hq0 (m + 1) (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl <;> simp)
    have hqProb_le : (qProb T E_3 s lam δ m 1) ^ 3 ≤ (4 / 100 : ℝ) ^ 3 := by
      norm_num at hbp hq0_next h3le
      linarith only [hcube, hbp, hq0_next, h3le]
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge hqProb_le (pow_lt_pow_left₀ hlt (by norm_num) (by decide : 3 ≠ 0))
  -- `q₂(l) ≥ 0.95`, hence `E_split` has probability `≥ 7 / 10`.
  have hq2 : (95 / 100 : ℝ) ≤ qProb T E_3 s lam δ l 2 := by
    have hlam3 : 2 < 3 * lam := by linarith only [hlam9]
    have hsum := qProb_sum_three hne T E_3 hs hlam3 hδ hcard l
    have hq0Spec := hq0 l (by simp)
    have hq1Spec := hq1 l (by simp)
    norm_num at hq0Spec
    linarith only [hsum, hq0Spec, hq1Spec]
  let E_split : Finset (Tree3 α (l + 1)) := Finset.univ.filter fun ω =>
    ω ∈ exactPartEvent3 T E_3 s lam δ l ∧
    (∀ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card = 2) ∧
    (∀ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card = 2) ∧
    ¬ (∀ a : Fin 3, ∃ b : Fin 3,
      clippedMax T E_3 s lam δ l a ω =
        embedChildLeaves b (chosenMax T E_3 s lam δ l (child3 ω b)))
  have hEsplit_mass : (7 / 10 : ℝ) ≤ ∑ ω ∈ E_split, unif3 α (l + 1) ω := by
    let A2 := Finset.univ.filter fun ω : Tree3 α (l + 1) =>
      ∀ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card = 2
    let Bbad := Finset.univ \ exactPartEvent3 T E_3 s lam δ l
    let Bsmall : Finset (Tree3 α (l + 1)) :=
      (Finset.univ : Finset (Fin 3)).biUnion fun a =>
        (Finset.univ.filter fun ω => (clippedMax T E_3 s lam δ l a ω).card = 0) ∪
        (Finset.univ.filter fun ω => (clippedMax T E_3 s lam δ l a ω).card = 1)
    let Idx2 := (Finset.univ : Finset (Fin 3 × Fin 3)) ×ˢ
      (Finset.univ : Finset (Leaf3 l × Leaf3 l))
    let Bc2 : Finset (Tree3 α (l + 1)) :=
      Idx2.biUnion fun t => cancelEvent T E_3 s lam δ l t.1.1 t.1.2 {t.2.1, t.2.2}
    have hcov : A2 ⊆ E_split ∪ (Bbad ∪ (Bsmall ∪ Bc2)) := by
      intro ω hω
      by_cases hex : ω ∈ exactPartEvent3 T E_3 s lam δ l
      · by_cases hcl2 : ∀ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card = 2
        · by_cases hall : ∀ a : Fin 3, ∃ b : Fin 3,
              clippedMax T E_3 s lam δ l a ω =
                embedChildLeaves b (chosenMax T E_3 s lam δ l (child3 ω b))
          -- All three `clippedMax a` equal some `embedChildLeaves (π a) S_{π a}` →
          -- cancellation.
          · refine Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
            choose π hπ using hall
            obtain ⟨hgood, hloss, _⟩ := (mem_exactPartEvent3_iff T E_3 s lam δ l ω).mp hex
            have hdisj := (loss3_and_disjoint_on_good hne T hTeq E_3 hs hlam9 hδ
              (hδ_m l (by omega)) hcard ω hgood).2 hloss
            have hπ_inj : Function.Injective π := by
              intro a₁ a₂ hπeq
              by_contra hne'
              have hdis : Disjoint (clippedMax T E_3 s lam δ l a₁ ω)
                  (clippedMax T E_3 s lam δ l a₂ ω) :=
                disjoint_of_fin3_pairs (S := fun a => clippedMax T E_3 s lam δ l a ω)
                  hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2 hne'
              have hne_c : (clippedMax T E_3 s lam δ l a₁ ω).Nonempty :=
                Finset.card_pos.mp (by rw [hcl2 a₁]; decide)
              obtain ⟨x, hx⟩ := hne_c
              have hx2 : x ∈ clippedMax T E_3 s lam δ l a₂ ω := by
                rw [hπ a₂, ← hπeq, ← hπ a₁]; exact hx
              exact disjoint_left.mp hdis hx hx2
            have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ_inj
            have hex_ne : ∃ a : Fin 3, outTriple T ω a ≠ inTriple T ω (π a) := by
              by_contra hall_eq; push Not at hall_eq
              have hinE3 : inTriple T ω ∈ E_3 := goodEvent3Sym_inE3 T E_3 l s δ hgood
              apply hE3_ne (inTriple T ω) hinE3
              ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨b, rfl⟩; obtain ⟨a, rfl⟩ := hπ_surj b; exact ⟨a, hall_eq a⟩
              · rintro ⟨a, rfl⟩; exact ⟨π a, (hall_eq a).symm⟩
            obtain ⟨a, ha_ne⟩ := hex_ne
            have hch2 := (Finset.mem_filter.mp hω).2 (π a)
            obtain ⟨j₁, j₂, _, hpair_eq⟩ := Finset.card_eq_two.mp hch2
            refine Finset.mem_biUnion.mpr ⟨((a, π a), (j₁, j₂)), Finset.mem_univ _,
              (mem_cancelEvent_iff ..).mpr ⟨hgood, hloss, ?_, hpair_eq, ha_ne⟩⟩
            rw [hπ a, hpair_eq]
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hex, (Finset.mem_filter.mp hω).2, hcl2, hall⟩)
        · push Not at hcl2
          obtain ⟨a, ha⟩ := hcl2
          have hlam3 : 2 < 3 * lam := by linarith only [hlam9]
          have hle := (clippedMax_spec hne T hTeq E_3 hs hlam3 hδ hcard l a ω).1
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩)))
          have hcard_eq : (clippedMax T E_3 s lam δ l a ω).card = 0 ∨
              (clippedMax T E_3 s lam δ l a ω).card = 1 := by omega
          rcases hcard_eq with hq0Spec | hl_one
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0Spec⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_one⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hex⟩))
    have hBsmall_le : ∑ ω ∈ Bsmall, unif3 α (l + 1) ω ≤
        3 * (qProb T E_3 s lam δ (l + 1) 0 + qProb T E_3 s lam δ (l + 1) 1) := by
      calc ∑ ω ∈ Bsmall, unif3 α (l + 1) ω
          ≤ ∑ a : Fin 3, ∑ ω ∈ (Finset.univ.filter fun ω : Tree3 α (l + 1) =>
                (clippedMax T E_3 s lam δ l a ω).card = 0) ∪
              (Finset.univ.filter fun ω : Tree3 α (l + 1) =>
                (clippedMax T E_3 s lam δ l a ω).card = 1), unif3 α (l + 1) ω :=
            sum_biUnion_le_of_nonneg (hν_nn (l + 1))
        _ ≤ ∑ a : Fin 3, (qProb T E_3 s lam δ (l + 1) 0 + qProb T E_3 s lam δ (l + 1) 1) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hl_one :=
                sum_union_le_of_nonneg (s₁ := Finset.univ.filter fun ω : Tree3 α (l + 1) =>
                (clippedMax T E_3 s lam δ l a ω).card = 0)
              (s₂ := Finset.univ.filter fun ω : Tree3 α (l + 1) =>
                (clippedMax T E_3 s lam δ l a ω).card = 1) (hν_nn (l + 1))
            rwa [prob_clippedMax_card_eq, prob_clippedMax_card_eq] at hl_one
        _ = 3 * (qProb T E_3 s lam δ (l + 1) 0 + qProb T E_3 s lam δ (l + 1) 1) := by
            rw [Fin.sum_univ_three]; ring
    have hBc2_le : ∑ ω ∈ Bc2, unif3 α (l + 1) ω ≤ 10 ^ (-16 : ℤ) := by
      have hcard_idx : (Idx2.card : ℝ) = 9 * (3 : ℝ) ^ (2 * l) := by
        dsimp only [Idx2]
        rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_prod,
          Fintype.card_prod, Fintype.card_fin, card_leaf3]
        push_cast; rw [two_mul, pow_add]
      have hpow : (3 : ℝ) ^ (2 * l) ≤ (3 : ℝ) ^ (2 * (l + 2)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc ∑ ω ∈ Bc2, unif3 α (l + 1) ω
          ≤ ∑ t ∈ Idx2, ∑ ω ∈ cancelEvent T E_3 s lam δ l t.1.1 t.1.2 {t.2.1, t.2.2},
              unif3 α (l + 1) ω :=
            sum_biUnion_le_of_nonneg (hν_nn (l + 1))
        _ ≤ ∑ _t ∈ Idx2, ρ_min := Finset.sum_le_sum fun t _ =>
              hcancel l (by omega) t.1.1 t.1.2 {t.2.1, t.2.2} (Finset.card_le_two)
        _ = (Idx2.card : ℝ) * ρ_min := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 9 * (3 : ℝ) ^ (2 * l) * ρ_min := by rw [hcard_idx]
        _ ≤ 9 * (3 : ℝ) ^ (2 * (l + 2)) * ρ_min := by nlinarith
        _ ≤ 10 ^ (-16 : ℤ) := hρ_small
    have hA2_mass : (95 / 100 : ℝ) ^ 3 ≤ ∑ ω ∈ A2, unif3 α (l + 1) ω := by
      rw [prob_all_children_card_eq T E_3 s lam δ l 2]
      exact pow_le_pow_left₀ (by norm_num) hq2 3
    have hBbad_eq : ∑ ω ∈ Bbad, unif3 α (l + 1) ω = badProb3 T E_3 s lam δ l := rfl
    have htot : ∑ ω ∈ A2, unif3 α (l + 1) ω ≤
        (∑ ω ∈ E_split, unif3 α (l + 1) ω) + badProb3 T E_3 s lam δ l +
        (∑ ω ∈ Bsmall, unif3 α (l + 1) ω) + (∑ ω ∈ Bc2, unif3 α (l + 1) ω) := by
      calc ∑ ω ∈ A2, unif3 α (l + 1) ω
          ≤ ∑ ω ∈ E_split ∪ (Bbad ∪ (Bsmall ∪ Bc2)), unif3 α (l + 1) ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => hν_nn (l + 1) _
        _ ≤ (∑ ω ∈ E_split, unif3 α (l + 1) ω) + ∑ ω ∈ Bbad ∪ (Bsmall ∪ Bc2),
            unif3 α (l + 1) ω :=
            sum_union_le_of_nonneg (hν_nn (l + 1))
        _ ≤ (∑ ω ∈ E_split, unif3 α (l + 1) ω) + (badProb3 T E_3 s lam δ l +
              ∑ ω ∈ Bsmall ∪ Bc2, unif3 α (l + 1) ω) := by
            rw [← hBbad_eq]; exact add_le_add le_rfl (sum_union_le_of_nonneg (hν_nn (l + 1)))
        _ ≤ (∑ ω ∈ E_split, unif3 α (l + 1) ω) + (badProb3 T E_3 s lam δ l +
              ((∑ ω ∈ Bsmall, unif3 α (l + 1) ω) + ∑ ω ∈ Bc2, unif3 α (l + 1) ω)) :=
            add_le_add le_rfl (add_le_add le_rfl (sum_union_le_of_nonneg (hν_nn (l + 1))))
        _ = _ := by ring
    have hbp0 := hbp_le l (by simp)
    have hq0_1 := hq0 (l + 1) (by simp)
    have hq1_1 := hq1 (l + 1) (by simp)
    norm_num at hA2_mass hbp0 hq0_1 hBc2_le
    linarith only [hA2_mass, htot, hbp0, hBsmall_le, hq0_1, hq1_1, hBc2_le]
  exact exists_fixed_split_of_Esplit hne T hTeq E_3 hs hlam9 hδ hcard l (hδ_m l (by omega))
    E_split (fun ω hω => (Finset.mem_filter.mp hω).2) hEsplit_mass

end SplitEventExtraction

end TripleSums
