/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Insertion
public import TripleSums.Equivariance
public import TripleSums.Surprisal

/-!
We maximize the score at a ternary node and bound the size of a maximizing set. (Section 5 of
the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section TreeDefs

/-- Full ternary tree of height `l` with leaves in `α`. -/
inductive Tree3 (α : Type*) : ℕ → Type _
  | leaf (x : α) : Tree3 α 0
  | node {l : ℕ} (t₀ t₁ t₂ : Tree3 α l) : Tree3 α (l + 1)

/-- Leaf index type for `Tree3 α l` (cardinality `3 ^ l`). -/
def Leaf3 : ℕ → Type
  | 0 => Unit
  | l + 1 => Fin 3 × Leaf3 l

/-- Negative-slot index type for `Tree3 α l` (cardinality `3 ^ l - 1`). -/
def Neg3 : ℕ → Type
  | 0 => Empty
  | l + 1 => (Fin 3 × Neg3 l) ⊕ Fin 2

instance instFintypeLeaf3 : ∀ l, Fintype (Leaf3 l)
  | 0 => inferInstanceAs (Fintype Unit)
  | l + 1 => letI := instFintypeLeaf3 l; inferInstanceAs (Fintype (Fin 3 × Leaf3 l))

instance instDecEqLeaf3 : ∀ l, DecidableEq (Leaf3 l)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | l + 1 => letI := instDecEqLeaf3 l; inferInstanceAs (DecidableEq (Fin 3 × Leaf3 l))

instance instFintypeNeg3 : ∀ l, Fintype (Neg3 l)
  | 0 => inferInstanceAs (Fintype Empty)
  | l + 1 => letI := instFintypeNeg3 l; inferInstanceAs (Fintype ((Fin 3 × Neg3 l) ⊕ Fin 2))

instance instDecEqNeg3 : ∀ l, DecidableEq (Neg3 l)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | l + 1 => letI := instDecEqNeg3 l; inferInstanceAs (DecidableEq ((Fin 3 × Neg3 l) ⊕ Fin 2))

lemma card_leaf3 : ∀ l, Fintype.card (Leaf3 l) = 3 ^ l
  | 0 => by change Fintype.card Unit = 1; exact Fintype.card_unit
  | l + 1 => by
    change Fintype.card (Fin 3 × Leaf3 l) = 3 ^ (l + 1)
    rw [Fintype.card_prod, Fintype.card_fin, card_leaf3 l, pow_succ']

lemma card_neg3 : ∀ l, Fintype.card (Neg3 l) = 3 ^ l - 1
  | 0 => by change Fintype.card Empty = 0; exact Fintype.card_empty
  | l + 1 => by
    change Fintype.card ((Fin 3 × Neg3 l) ⊕ Fin 2) = 3 ^ (l + 1) - 1
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_neg3 l,
      pow_succ']
    have hl_one : 1 ≤ 3 ^ l := Nat.one_le_pow l 3 (by decide)
    omega

/-- Leaf evaluation `Tree3 α l ≃ (Leaf3 l → α)`. -/
def tree3EquivFun {α : Type*} : ∀ l, Tree3 α l ≃ (Leaf3 l → α)
  | 0 =>
    { toFun := fun t _ => match t with | .leaf x => x
      invFun := fun f => .leaf (f ())
      left_inv := fun t => by cases t; rfl
      right_inv := fun f => by funext u; cases u; rfl }
  | l + 1 =>
    let ih := tree3EquivFun (α := α) l
    { toFun := fun t idx =>
        match t with
        | .node t₀ t₁ t₂ =>
          match idx.1 with
          | 0 => ih t₀ idx.2
          | 1 => ih t₁ idx.2
          | 2 => ih t₂ idx.2
      invFun := fun f =>
        .node (ih.symm fun j => f (0, j))
          (ih.symm fun j => f (1, j))
          (ih.symm fun j => f (2, j))
      left_inv := fun t => by
        cases t with
        | node t₀ t₁ t₂ => simp [ih.symm_apply_apply]
      right_inv := fun f => by
        funext ⟨i, j⟩
        fin_cases i <;> simp [ih.apply_symm_apply] }

instance instFintypeTree3 {α : Type*} [Fintype α] (l : ℕ) : Fintype (Tree3 α l) :=
  Fintype.ofEquiv (Leaf3 l → α) (tree3EquivFun l).symm

instance instDecEqTree3 {α : Type*} [DecidableEq α] : ∀ l, DecidableEq (Tree3 α l)
  | 0 => fun a b => by
    cases a with | leaf x => cases b with | leaf y =>
    by_cases h : x = y
    · subst h; exact isTrue rfl
    · exact isFalse fun heq => h (by cases heq; rfl)
  | l + 1 =>
    letI := instDecEqTree3 (α := α) l
    fun a b => by
      cases a with | node a₀ a₁ a₂ => cases b with | node b₀ b₁ b₂ =>
      by_cases h : a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂
      · obtain ⟨rfl, rfl, rfl⟩ := h; exact isTrue rfl
      · exact isFalse fun heq => h (by cases heq; exact ⟨rfl, rfl, rfl⟩)

lemma card_tree3 {α : Type*} [Fintype α] (l : ℕ) :
    Fintype.card (Tree3 α l) = (Fintype.card α) ^ (3 ^ l) := by
  rw [Fintype.card_congr (tree3EquivFun l), Fintype.card_fun, card_leaf3]

/-- Leaf lookup at index `j : Leaf3 l`. -/
def leafAt {α : Type*} {l : ℕ} (ω : Tree3 α l) (j : Leaf3 l) : α :=
  tree3EquivFun l ω j

/-- Child lookup `child3 ω i : Tree3 α l` for a height-`(l + 1)` tree. -/
def child3 {α : Type*} {l : ℕ} (ω : Tree3 α (l + 1)) (i : Fin 3) : Tree3 α l :=
  match ω with
  | .node t₀ t₁ t₂ => ![t₀, t₁, t₂] i

/-- Child tuple equivalence `Tree3 α (l + 1) ≃ (Fin 3 → Tree3 α l)`. -/
def nodeEquiv {α : Type*} (l : ℕ) : Tree3 α (l + 1) ≃ (Fin 3 → Tree3 α l) where
  toFun := child3
  invFun := fun f => .node (f 0) (f 1) (f 2)
  left_inv := fun t => by cases t; rfl
  right_inv := fun f => by funext i; fin_cases i <;> rfl

lemma leafAt_node {α : Type*} {l : ℕ} (ω : Tree3 α (l + 1)) (i : Fin 3) (j : Leaf3 l) :
    leafAt ω (i, j) = leafAt (child3 ω i) j := by
  cases ω with
  | node t₀ t₁ t₂ => fin_cases i <;> rfl

/-- Permute the three top subtrees of a height-`(l + 1)` tree by `σ : Equiv.Perm (Fin 3)`. -/
def permNode3 {α : Type*} {l : ℕ} (σ : Equiv.Perm (Fin 3)) :
    Equiv.Perm (Tree3 α (l + 1)) :=
  (nodeEquiv l).trans ((Equiv.arrowCongr σ (Equiv.refl (Tree3 α l))).trans (nodeEquiv l).symm)

lemma child3_permNode3 {α : Type*} {l : ℕ} (σ : Equiv.Perm (Fin 3))
    (ω : Tree3 α (l + 1)) (i : Fin 3) :
    child3 (permNode3 σ ω) i = child3 ω (σ.symm i) := by
  cases ω with
  | node t₀ t₁ t₂ =>
    change child3 (.node (child3 (.node t₀ t₁ t₂) (σ.symm 0))
      (child3 (.node t₀ t₁ t₂) (σ.symm 1))
      (child3 (.node t₀ t₁ t₂) (σ.symm 2))) i = child3 (.node t₀ t₁ t₂) (σ.symm i)
    fin_cases i <;> rfl

lemma leafAt_permNode3 {α : Type*} {l : ℕ} (σ : Equiv.Perm (Fin 3))
    (ω : Tree3 α (l + 1)) (i : Fin 3) (j : Leaf3 l) :
    leafAt (permNode3 σ ω) (i, j) = leafAt ω (σ.symm i, j) := by
  rw [leafAt_node, child3_permNode3, ← leafAt_node]

/-- Evaluate the root of a height-`l` tree under `T`. -/
def root3 {α : Type*} (T : Equiv.Perm (Fin 3 → α)) : ∀ {l : ℕ}, Tree3 α l → α
  | 0, .leaf x => x
  | _ + 1, .node t₀ t₁ t₂ => T ![root3 T t₀, root3 T t₁, root3 T t₂] 0

/-- Evaluate the negative list of a height-`l` tree under `T`. -/
def neg3 {α : Type*} (T : Equiv.Perm (Fin 3 → α)) : ∀ {l : ℕ}, Tree3 α l →
    (Neg3 l → α)
  | 0, .leaf _ => Empty.elim
  | _ + 1, .node t₀ t₁ t₂ => fun idx =>
      let out := T ![root3 T t₀, root3 T t₁, root3 T t₂]
      match idx with
      | .inl (i, j) =>
        match i with
        | 0 => neg3 T t₀ j
        | 1 => neg3 T t₁ j
        | 2 => neg3 T t₂ j
      | .inr 0 => out 1
      | .inr 1 => out 2

/-- Input root triple `(root3 T t₀, root3 T t₁, root3 T t₂)` at height `l + 1`. -/
def inTriple {α : Type*} {l : ℕ} (T : Equiv.Perm (Fin 3 → α))
    (ω : Tree3 α (l + 1)) : Fin 3 → α :=
  fun i => root3 T (child3 ω i)

/-- Output root triple `T (inTriple T ω)` at height `l + 1`. -/
def outTriple {α : Type*} {l : ℕ} (T : Equiv.Perm (Fin 3 → α))
    (ω : Tree3 α (l + 1)) : Fin 3 → α :=
  T (inTriple T ω)

lemma root3_eq_outTriple_zero {α : Type*} {l : ℕ} (T : Equiv.Perm (Fin 3 → α))
    (ω : Tree3 α (l + 1)) : root3 T ω = outTriple T ω 0 := by
  cases ω with
  | node t₀ t₁ t₂ =>
    exact congrArg (fun f => T f 0) (funext fun i => by fin_cases i <;> rfl)

lemma outTriple_permNode3 {α : Type*} {l : ℕ} (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (σ : Equiv.Perm (Fin 3)) (ω : Tree3 α (l + 1)) (a : Fin 3) :
    outTriple T (permNode3 σ ω) a = outTriple T ω (σ.symm a) := by
  have hin : inTriple T (permNode3 σ ω) = (inTriple T ω) ∘ σ.symm := by
    funext i; simp [inTriple, child3_permNode3]
  change T (inTriple T (permNode3 σ ω)) a = T (inTriple T ω) (σ.symm a)
  rw [hin, hTeq σ.symm (inTriple T ω)]
  rfl

/-- Cyclic permutation of `Fin 3` mapping `0 ↦ a` (and `a ↦ 0` when inverted). -/
def shiftFin3 (a : Fin 3) : Equiv.Perm (Fin 3) :=
  match a with
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 0 2

lemma shiftFin3_symm_zero (a : Fin 3) : (shiftFin3 a).symm 0 = a := by
  fin_cases a <;> decide

/-- Inverse map of `rootNegEquiv`. -/
def rootNegInv {α : Type*} (T : Equiv.Perm (Fin 3 → α)) :
    ∀ l : ℕ, α × (Neg3 l → α) → Tree3 α l
  | 0, p => .leaf p.1
  | l + 1, p =>
      let out : Fin 3 → α := ![p.1, p.2 (.inr 0), p.2 (.inr 1)]
      let inp := T.symm out
      .node
        (rootNegInv T l (inp 0, fun j => p.2 (.inl (0, j))))
        (rootNegInv T l (inp 1, fun j => p.2 (.inl (1, j))))
        (rootNegInv T l (inp 2, fun j => p.2 (.inl (2, j))))

lemma rootNegInv_left_inv {α : Type*} (T : Equiv.Perm (Fin 3 → α)) :
    ∀ (l : ℕ) (t : Tree3 α l), rootNegInv T l (root3 T t, neg3 T t) = t
  | 0, .leaf _ => rfl
  | l + 1, .node t₀ t₁ t₂ => by
      have hvec : ![root3 T (Tree3.node t₀ t₁ t₂),
          neg3 T (Tree3.node t₀ t₁ t₂) (Sum.inr 0),
          neg3 T (Tree3.node t₀ t₁ t₂) (Sum.inr 1)] =
          T ![root3 T t₀, root3 T t₁, root3 T t₂] := by
        funext i; fin_cases i <;> rfl
      change Tree3.node
        (rootNegInv T l (T.symm ![root3 T (.node t₀ t₁ t₂),
          neg3 T (.node t₀ t₁ t₂) (.inr 0), neg3 T (.node t₀ t₁ t₂) (.inr 1)] 0,
          fun j => neg3 T t₀ j))
        (rootNegInv T l (T.symm ![root3 T (.node t₀ t₁ t₂),
          neg3 T (.node t₀ t₁ t₂) (.inr 0), neg3 T (.node t₀ t₁ t₂) (.inr 1)] 1,
          fun j => neg3 T t₁ j))
        (rootNegInv T l (T.symm ![root3 T (.node t₀ t₁ t₂),
          neg3 T (.node t₀ t₁ t₂) (.inr 0), neg3 T (.node t₀ t₁ t₂) (.inr 1)] 2,
          fun j => neg3 T t₂ j)) = .node t₀ t₁ t₂
      rw [hvec, T.symm_apply_apply]
      change Tree3.node (rootNegInv T l (root3 T t₀, neg3 T t₀))
        (rootNegInv T l (root3 T t₁, neg3 T t₁))
        (rootNegInv T l (root3 T t₂, neg3 T t₂)) = .node t₀ t₁ t₂
      rw [rootNegInv_left_inv T l t₀, rootNegInv_left_inv T l t₁, rootNegInv_left_inv T l t₂]

lemma rootNegInv_right_inv {α : Type*} (T : Equiv.Perm (Fin 3 → α)) :
    ∀ (l : ℕ) (p : α × (Neg3 l → α)),
      (root3 T (rootNegInv T l p), neg3 T (rootNegInv T l p)) = p
  | 0, ⟨x, f⟩ => by
      refine Prod.ext rfl ?_
      funext e; exact Empty.elim e
  | l + 1, ⟨u₀, f⟩ => by
      let out : Fin 3 → α := ![u₀, f (.inr 0), f (.inr 1)]
      let inp := T.symm out
      let s₀ := rootNegInv T l (inp 0, fun j => f (.inl (0, j)))
      let s₁ := rootNegInv T l (inp 1, fun j => f (.inl (1, j)))
      let s₂ := rootNegInv T l (inp 2, fun j => f (.inl (2, j)))
      have hr0 : root3 T s₀ = inp 0 := congrArg Prod.fst (rootNegInv_right_inv T l _)
      have hr1 : root3 T s₁ = inp 1 := congrArg Prod.fst (rootNegInv_right_inv T l _)
      have hr2 : root3 T s₂ = inp 2 := congrArg Prod.fst (rootNegInv_right_inv T l _)
      have hn0 : neg3 T s₀ = fun j => f (.inl (0, j)) :=
        congrArg Prod.snd (rootNegInv_right_inv T l _)
      have hn1 : neg3 T s₁ = fun j => f (.inl (1, j)) :=
        congrArg Prod.snd (rootNegInv_right_inv T l _)
      have hn2 : neg3 T s₂ = fun j => f (.inl (2, j)) :=
        congrArg Prod.snd (rootNegInv_right_inv T l _)
      have hvec : ![root3 T s₀, root3 T s₁, root3 T s₂] = inp := by
        funext i; fin_cases i <;> simp [hr0, hr1, hr2]
      have hT : T ![root3 T s₀, root3 T s₁, root3 T s₂] = out := by
        rw [hvec]; exact T.apply_symm_apply out
      refine Prod.ext ?_ ?_
      · change T ![root3 T s₀, root3 T s₁, root3 T s₂] 0 = u₀
        rw [hT]; rfl
      · funext idx
        cases idx with
        | inl ij =>
          rcases ij with ⟨i, j⟩
          fin_cases i
          · exact congrFun hn0 j
          · exact congrFun hn1 j
          · exact congrFun hn2 j
        | inr k =>
          fin_cases k
          · change T ![root3 T s₀, root3 T s₁, root3 T s₂] 1 = f (.inr 0); rw [hT]; rfl
          · change T ![root3 T s₀, root3 T s₁, root3 T s₂] 2 = f (.inr 1); rw [hT]; rfl

/-- Exact bijection `Tree3 α l ≃ α × (Neg3 l → α)` sending `ω` to `(root3 T ω,
  neg3 T ω)`. -/
def rootNegEquiv {α : Type*} (T : Equiv.Perm (Fin 3 → α)) (l : ℕ) :
    Tree3 α l ≃ α × (Neg3 l → α) where
  toFun := fun t => (root3 T t, neg3 T t)
  invFun := rootNegInv T l
  left_inv := rootNegInv_left_inv T l
  right_inv := rootNegInv_right_inv T l

private lemma half_three_pow_succ (l : ℕ) :
    1 + (3 ^ l - 1) / 2 + (3 ^ l - 1) / 2 + (3 ^ l - 1) / 2 = (3 ^ (l + 1) - 1) / 2 := by
  have hodd : ∃ k : ℕ, 3 ^ l = 2 * k + 1 := by
    induction l with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨3 * k + 1, by rw [pow_succ', hk]; ring⟩
  obtain ⟨k, hk⟩ := hodd
  have hk1 : 3 ^ (l + 1) = 2 * (3 * k + 1) + 1 := by rw [pow_succ', hk]; ring
  rw [hk, hk1]
  omega

/-- Exact sum identity for `Tree3`: `root3 - (∑ leaves - ∑ neg3)` lies in `ballOn E ((3 ^ l -
1) / 2) ⊆ ballOn E (3 ^ l)`. -/
lemma root3_sum_error_sharp {G : Type*} [AddCommGroup G] [DecidableEq G]
    {R E : Finset G} (hEsym : -E = E)
    (T : Equiv.Perm (Fin 3 → ↥R))
    (hTerr : ∀ u : Fin 3 → ↥R, (∑ i, (u i).val) - (∑ i, (T u i).val) ∈ E) :
    ∀ (l : ℕ) (ω : Tree3 ↥R l),
      (root3 T ω).val - ((∑ j : Leaf3 l, (leafAt ω j).val) -
        (∑ j : Neg3 l, (neg3 T ω j).val)) ∈ ballOn E ((3 ^ l - 1) / 2) := by
  intro l
  induction l with
  | zero =>
    intro ω
    cases ω with
    | leaf x =>
      have hL : ∑ j : Leaf3 0, (leafAt (Tree3.leaf x) j).val = x.val := by
        change ∑ _j : Unit, x.val = x.val; simp
      have hN : ∑ j : Neg3 0, (neg3 T (Tree3.leaf x) j).val = 0 := by
        change ∑ j : Empty, _ = 0; simp
      rw [hL, hN, sub_zero, show (root3 T (Tree3.leaf x)).val = x.val from rfl, sub_self]
      exact zero_mem_ballOn E _
  | succ l ih =>
    intro ω
    cases ω with
    | node t₀ t₁ t₂ =>
      let x : Fin 3 → ↥R := ![root3 T t₀, root3 T t₁, root3 T t₂]
      let out := T x
      have hleaf : (∑ j : Leaf3 (l + 1), (leafAt (Tree3.node t₀ t₁ t₂) j).val) =
          (∑ j : Leaf3 l, (leafAt t₀ j).val) +
          (∑ j : Leaf3 l, (leafAt t₁ j).val) +
          (∑ j : Leaf3 l, (leafAt t₂ j).val) := by
        change (∑ p : Fin 3 × Leaf3 l, _) = _
        rw [Fintype.sum_prod_type, Fin.sum_univ_three]
        rfl
      have hneg : (∑ j : Neg3 (l + 1), (neg3 T (Tree3.node t₀ t₁ t₂) j).val) =
          (∑ j : Neg3 l, (neg3 T t₀ j).val) +
          (∑ j : Neg3 l, (neg3 T t₁ j).val) +
          (∑ j : Neg3 l, (neg3 T t₂ j).val) +
          (out 1).val + (out 2).val := by
        change (∑ p : (Fin 3 × Neg3 l) ⊕ Fin 2, _) = _
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
        dsimp only [neg3, out, x]
        abel
      have hstep : (out 0).val + (out 1).val + (out 2).val -
          ((x 0).val + (x 1).val + (x 2).val) ∈ E := by
        have hTerrSpec := hTerr x
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at hTerrSpec
        have hneg1 := hEsym ▸ Finset.neg_mem_neg hTerrSpec
        simpa [out, x, neg_sub] using hneg1
      have hdiff_eq : (root3 T (Tree3.node t₀ t₁ t₂)).val -
          ((∑ j : Leaf3 (l + 1), (leafAt (Tree3.node t₀ t₁ t₂) j).val) -
            (∑ j : Neg3 (l + 1), (neg3 T (Tree3.node t₀ t₁ t₂) j).val)) =
          ((out 0).val + (out 1).val + (out 2).val - ((x 0).val + (x 1).val + (x 2).val)) +
          ((root3 T t₀).val - ((∑ j, (leafAt t₀ j).val) - (∑ j, (neg3 T t₀ j).val))) +
          ((root3 T t₁).val - ((∑ j, (leafAt t₁ j).val) - (∑ j, (neg3 T t₁ j).val))) +
          ((root3 T t₂).val - ((∑ j, (leafAt t₂ j).val) - (∑ j, (neg3 T t₂ j).val))) := by
        rw [hleaf, hneg]
        change (out 0).val - _ = _
        have hx0 : x 0 = root3 T t₀ := rfl
        have hx1 : x 1 = root3 T t₁ := rfl
        have hx2 : x 2 = root3 T t₂ := rfl
        rw [hx0, hx1, hx2]
        abel
      rw [hdiff_eq]
      have hst : (out 0).val + (out 1).val + (out 2).val -
          ((x 0).val + (x 1).val + (x 2).val) ∈ ballOn E 1 := mem_ballOn_one hstep
      have hsum := add_mem_ballOn
        (add_mem_ballOn (add_mem_ballOn hst (ih t₀)) (ih t₁)) (ih t₂)
      rwa [half_three_pow_succ l] at hsum

lemma root3_sum_error {G : Type*} [AddCommGroup G] [DecidableEq G]
    {R E : Finset G} (hEsym : -E = E)
    (T : Equiv.Perm (Fin 3 → ↥R))
    (hTerr : ∀ u : Fin 3 → ↥R, (∑ i, (u i).val) - (∑ i, (T u i).val) ∈ E)
    (l : ℕ) (ω : Tree3 ↥R l) :
    (root3 T ω).val - ((∑ j : Leaf3 l, (leafAt ω j).val) -
      (∑ j : Neg3 l, (neg3 T ω j).val)) ∈ ballOn E (3 ^ l) :=
  ballOn_mono Subset.rfl ((Nat.div_le_self _ 2).trans (Nat.sub_le _ 1))
    (root3_sum_error_sharp hEsym T hTerr l ω)

end TreeDefs

section UniformMeasure

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exact uniform probability measure on `Tree3 α l`. -/
noncomputable def unif3 (α : Type*) [Fintype α] (l : ℕ) : Tree3 α l → ℝ :=
  fun _ => (Fintype.card (Tree3 α l) : ℝ)⁻¹

omit [DecidableEq α] in
lemma unif3_pos (hne : Nonempty α) (l : ℕ) (ω : Tree3 α l) :
    0 < unif3 α l ω := by
  unfold unif3
  rw [card_tree3]
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr hne
  positivity

omit [DecidableEq α] in
lemma unif3_sum (hne : Nonempty α) (l : ℕ) :
    ∑ ω : Tree3 α l, unif3 α l ω = 1 := by
  unfold unif3
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_tree3]
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr hne
  exact mul_inv_cancel₀ (by positivity)

/-- Uniform measure on any finite type `β`. -/
noncomputable def unifOn (β : Type*) [Fintype β] : β → ℝ :=
  fun _ => (Fintype.card β : ℝ)⁻¹

/-- For the uniform law every singleton has mass reciprocal to the alphabet size. -/
lemma fibreMass_unifOn_id {β : Type*} [Fintype β] [DecidableEq β] (x : β) :
    fibreMass (unifOn β) id x = (Fintype.card β : ℝ)⁻¹ := by
  unfold fibreMass fibreAt unifOn
  have hbox : Finset.univ.filter (fun u : β => id u = id x) = {x} := by ext u; simp
  rw [hbox, Finset.sum_singleton]

lemma unifOn_sum {β : Type*} [Fintype β] [Nonempty β] :
    ∑ x : β, unifOn β x = 1 := by
  unfold unifOn
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Exact root marginal of `unif3 α l` is uniform on `α`. -/
lemma fibreMass_unif3_root3 (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (l : ℕ) (ω : Tree3 α l) :
    fibreMass (unif3 α l) (root3 T) ω = (Fintype.card α : ℝ)⁻¹ := by
  let e := (rootNegEquiv T l).symm
  have hν : ∀ p : α × (Neg3 l → α),
      unif3 α l (e p) = unifOn α p.1 * unifOn (Neg3 l → α) p.2 := by
    intro p
    unfold unif3 unifOn
    rw [card_tree3, Fintype.card_fun, card_neg3, ← mul_inv, ← Nat.cast_mul, ← pow_succ']
    have hl_one : 1 ≤ 3 ^ l := Nat.one_le_pow l 3 (by decide)
    rw [show 3 ^ l - 1 + 1 = 3 ^ l by omega]
  have hl_one := fibreMass_equiv e (fun p => unifOn α p.1 * unifOn (Neg3 l → α) p.2)
    (unif3 α l) hν (root3 T) (rootNegEquiv T l ω)
  have heω : e (rootNegEquiv T l ω) = ω := (rootNegEquiv T l).symm_apply_apply ω
  have hcomp : root3 T ∘ e = fun p => id p.1 := by
    funext p
    have hp := (rootNegEquiv T l).apply_symm_apply p
    exact congrArg Prod.fst hp
  rw [heω, hcomp] at hl_one
  have : Nonempty α := hne
  have : Nonempty (Neg3 l → α) := ⟨fun _ => Classical.arbitrary α⟩
  rw [hl_one]
  change fibreMass (fun p : α × (Neg3 l → α) => unifOn α p.1 * unifOn (Neg3 l → α) p.2)
    (fun p => id p.1) ((rootNegEquiv T l ω).1, (rootNegEquiv T l ω).2) = _
  rw [fibreMass_prod_fst (unifOn α) (unifOn (Neg3 l → α)) unifOn_sum id, fibreMass_unifOn_id]

/-- Subset-masked leaf projection into `Leaf3 l → Option α`. -/
def leafSub {l : ℕ} (J : Finset (Leaf3 l)) (ω : Tree3 α l) : Leaf3 l → Option α :=
  fun j => if j ∈ J then some (leafAt ω j) else none

omit [Fintype α] [DecidableEq α] in
lemma leafSub_eq_iff {l : ℕ} (J : Finset (Leaf3 l)) (ω₁ ω₂ : Tree3 α l) :
    leafSub J ω₁ = leafSub J ω₂ ↔ ∀ j ∈ J, leafAt ω₁ j = leafAt ω₂ j := by
  constructor
  · intro h j hj
    have := congrFun h j
    simpa [leafSub, hj] using this
  · intro h
    funext j
    by_cases hj : j ∈ J
    · simp [leafSub, hj, h j hj]
    · simp [leafSub, hj]

/-- Exact leaf-subset marginal of `unif3 α l` is uniform of mass `|α| ^ (-|J|)`. -/
lemma fibreMass_unif3_leafSub (hne : Nonempty α) {l : ℕ}
    (J : Finset (Leaf3 l)) (ω : Tree3 α l) :
    fibreMass (unif3 α l) (leafSub J) ω = ((Fintype.card α : ℝ)⁻¹) ^ J.card := by
  let split : (Leaf3 l → α) ≃ (↥J → α) × (↥(Finset.univ \ J) → α) :=
    { toFun := fun f => (fun j => f j.val, fun j => f j.val)
      invFun := fun p j => if h : j ∈ J then p.1 ⟨j, h⟩ else p.2 ⟨j, by simp [h]⟩
      left_inv := fun f => by funext j; by_cases h : j ∈ J <;> simp [h]
      right_inv := fun p => by
        rcases p with ⟨f₁, f₂⟩
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · simp [j.prop]
        · have hj : j.val ∉ J := (Finset.mem_sdiff.mp j.prop).2
          simp [hj] }
  let e : (↥J → α) × (↥(Finset.univ \ J) → α) ≃ Tree3 α l :=
    split.symm.trans (tree3EquivFun l).symm
  have hν : ∀ p, unif3 α l (e p) =
      unifOn (↥J → α) p.1 * unifOn (↥(Finset.univ \ J) → α) p.2 := by
    intro p
    unfold unif3 unifOn
    rw [card_tree3, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      ← mul_inv, ← Nat.cast_mul, ← pow_add]
    have hsum : J.card + (Finset.univ \ J).card = 3 ^ l := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
      rw [Finset.card_univ, card_leaf3] at this; omega
    rw [hsum]
  let g : (↥J → α) → (Leaf3 l → Option α) :=
      fun f j => if h : j ∈ J then some (f ⟨j, h⟩) else none
  have hcomp : leafSub J ∘ e = fun p => g p.1 := by
    funext p j
    by_cases hj : j ∈ J
    · simp only [Function.comp, leafSub, leafAt, hj, ↓reduceIte, g, e, Equiv.trans_apply,
        Equiv.apply_symm_apply, split, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    · simp [Function.comp, leafSub, g, hj]
  have hginj : Function.Injective g := by
    intro f₁ f₂ h
    funext j
    have := congrFun h j.val
    simpa [g, j.prop] using this
  have : Nonempty α := hne
  have : Nonempty (↥(Finset.univ \ J) → α) := ⟨fun _ => Classical.arbitrary α⟩
  have hleft :=
      fibreMass_equiv e (fun p =>
        unifOn (↥J → α) p.1 * unifOn (↥(Finset.univ \ J) → α) p.2)
    (unif3 α l) hν (leafSub J) (e.symm ω)
  rw [e.apply_symm_apply, hcomp,
    fibreMass_prod_fst (unifOn (↥J → α)) (unifOn (↥(Finset.univ \ J) →
      α)) unifOn_sum g] at hleft
  rw [hleft]
  have hbox : fibreAt g (e.symm ω).1 = {(e.symm ω).1} := by
    ext f; simp [fibreAt, hginj.eq_iff]
  unfold fibreMass
  rw [hbox, Finset.sum_singleton, unifOn, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow,
    inv_pow]

omit [DecidableEq α] in
/-- Exact product factorization of `unif3 α (l + 1)` over the three subtrees `(t₀,
  t₁, t₂)`. -/
lemma fibreMass_unif3_children {β₀ β₁ β₂ :
    Type*} [DecidableEq β₀] [DecidableEq β₁] [DecidableEq β₂]
    {l : ℕ} (f₀ : Tree3 α l → β₀) (f₁ : Tree3 α l → β₁) (f₂ : Tree3 α l →
      β₂)
    (ω : Tree3 α (l + 1)) :
    fibreMass (unif3 α (l + 1))
      (fun u => (f₀ (child3 u 0), f₁ (child3 u 1), f₂ (child3 u 2))) ω =
      fibreMass (unif3 α l) f₀ (child3 ω 0) *
        (fibreMass (unif3 α l) f₁ (child3 ω 1) *
          fibreMass (unif3 α l) f₂ (child3 ω 2)) := by
  let e : Tree3 α l × (Tree3 α l × Tree3 α l) ≃ Tree3 α (l + 1) :=
    { toFun := fun p => .node p.1 p.2.1 p.2.2
      invFun := fun t => (child3 t 0, (child3 t 1, child3 t 2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun t => by cases t; rfl }
  have hν : ∀ p, unif3 α (l + 1) (e p) =
      unif3 α l p.1 * (unif3 α l p.2.1 * unif3 α l p.2.2) := by
    intro p
    unfold unif3
    rw [card_tree3, card_tree3, pow_succ', ← mul_inv, ← mul_inv, ← Nat.cast_mul,
      ← Nat.cast_mul, ← pow_add, ← pow_add]
    ring_nf
  have hwVol_equiv_left := fibreMass_equiv e (fun p => unif3 α l p.1 * (unif3 α l p.2.1 *
    unif3 α l p.2.2))
    (unif3 α (l + 1)) hν (fun u => (f₀ (child3 u 0), f₁ (child3 u 1), f₂ (child3 u 2)))
    (e.symm ω)
  rw [e.apply_symm_apply] at hwVol_equiv_left
  rw [hwVol_equiv_left]
  have hcomp : (fun u => (f₀ (child3 u 0), f₁ (child3 u 1), f₂ (child3 u 2))) ∘ e =
      fun p : Tree3 α l × (Tree3 α l × Tree3 α l) => (f₀ p.1, (f₁ p.2.1, f₂ p.2.2)) := by
    funext ⟨t₀, t₁, t₂⟩; rfl
  rw [hcomp,
    fibreMass_prod (unif3 α l)
      (fun q : Tree3 α l × Tree3 α l => unif3 α l q.1 * unif3 α l q.2)
      f₀ (fun q => (f₁ q.1, f₂ q.2)),
    fibreMass_prod (unif3 α l) (unif3 α l) f₁ f₂]
  rfl

/-- Exact marginal of `outTriple T` at height `l + 1`: `|α| ^ (-3)`. -/
lemma fibreMass_unif3_outTriple (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    {l : ℕ} (ω : Tree3 α (l + 1)) :
    fibreMass (unif3 α (l + 1)) (outTriple T) ω = ((Fintype.card α : ℝ)⁻¹) ^ 3 := by
  have hbox : fibreAt (outTriple T) ω =
      fibreAt (fun u => (root3 T (child3 u 0), root3 T (child3 u 1), root3 T (child3 u 2))) ω := by
    ext u
    simp only [mem_fibreAt, outTriple, Equiv.apply_eq_iff_eq, funext_iff, inTriple, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨hzero, hleft, hright⟩ i; fin_cases i <;> assumption
  unfold fibreMass
  rw [hbox]
  change fibreMass (unif3 α (l + 1))
    (fun u => (root3 T (child3 u 0), root3 T (child3 u 1), root3 T (child3 u 2))) ω = _
  rw [fibreMass_unif3_children (root3 T) (root3 T) (root3 T),
    fibreMass_unif3_root3 hne T l, fibreMass_unif3_root3 hne T l, fibreMass_unif3_root3 hne T l]
  ring

/-- Exact marginal of a single output `outTriple T · a` under `S₃`-equivariant `T`: `|α| ^
(-1)`. -/
lemma fibreMass_unif3_outAt (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    {l : ℕ} (a : Fin 3) (ω : Tree3 α (l + 1)) :
    fibreMass (unif3 α (l + 1)) (fun u => outTriple T u a) ω = (Fintype.card α : ℝ)⁻¹ := by
  let σ := shiftFin3 a
  have hν : ∀ u : Tree3 α (l + 1), unif3 α (l + 1) (permNode3 σ u) = unif3 α (l + 1) u :=
    fun _ => rfl
  have hwVol_equiv_left := fibreMass_equiv (permNode3 σ) (unif3 α (l + 1)) (unif3 α (l + 1)) hν
    (root3 T) ω
  have hcomp : (root3 T ∘ permNode3 σ : Tree3 α (l + 1) → α) = fun u => outTriple T u a := by
    funext u
    simp only [Function.comp, root3_eq_outTriple_zero, outTriple_permNode3 T hTeq,
      σ, shiftFin3_symm_zero]
  rw [hcomp] at hwVol_equiv_left
  rw [← hwVol_equiv_left, fibreMass_unif3_root3 hne T (l + 1)]

/-- Exact marginal of any two distinct outputs `(outTriple T · a, outTriple T · b)`: `|α| ^
(-2)`. -/
lemma fibreMass_unif3_outPair (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    {l : ℕ} {a b : Fin 3} (hab : a ≠ b) (ω : Tree3 α (l + 1)) :
    fibreMass (unif3 α (l + 1)) (fun u => (outTriple T u a, outTriple T u b)) ω =
      ((Fintype.card α : ℝ)⁻¹) ^ 2 := by
  let eChild : Tree3 α (l + 1) ≃ (Fin 3 → α) × (Fin 3 → Neg3 l → α) :=
    { toFun := fun t => (fun i => root3 T (child3 t i), fun i => neg3 T (child3 t i))
      invFun := fun p => .node
        ((rootNegEquiv T l).symm (p.1 0, p.2 0))
        ((rootNegEquiv T l).symm (p.1 1, p.2 1))
        ((rootNegEquiv T l).symm (p.1 2, p.2 2))
      left_inv := fun t => by
        cases t with
        | node t₀ t₁ t₂ =>
          change Tree3.node
            ((rootNegEquiv T l).symm (rootNegEquiv T l t₀))
            ((rootNegEquiv T l).symm (rootNegEquiv T l t₁))
            ((rootNegEquiv T l).symm (rootNegEquiv T l t₂)) = .node t₀ t₁ t₂
          simp [(rootNegEquiv T l).symm_apply_apply]
      right_inv := fun ⟨r, ns⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · fin_cases i <;> exact congrArg Prod.fst ((rootNegEquiv T l).apply_symm_apply _)
        · fin_cases i <;> exact congrArg Prod.snd ((rootNegEquiv T l).apply_symm_apply _) }
  let eOut : (Fin 3 → α) × (Fin 3 → Neg3 l → α) ≃ Tree3 α (l + 1) :=
    (Equiv.prodCongr T.symm (Equiv.refl _)).trans eChild.symm
  have hν : ∀ p, unif3 α (l + 1) (eOut p) =
      unifOn (Fin 3 → α) p.1 * unifOn (Fin 3 → Neg3 l → α) p.2 := by
    intro p
    unfold unif3 unifOn
    rw [card_tree3, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      card_neg3, ← mul_inv, ← Nat.cast_mul, ← pow_mul, ← pow_add, pow_succ']
    have hl_one : 1 ≤ 3 ^ l := Nat.one_le_pow l 3 (by decide)
    rw [show 3 + (3 ^ l - 1) * 3 = 3 * 3 ^ l by omega]
  have hcomp : (fun u => (outTriple T u a, outTriple T u b)) ∘ eOut =
      fun p => (p.1 a, p.1 b) := by
    funext ⟨out, ns⟩
    have hin : inTriple T (eOut (out, ns)) = T.symm out := by
      funext i
      change (eChild (eChild.symm (T.symm out, ns))).1 i = T.symm out i
      rw [eChild.apply_symm_apply]
    change (T (inTriple T (eOut (out, ns))) a, T (inTriple T (eOut (out, ns))) b) =
      (out a, out b)
    rw [hin, T.apply_symm_apply]
  have : Nonempty α := hne
  have : Nonempty (Fin 3 → Neg3 l → α) := ⟨fun _ _ => Classical.arbitrary α⟩
  have hl_one := fibreMass_equiv eOut
    (fun p => unifOn (Fin 3 → α) p.1 * unifOn (Fin 3 → Neg3 l → α) p.2)
    (unif3 α (l + 1)) hν (fun u => (outTriple T u a, outTriple T u b)) (eOut.symm ω)
  rw [eOut.apply_symm_apply, hcomp] at hl_one
  rw [hl_one]
  change fibreMass (fun p : (Fin 3 → α) × (Fin 3 → Neg3 l → α) =>
      unifOn (Fin 3 → α) p.1 * unifOn (Fin 3 → Neg3 l → α) p.2)
    (fun p => (p.1 a, p.1 b)) ((eOut.symm ω).1, (eOut.symm ω).2) = _
  rw [fibreMass_prod_fst (unifOn (Fin 3 → α)) (unifOn (Fin 3 → Neg3 l → α)) unifOn_sum
    (fun f : Fin 3 → α => (f a, f b))]
  -- Count `{f : Fin 3 → α | f a = g a ∧ f b = g b}` = `|α|`.
  let g := (eOut.symm ω).1
  unfold fibreMass fibreAt unifOn
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  have hcard : (Finset.univ.filter fun f : Fin 3 → α => (f a, f b) = (g a, g b)).card =
      Fintype.card α := by
    have ha_ne : ∀ a b : Fin 3, a ≠ b →
        -(a + b) ≠ a ∧ -(a + b) ≠ b ∧ ∀ i : Fin 3, i ≠ a → i ≠ b → i = -(a + b) :=
          by decide
    let c : Fin 3 := -(a + b)
    have hca : c ≠ a := (ha_ne a b hab).1
    have hcb : c ≠ b := (ha_ne a b hab).2.1
    let F := Finset.univ.filter fun f : Fin 3 → α => (f a, f b) = (g a, g b)
    let ec : ↥F ≃ α :=
      { toFun := fun f => f.val c
        invFun := fun x =>
          ⟨fun i => if i = a then g a else if i = b then g b else x,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hab.symm]⟩⟩
        left_inv := fun f => by
          apply Subtype.ext; funext i
          obtain ⟨ha, hb⟩ := Prod.mk.inj (Finset.mem_filter.mp f.prop).2
          by_cases hia : i = a
          · subst hia; simp [ha]
          · by_cases hib : i = b
            · subst hib; simp [hia, hb]
            · have hic : i = c := (ha_ne a b hab).2.2 i hia hib
              subst hic; simp [hia, hib]
        right_inv := fun x => by simp [hca, hcb] }
    rw [← Fintype.card_coe, Fintype.card_congr ec]
  rw [hcard, Nat.cast_pow]
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

end UniformMeasure

section NormalizedScore

variable {W α β : Type*} [Fintype W] [DecidableEq α] [DecidableEq β]

/-- Normalized pointwise surprisal `h_s(f; w) = surprisal ν f w / log s`. -/
noncomputable def hN (s : ℝ) (ν : W → ℝ) (f : W → α) (w : W) : ℝ :=
  surprisal ν f w / Real.log s

/-- Normalized pointwise mutual information `i_s(f; g; w) = pointwiseInfo ν f g w / log s`. -/
noncomputable def iN (s : ℝ) (ν : W → ℝ) (f : W → α) (g : W → β) (w : W) : ℝ :=
  pointwiseInfo ν f g w / Real.log s

lemma iN_eq_hN (s : ℝ) (ν : W → ℝ) (f : W → α) (g : W → β) (w : W) :
    iN s ν f g w = hN s ν f w + hN s ν g w - hN s ν (fun u => (f u, g u)) w := by
  unfold iN hN pointwiseInfo; ring

lemma iN_le_hN_fst (s : ℝ) (hs : 1 < s) (ν : W → ℝ) (hν : ∀ u, 0 < ν u)
    (f : W → α) (g : W → β) (w : W) :
    iN s ν f g w ≤ hN s ν f w := by
  rw [iN_eq_hN]
  have hlog : 0 < Real.log s := Real.log_pos hs
  have hle : surprisal ν g w ≤ surprisal ν (fun u => (f u, g u)) w :=
    surprisal_le_of_factor hν (fun _ _ h => (Prod.mk.inj h).2) w
  have hdiv : hN s ν g w ≤ hN s ν (fun u => (f u, g u)) w :=
    div_le_div_of_nonneg_right hle hlog.le
  linarith

/-- Normalized score `iN(u; X_J) - lam * |J|` for a tree coordinate `u` and leaf subset `J`. -/
noncomputable def scoreAt {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ}
    (s lam : ℝ) (u : Tree3 α l → α) (J : Finset (Leaf3 l)) (ω : Tree3 α l) : ℝ :=
  iN s (unif3 α l) u (leafSub J) ω - lam * (J.card : ℝ)

/-- Global maximum score `p_l(u; ω) = max_{J ⊆ Leaf3 l} (iN(u; X_J; ω) - lam * |J|)`. -/
noncomputable def pMaxAt {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ}
    (s lam : ℝ) (u : Tree3 α l → α) (ω : Tree3 α l) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun J : Finset (Leaf3 l) => scoreAt s lam u J ω)

lemma scoreAt_empty {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ}
    (hne : Nonempty α) (s lam : ℝ) (u : Tree3 α l → α) (ω : Tree3 α l) :
    scoreAt s lam u ∅ ω = 0 := by
  unfold scoreAt iN pointwiseInfo
  have hbox1 : fibreAt (leafSub (α := α) (l := l) ∅) ω = Finset.univ := by
    ext v; simp [fibreAt, leafSub_eq_iff]
  have hbox2 : fibreAt (fun v => (u v, leafSub (α := α) (l := l) ∅ v)) ω = fibreAt u ω := by
    ext v; simp [fibreAt, leafSub_eq_iff]
  have hvol1 : fibreMass (unif3 α l) (leafSub ∅) ω = 1 := by
    unfold fibreMass; rw [hbox1]; exact unif3_sum hne l
  have hvol2 : fibreMass (unif3 α l) (fun v => (u v, leafSub ∅ v)) ω
      = fibreMass (unif3 α l) u ω := by
    unfold fibreMass; rw [hbox2]
  simp [surprisal, hvol1, hvol2]

lemma pMaxAt_nonneg {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ}
    (hne : Nonempty α) (s lam : ℝ) (u : Tree3 α l → α) (ω : Tree3 α l) :
    0 ≤ pMaxAt s lam u ω := by
  rw [← scoreAt_empty hne s lam u ω]
  exact Finset.le_sup' (fun J : Finset (Leaf3 l) => scoreAt s lam u J ω) (Finset.mem_univ ∅)

lemma scoreAt_le_pMaxAt {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ}
    (s lam : ℝ) (u : Tree3 α l → α) (J : Finset (Leaf3 l)) (ω : Tree3 α l) :
    scoreAt s lam u J ω ≤ pMaxAt s lam u ω :=
  Finset.le_sup' (fun K : Finset (Leaf3 l) => scoreAt s lam u K ω) (Finset.mem_univ J)

lemma pMaxAt_le_two {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ}
    (hne : Nonempty α) (s lam : ℝ) (hs : 1 < s) (hlam : 0 ≤ lam)
    (hcard : (Fintype.card α : ℝ) ≤ s ^ 2)
    (u : Tree3 α l → α)
      (hu : ∀ ω, fibreMass (unif3 α l) u ω = (Fintype.card α : ℝ)⁻¹)
    (ω : Tree3 α l) :
    pMaxAt s lam u ω ≤ 2 := by
  unfold pMaxAt
  refine Finset.sup'_le _ _ fun J _ => ?_
  have hi : iN s (unif3 α l) u (leafSub J) ω ≤ hN s (unif3 α l) u ω :=
    iN_le_hN_fst s hs (unif3 α l) (unif3_pos hne l) u (leafSub J) ω
  have hlog : 0 < Real.log s := Real.log_pos hs
  have hh : hN s (unif3 α l) u ω ≤ 2 := by
    unfold hN surprisal
    rw [hu ω, Real.log_inv, neg_neg, div_le_iff₀ hlog]
    have hpos : (0 : ℝ) < (Fintype.card α : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
    have hlog' := Real.log_le_log hpos hcard
    rw [Real.log_pow] at hlog'
    push_cast at hlog'
    linarith
  have hpen : 0 ≤ lam * (J.card : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
  unfold scoreAt
  linarith

lemma maximizer_card_le_two {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ}
    (hne : Nonempty α) (s lam : ℝ) (hs : 1 < s) (hlam : 2 < 3 * lam)
    (hcard : (Fintype.card α : ℝ) ≤ s ^ 2)
    (u : Tree3 α l → α)
      (hu : ∀ ω, fibreMass (unif3 α l) u ω = (Fintype.card α : ℝ)⁻¹)
    (ω : Tree3 α l) (J : Finset (Leaf3 l))
    (hmax : scoreAt s lam u J ω = pMaxAt s lam u ω) :
    J.card ≤ 2 := by
  by_contra hgt
  have hge3 : (3 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast (show 3 ≤ J.card by omega)
  have hi : iN s (unif3 α l) u (leafSub J) ω ≤ 2 := by
    have hneSpec := iN_le_hN_fst s hs (unif3 α l) (unif3_pos hne l) u (leafSub J) ω
    have hlog : 0 < Real.log s := Real.log_pos hs
    have hhN_le : hN s (unif3 α l) u ω ≤ 2 := by
      unfold hN surprisal
      rw [hu ω, Real.log_inv, neg_neg, div_le_iff₀ hlog]
      have hpos : (0 : ℝ) < (Fintype.card α : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
      have hl := Real.log_le_log hpos hcard
      rw [Real.log_pow] at hl; push_cast at hl; linarith
    exact hneSpec.trans hhN_le
  have hnn : 0 ≤ pMaxAt s lam u ω := pMaxAt_nonneg hne s lam u ω
  unfold scoreAt at hmax
  nlinarith

/-- Exact global maximizer `exactMaxAt` of `scoreAt` (always has size `≤ 2`). -/
noncomputable def exactMaxAt {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ}
    (s lam : ℝ) (u : Tree3 α l → α) (ω : Tree3 α l) : Finset (Leaf3 l) :=
  Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun J : Finset (Leaf3 l) => scoreAt s lam u J ω))

lemma scoreAt_exactMaxAt {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ}
    (s lam : ℝ) (u : Tree3 α l → α) (ω : Tree3 α l) :
    scoreAt s lam u (exactMaxAt s lam u ω) ω = pMaxAt s lam u ω :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun J : Finset (Leaf3 l) => scoreAt s lam u J ω))).2.symm

end NormalizedScore

end TripleSums
