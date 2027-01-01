/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.InsertionBall
public import TripleSums.Surprisal

/-!
We count the possible tree shapes and determine a valid tree from its shape, root and negative
labels. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section Tree2Defs

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Alphabet of type `j : Bool`: `false ↦ W₁`, `true ↦ W₂`. -/
def binaryAlphabet (W₁ W₂ : Finset G) (j : Bool) : Finset G :=
  if j then W₂ else W₁

/-- Leaf index type of a height-`l` binary tree (`2^l` leaves). -/
def Leaf2 : ℕ → Type
  | 0 => Unit
  | l + 1 => Bool × Leaf2 l

/-- Negative-entry index type of a height-`l` binary tree (`2^l - 1` internal nodes). -/
def Neg2 : ℕ → Type
  | 0 => Empty
  | l + 1 => (Neg2 l ⊕ Neg2 l) ⊕ Unit

/-- Shape of a height-`l` binary tree: a `Fin k` label at each of the `2^l - 1` internal nodes.
-/
def Shape2 (k : ℕ) : ℕ → Type
  | 0 => Unit
  | l + 1 => Fin k × Shape2 k l × Shape2 k l

instance instFintypeLeaf2 : ∀ l, Fintype (Leaf2 l)
  | 0 => inferInstanceAs (Fintype Unit)
  | l + 1 => letI := instFintypeLeaf2 l; inferInstanceAs (Fintype (Bool × Leaf2 l))

instance instDecEqLeaf2 : ∀ l, DecidableEq (Leaf2 l)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | l + 1 => letI := instDecEqLeaf2 l; inferInstanceAs (DecidableEq (Bool × Leaf2 l))

instance instFintypeNeg2 : ∀ l, Fintype (Neg2 l)
  | 0 => inferInstanceAs (Fintype Empty)
  | l + 1 => letI := instFintypeNeg2 l; inferInstanceAs (Fintype ((Neg2 l ⊕ Neg2 l) ⊕ Unit))

instance instDecEqNeg2 : ∀ l, DecidableEq (Neg2 l)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | l + 1 => letI := instDecEqNeg2 l; inferInstanceAs (DecidableEq ((Neg2 l ⊕ Neg2 l) ⊕ Unit))

instance instFintypeShape2 (k : ℕ) : ∀ l, Fintype (Shape2 k l)
  | 0 => inferInstanceAs (Fintype Unit)
  | l + 1 =>
    letI := instFintypeShape2 k l
    inferInstanceAs (Fintype (Fin k × Shape2 k l × Shape2 k l))

instance instDecEqShape2 (k : ℕ) : ∀ l, DecidableEq (Shape2 k l)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | l + 1 =>
    letI := instDecEqShape2 k l
    inferInstanceAs (DecidableEq (Fin k × Shape2 k l × Shape2 k l))

lemma card_leaf2 : ∀ l, Fintype.card (Leaf2 l) = 2 ^ l
  | 0 => by change Fintype.card Unit = 1; exact Fintype.card_unit
  | l + 1 => by
    change Fintype.card (Bool × Leaf2 l) = 2 ^ (l + 1)
    rw [Fintype.card_prod, Fintype.card_bool, card_leaf2 l, pow_succ']

lemma card_neg2 : ∀ l, Fintype.card (Neg2 l) = 2 ^ l - 1
  | 0 => by change Fintype.card Empty = 0; exact Fintype.card_empty
  | l + 1 => by
    change Fintype.card ((Neg2 l ⊕ Neg2 l) ⊕ Unit) = 2 ^ (l + 1) - 1
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, card_neg2 l, pow_succ']
    have hl_one : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
    omega

lemma card_shape2 (k : ℕ) : ∀ l, Fintype.card (Shape2 k l) = k ^ (2 ^ l - 1)
  | 0 => by change Fintype.card Unit = k ^ 0; simp
  | l + 1 => by
    change Fintype.card (Fin k × Shape2 k l × Shape2 k l) = k ^ (2 ^ (l + 1) - 1)
    have hl_one : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
    have hl_eq : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_shape2 k l,
      ← pow_add, ← pow_succ', hl_eq]
    congr 1; omega

/-- Type (`false` for `W₁`, `true` for `W₂`) of leaf `idx : Leaf2 l` in a type-`j` tree. -/
def leafType2 : Bool → ∀ {l : ℕ}, Leaf2 l → Bool
  | j, 0, _ => j
  | _, _ + 1, (b, idx) => leafType2 b idx

/-- Type (`false` for `W₁`, `true` for `W₂`) of negative entry `idx : Neg2 l` in a type-`j`
tree. -/
def negType2 : Bool → ∀ {l : ℕ}, Neg2 l → Bool
  | _, 0, e => Empty.elim e
  | j, _ + 1, .inr () => !j
  | _, _ + 1, .inl (.inl idx) => negType2 false idx
  | _, _ + 1, .inl (.inr idx) => negType2 true idx

/-- Raw binary tree of height `l` and root type `j : Bool` with internal `Fin k` labels. -/
inductive RawTree2 (W₁ W₂ : Finset G) (k : ℕ) : Bool → ℕ → Type _
  | leaf {j : Bool} : ↥(binaryAlphabet W₁ W₂ j) → RawTree2 W₁ W₂ k j 0
  | node {j : Bool} {l : ℕ} : Fin k →
      RawTree2 W₁ W₂ k false l → RawTree2 W₁ W₂ k true l →
        RawTree2 W₁ W₂ k j (l + 1)

/-- Shape extraction from a `RawTree2`. -/
def shape2 {W₁ W₂ : Finset G} {k : ℕ} : ∀ {j l}, RawTree2 W₁ W₂ k j l → Shape2 k l
  | _, 0, .leaf _ => ()
  | _, _ + 1, .node i t₁ t₂ => (i, shape2 t₁, shape2 t₂)

omit [AddCommGroup G] [DecidableEq G] in
@[simp] lemma shape2_node {W₁ W₂ : Finset G} {k : ℕ} {j : Bool} {l : ℕ}
    (i : Fin k) (t₁ : RawTree2 W₁ W₂ k false l) (t₂ : RawTree2 W₁ W₂ k true l) :
    @Eq (Shape2 k (l + 1)) (shape2 (RawTree2.node (j := j) i t₁ t₂))
      (i, shape2 t₁, shape2 t₂) := rfl

lemma shape2_zero_eq {k : ℕ} (a b : Shape2 k 0) : a = b := by
  cases a; cases b; rfl

lemma shape2_succ_eq_iff {k l : ℕ} {i₁ i₂ : Fin k} {s₁ s₁' : Shape2 k l} {s₂ s₂' :
    Shape2 k l} :
    @Eq (Shape2 k (l + 1)) (i₁, s₁, s₂) (i₂, s₁', s₂') ↔
      i₁ = i₂ ∧ s₁ = s₁' ∧ s₂ = s₂' := by
  change (i₁, (s₁, s₂)) = (i₂, (s₁', s₂')) ↔ _
  simp [Prod.mk.injEq]

/-- Leaf lookup from a `RawTree2`. -/
def leafAt2 {W₁ W₂ : Finset G} {k : ℕ} :
    ∀ {j l}, RawTree2 W₁ W₂ k j l → (idx : Leaf2 l) →
      ↥(binaryAlphabet W₁ W₂ (leafType2 j idx))
  | _, 0, .leaf x, () => x
  | _, _ + 1, .node _ t₁ _, (false, idx) => leafAt2 t₁ idx
  | _, _ + 1, .node _ _ t₂, (true, idx) => leafAt2 t₂ idx

/-- Inverse reconstruction of a `RawTree2` from its shape and leaf map. -/
def rawTree2Inv {W₁ W₂ : Finset G} {k : ℕ} :
    ∀ (j : Bool) (l : ℕ),
      Shape2 k l × ((idx : Leaf2 l) → ↥(binaryAlphabet W₁ W₂ (leafType2 j idx))) →
      RawTree2 W₁ W₂ k j l
  | _, 0, p => .leaf (p.2 ())
  | _, l + 1, p =>
      .node p.1.1
        (rawTree2Inv false l (p.1.2.1, fun idx => p.2 (false, idx)))
        (rawTree2Inv true l (p.1.2.2, fun idx => p.2 (true, idx)))

omit [AddCommGroup G] [DecidableEq G] in
lemma rawTree2Inv_left {W₁ W₂ : Finset G} {k : ℕ} :
    ∀ {j : Bool} {l : ℕ} (t : RawTree2 W₁ W₂ k j l),
      rawTree2Inv j l (shape2 t, leafAt2 t) = t
  | _, 0, .leaf _ => rfl
  | _, _ + 1, .node i t₁ t₂ => by
      change RawTree2.node i (rawTree2Inv false _ (shape2 t₁, leafAt2 t₁))
        (rawTree2Inv true _ (shape2 t₂, leafAt2 t₂)) = RawTree2.node i t₁ t₂
      rw [rawTree2Inv_left t₁, rawTree2Inv_left t₂]

omit [AddCommGroup G] [DecidableEq G] in
lemma rawTree2Inv_right {W₁ W₂ : Finset G} {k : ℕ} :
    ∀ (j : Bool) (l : ℕ)
      (p : Shape2 k l × ((idx : Leaf2 l) → ↥(binaryAlphabet W₁ W₂ (leafType2 j idx)))),
      (shape2 (rawTree2Inv j l p), leafAt2 (rawTree2Inv j l p)) = p
  | _, 0, (u, f) => by
      cases u
      refine Prod.ext rfl (funext fun x => by cases x; rfl)
  | _, l + 1, ((i, s₁, s₂), f) => by
      have ih1 := rawTree2Inv_right false l (s₁, fun idx => f (false, idx))
      have ih2 := rawTree2Inv_right true l (s₂, fun idx => f (true, idx))
      have hs1 : shape2 (rawTree2Inv false l (s₁, fun idx => f (false, idx))) = s₁ :=
        congrArg Prod.fst ih1
      have hs2 : shape2 (rawTree2Inv true l (s₂, fun idx => f (true, idx))) = s₂ :=
        congrArg Prod.fst ih2
      have hl1 := congrArg Prod.snd ih1
      have hl2 := congrArg Prod.snd ih2
      refine Prod.ext ?_ ?_
      · change (i, shape2 _, shape2 _) = (i, s₁, s₂); rw [hs1, hs2]
      · funext ⟨b, idx⟩
        cases b
        · exact congrFun hl1 idx
        · exact congrFun hl2 idx

/-- Equivalence between a binary tree and its shape together with the leaf labels. -/
def rawTree2Equiv {W₁ W₂ : Finset G} {k : ℕ} (j : Bool) (l : ℕ) :
    RawTree2 W₁ W₂ k j l ≃
      Shape2 k l × ((idx : Leaf2 l) → ↥(binaryAlphabet W₁ W₂ (leafType2 j idx))) where
  toFun := fun t => (shape2 t, leafAt2 t)
  invFun := rawTree2Inv j l
  left_inv := rawTree2Inv_left
  right_inv := rawTree2Inv_right j l

instance instFintypeRawTree2 {W₁ W₂ : Finset G} {k : ℕ} (j : Bool) (l : ℕ) :
    Fintype (RawTree2 W₁ W₂ k j l) :=
  Fintype.ofEquiv _ (rawTree2Equiv j l).symm

instance instDecEqRawTree2 {W₁ W₂ : Finset G} {k : ℕ} :
    ∀ (j : Bool) (l : ℕ), DecidableEq (RawTree2 W₁ W₂ k j l)
  | _, 0 => fun a b => by
    cases a with | leaf x => cases b with | leaf y =>
    by_cases h : x = y
    · subst h; exact isTrue rfl
    · exact isFalse fun heq => h (by cases heq; rfl)
  | _, l + 1 =>
    letI := instDecEqRawTree2 (W₁ := W₁) (W₂ := W₂) (k := k) false l
    letI := instDecEqRawTree2 (W₁ := W₁) (W₂ := W₂) (k := k) true l
    fun a b => by
      cases a with | node i₁ a₁ a₂ => cases b with | node i₂ b₁ b₂ =>
      by_cases h : i₁ = i₂ ∧ a₁ = b₁ ∧ a₂ = b₂
      · obtain ⟨rfl, rfl, rfl⟩ := h; exact isTrue rfl
      · exact isFalse fun heq => h (by cases heq; exact ⟨rfl, rfl, rfl⟩)

omit [AddCommGroup G] [DecidableEq G] in
lemma rawTree2_ext_shape_leaves {W₁ W₂ : Finset G} {k : ℕ} {j : Bool} {l : ℕ}
    {t t' : RawTree2 W₁ W₂ k j l}
    (hs : shape2 t = shape2 t')
    (hl : ∀ idx : Leaf2 l, leafAt2 t idx = leafAt2 t' idx) : t = t' := by
  apply (rawTree2Equiv j l).injective
  exact Prod.ext hs (funext hl)

/-- Degree of `x ∈ binaryAlphabet W₁ W₂ j` in `E'' ⊆ W₁ ×ˢ W₂`. -/
def deg2 {W₁ W₂ : Finset G} (E'' : Finset (G × G)) (j : Bool)
    (x : ↥(binaryAlphabet W₁ W₂ j)) : ℕ :=
  (E''.filter fun e => (if j then e.2 else e.1) = x.val).card

/-- Endpoint marginal `μ_j(x) = deg_j(x) / |E''|`. -/
noncomputable def mu2 {W₁ W₂ : Finset G} (E'' : Finset (G × G)) (j : Bool)
    (x : ↥(binaryAlphabet W₁ W₂ j)) : ℝ :=
  (deg2 E'' j x : ℝ) / (E''.card : ℝ)

omit [AddCommGroup G] in
lemma sum_deg2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂) (j : Bool) :
    ∑ x : ↥(binaryAlphabet W₁ W₂ j), deg2 E'' j x = E''.card := by
  let proj (e : G × G) : G := if j then e.2 else e.1
  have hmaps : ∀ e ∈ E'', proj e ∈ binaryAlphabet W₁ W₂ j := fun e he => by
    have hmem := Finset.mem_product.mp (hEsub he)
    cases j <;> simp [proj, binaryAlphabet, hmem]
  have hcard := Finset.card_eq_sum_card_fiberwise (f := proj) hmaps
  rw [← Finset.sum_coe_sort (binaryAlphabet W₁ W₂ j)] at hcard
  exact hcard.symm

omit [AddCommGroup G] in
lemma sum_mu2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) (j : Bool) :
    ∑ x : ↥(binaryAlphabet W₁ W₂ j), mu2 E'' j x = 1 := by
  unfold mu2
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_deg2 hEsub j]
  exact div_self (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hEne).ne')

omit [AddCommGroup G] in
lemma deg2_le_other {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆ W₁ ×ˢ W₂)
    (j : Bool) (x : ↥(binaryAlphabet W₁ W₂ j)) :
    deg2 E'' j x ≤ (binaryAlphabet W₁ W₂ (!j)).card := by
  unfold deg2
  cases j
  · have hsub : (E''.filter fun e => e.1 = x.val).image Prod.snd ⊆ W₂ := by
      intro y hy; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_product.mp (hEsub (Finset.mem_filter.mp he).1)).2
    have hinj : Set.InjOn Prod.snd (E''.filter fun e => e.1 = x.val : Set (G × G)) := by
      intro e₁ he₁ e₂ he₂ hsnd
      have hfilter := (Finset.mem_filter.mp he₁).2
      have hfilter' := (Finset.mem_filter.mp he₂).2
      exact Prod.ext (hfilter.trans hfilter'.symm) hsnd
    simpa [binaryAlphabet, Finset.card_image_of_injOn hinj] using Finset.card_le_card hsub
  · have hsub : (E''.filter fun e => e.2 = x.val).image Prod.fst ⊆ W₁ := by
      intro y hy; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_product.mp (hEsub (Finset.mem_filter.mp he).1)).1
    have hinj : Set.InjOn Prod.fst (E''.filter fun e => e.2 = x.val : Set (G × G)) := by
      intro e₁ he₁ e₂ he₂ hfst
      have hfilter := (Finset.mem_filter.mp he₁).2
      have hfilter' := (Finset.mem_filter.mp he₂).2
      exact Prod.ext hfst (hfilter.trans hfilter'.symm)
    simpa [binaryAlphabet, Finset.card_image_of_injOn hinj] using Finset.card_le_card hsub

/-- Extract coordinate `j : Bool` of an edge `e ∈ E'' ⊆ W₁ ×ˢ W₂`. -/
def edgeCoord {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆ W₁ ×ˢ W₂)
    (j : Bool) (e : ↥E'') : ↥(binaryAlphabet W₁ W₂ j) :=
  match j with
  | false => ⟨e.val.1, (Finset.mem_product.mp (hEsub e.prop)).1⟩
  | true => ⟨e.val.2, (Finset.mem_product.mp (hEsub e.prop)).2⟩

/-- Root evaluation `root2` of a `RawTree2` using bijections `π : Fin k → Equiv.Perm ↥E''`. -/
def root2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆ W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') :
    ∀ {j : Bool} {l : ℕ}, RawTree2 W₁ W₂ k j l → ↥(binaryAlphabet W₁ W₂ j)
  | _, 0, .leaf x => x
  | j, _ + 1, .node i t₁ t₂ =>
      let x₁ := root2 hEsub π t₁
      let x₂ := root2 hEsub π t₂
      if h : (x₁.val, x₂.val) ∈ E'' then
        edgeCoord hEsub j (π i ⟨(x₁.val, x₂.val), h⟩)
      else
        match j with
        | false => x₁
        | true => x₂

/-- Negative-entry list `neg2` of a `RawTree2`. -/
def neg2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆ W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') :
    ∀ {j : Bool} {l : ℕ}, RawTree2 W₁ W₂ k j l → (idx : Neg2 l) →
      ↥(binaryAlphabet W₁ W₂ (negType2 j idx))
  | _, 0, .leaf _, e => Empty.elim e
  | j, _ + 1, .node i t₁ t₂, idx =>
      match idx with
      | .inl (.inl n₁) => neg2 hEsub π t₁ n₁
      | .inl (.inr n₂) => neg2 hEsub π t₂ n₂
      | .inr () =>
          let x₁ := root2 hEsub π t₁
          let x₂ := root2 hEsub π t₂
          if h : (x₁.val, x₂.val) ∈ E'' then
            edgeCoord hEsub (!j) (π i ⟨(x₁.val, x₂.val), h⟩)
          else
            match j with
            | false => x₂
            | true => x₁

omit [AddCommGroup G] in
lemma root2_node_of_mem {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') {j : Bool} {l : ℕ} (i : Fin k)
    (t₁ : RawTree2 W₁ W₂ k false l) (t₂ : RawTree2 W₁ W₂ k true l)
    (he : ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E'') :
    root2 hEsub π (RawTree2.node (j := j) i t₁ t₂) =
      edgeCoord hEsub j (π i ⟨((root2 hEsub π t₁).val, (root2 hEsub π t₂).val), he⟩) :=
        by
  change (if h : _ then _ else _) = _; rw [dite_eq_left he]

omit [AddCommGroup G] in
lemma neg2_node_inr_of_mem {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') {j : Bool} {l : ℕ} (i : Fin k)
    (t₁ : RawTree2 W₁ W₂ k false l) (t₂ : RawTree2 W₁ W₂ k true l)
    (he : ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E'') :
    neg2 hEsub π (RawTree2.node (j := j) i t₁ t₂)
        ((Sum.inr () : (Neg2 l ⊕ Neg2 l) ⊕ Unit) : Neg2 (l + 1)) =
      edgeCoord hEsub (!j) (π i ⟨((root2 hEsub π t₁).val, (root2 hEsub π t₂).val),
        he⟩) := by
  change (if h : _ then _ else _) = _
  exact dite_eq_left he

/-- Validity predicate on `RawTree2`: leaves have positive degree and every internal node's
child roots form an edge in `E''`. -/
def valid2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆ W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') :
    ∀ {j : Bool} {l : ℕ}, RawTree2 W₁ W₂ k j l → Prop
  | j, 0, .leaf x => 0 < deg2 E'' j x
  | _, _ + 1, .node _ t₁ t₂ =>
      valid2 hEsub π t₁ ∧ valid2 hEsub π t₂ ∧
      ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E''

/-- Recursive probability measure `prob2` on `RawTree2 W₁ W₂ k j l`. -/
noncomputable def prob2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') :
    ∀ {j : Bool} {l : ℕ}, RawTree2 W₁ W₂ k j l → ℝ
  | j, 0, .leaf x => mu2 E'' j x
  | _, _ + 1, .node _ t₁ t₂ =>
      if ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E'' then
        (k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
          (prob2 hEsub π t₁ / mu2 E'' false (root2 hEsub π t₁)) *
          (prob2 hEsub π t₂ / mu2 E'' true (root2 hEsub π t₂))
      else 0

omit [AddCommGroup G] in
lemma deg2_pos_of_mem {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    {x₁ : ↥(binaryAlphabet W₁ W₂ false)} {x₂ : ↥(binaryAlphabet W₁ W₂ true)}
    (he : (x₁.val, x₂.val) ∈ E'') :
    0 < deg2 E'' false x₁ ∧ 0 < deg2 E'' true x₂ :=
  ⟨Finset.card_pos.mpr ⟨(x₁.val, x₂.val), Finset.mem_filter.mpr ⟨he, rfl⟩⟩,
   Finset.card_pos.mpr ⟨(x₁.val, x₂.val), Finset.mem_filter.mpr ⟨he, rfl⟩⟩⟩

omit [AddCommGroup G] in
lemma prob2_nonneg {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆ W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') :
    ∀ {j : Bool} {l : ℕ} (t : RawTree2 W₁ W₂ k j l), 0 ≤ prob2 hEsub π t
  | j, 0, .leaf x => by simp only [prob2, mu2]; positivity
  | _, _ + 1, .node _ t₁ t₂ => by
      simp only [prob2]
      split_ifs
      · have hEsubSpec := prob2_nonneg hEsub π t₁
        have hEsubSpec' := prob2_nonneg hEsub π t₂
        have hm1 : 0 ≤ mu2 E'' false (root2 hEsub π t₁) := by unfold mu2; positivity
        have hm2 : 0 ≤ mu2 E'' true (root2 hEsub π t₂) := by unfold mu2; positivity
        positivity
      · exact le_rfl

omit [AddCommGroup G] in
lemma prob2_pos_iff_valid2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') :
    ∀ {j : Bool} {l : ℕ} (t : RawTree2 W₁ W₂ k j l),
      0 < prob2 hEsub π t ↔ valid2 hEsub π t
  | j, 0, .leaf x => by
      simp only [prob2, mu2, valid2]
      have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
      rw [div_pos_iff_of_pos_right hEpos, Nat.cast_pos]
  | _, _ + 1, .node _ t₁ t₂ => by
      simp only [prob2, valid2]
      by_cases he : ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E''
      · rw [ite_eq_left he]
        obtain ⟨hd1, hd2⟩ := deg2_pos_of_mem he
        have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm1 : 0 < mu2 E'' false (root2 hEsub π t₁) := div_pos (Nat.cast_pos.mpr hd1) hEpos
        have hm2 : 0 < mu2 E'' true (root2 hEsub π t₂) := div_pos (Nat.cast_pos.mpr hd2) hEpos
        have ih1 := prob2_pos_iff_valid2 hEne hEsub hk π t₁
        have ih2 := prob2_pos_iff_valid2 hEne hEsub hk π t₂
        constructor
        · intro hpos
          have hnn1 := prob2_nonneg hEsub π t₁
          have hnn2 := prob2_nonneg hEsub π t₂
          have hp1 : 0 < prob2 hEsub π t₁ := by
            by_contra hzero; have he0 : prob2 hEsub π t₁ = 0 :=
              le_antisymm (not_lt.mp hzero) hnn1
            rw [he0, zero_div, mul_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
          have hp2 : 0 < prob2 hEsub π t₂ := by
            by_contra hzero; have he0 : prob2 hEsub π t₂ = 0 :=
              le_antisymm (not_lt.mp hzero) hnn2
            rw [he0, zero_div, mul_zero] at hpos; exact lt_irrefl 0 hpos
          exact ⟨ih1.mp hp1, ih2.mp hp2, he⟩
        · rintro ⟨hv1, hv2, _⟩
          have hp1 := ih1.mpr hv1
          have hp2 := ih2.mpr hv2
          positivity
      · rw [ite_eq_right he]; simp [he]

omit [AddCommGroup G] in
/-- Exact shape-and-root stationarity: for every height `l`, type `j`, shape `σ`, and root
value `z`, `∑_{shape = σ, root = z} prob2 = k ^ (-(2^l - 1)) * mu2 E'' j z`. -/
theorem prob2_shape_root_sum {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') :
    ∀ (l : ℕ) (j : Bool) (σ : Shape2 k l) (z : ↥(binaryAlphabet W₁ W₂ j)),
      ∑ t ∈ Finset.univ.filter (fun t : RawTree2 W₁ W₂ k j l =>
        shape2 t = σ ∧ root2 hEsub π t = z),
        prob2 hEsub π t = ((k : ℝ)⁻¹) ^ (2 ^ l - 1) * mu2 E'' j z
  | 0, j, σ, z => by
      classical
      have hfilt : (Finset.univ.filter fun t : RawTree2 W₁ W₂ k j 0 =>
          shape2 t = σ ∧ root2 hEsub π t = z) = {RawTree2.leaf z} := by
        ext t; cases t with
        | leaf x =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            RawTree2.leaf.injEq, root2]
          exact ⟨fun h => h.2, fun h => ⟨shape2_zero_eq _ _, h⟩⟩
      rw [hfilt, Finset.sum_singleton, show 2 ^ 0 - 1 = 0 by decide, pow_zero, one_mul]; rfl
  | l + 1, j, σ, z => by
      classical
      rcases σ with ⟨i, σ₁, σ₂⟩
      let σ' : Shape2 k (l + 1) := (i, σ₁, σ₂)
      -- Reindex `node i' t₁ t₂` with `i' = i` over `(t₁, t₂)`.
      let eNode : (Fin k × RawTree2 W₁ W₂ k false l × RawTree2 W₁ W₂ k true l) ≃
          RawTree2 W₁ W₂ k j (l + 1) :=
        { toFun := fun p => .node p.1 p.2.1 p.2.2
          invFun := fun t => match t with | .node i' t₁ t₂ => (i', t₁, t₂)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun t => by cases t; rfl }
      rw [Finset.sum_filter, ← Equiv.sum_comp eNode, Fintype.sum_prod_type]
      -- Collapse the `Fin k` sum to `i' = i`.
      have hsum_i : ∀ i' : Fin k,
          (∑ p : RawTree2 W₁ W₂ k false l × RawTree2 W₁ W₂ k true l,
            if shape2 (RawTree2.node (j := j) i' p.1 p.2) = σ' ∧
              root2 hEsub π (RawTree2.node (j := j) i' p.1 p.2) = z
            then prob2 hEsub π (RawTree2.node (j := j) i' p.1 p.2) else 0) =
          if i' = i then
            ∑ p : RawTree2 W₁ W₂ k false l × RawTree2 W₁ W₂ k true l,
              if shape2 p.1 = σ₁ ∧ shape2 p.2 = σ₂ ∧
                ((root2 hEsub π p.1).val, (root2 hEsub π p.2).val) ∈ E'' ∧
                root2 hEsub π (RawTree2.node (j := j) i p.1 p.2) = z
              then prob2 hEsub π (RawTree2.node (j := j) i p.1 p.2) else 0
          else 0 := by
        intro i'
        by_cases hi : i' = i
        · subst hi; rw [ite_eq_left rfl]
          refine Finset.sum_congr rfl fun ⟨t₁, t₂⟩ _ => ?_
          have hsh : shape2 (RawTree2.node (j := j) i' t₁ t₂) = σ' ↔
              shape2 t₁ = σ₁ ∧ shape2 t₂ = σ₂ := by
            rw [shape2_node]; dsimp only [σ']; rw [shape2_succ_eq_iff]; simp
          by_cases he : ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E''
          · by_cases hfirstPair : shape2 t₁ = σ₁ ∧ shape2 t₂ = σ₂ ∧
                root2 hEsub π (RawTree2.node (j := j) i' t₁ t₂) = z
            · rw [ite_eq_left ⟨hsh.mpr ⟨hfirstPair.1, hfirstPair.2.1⟩, hfirstPair.2.2⟩,
                ite_eq_left ⟨hfirstPair.1, hfirstPair.2.1, he, hfirstPair.2.2⟩]
            · rw [ite_eq_right fun h => hfirstPair ⟨(hsh.mp h.1).1, (hsh.mp h.1).2, h.2⟩,
                ite_eq_right fun h => hfirstPair ⟨h.1, h.2.1, h.2.2.2⟩]
          · have hp0 : prob2 hEsub π (RawTree2.node (j := j) i' t₁ t₂) = 0 := by
              simp [prob2, he]
            rw [hp0]; split_ifs <;> rfl
        · rw [ite_eq_right hi]
          refine Finset.sum_eq_zero fun ⟨t₁, t₂⟩ _ => ite_eq_right fun h => ?_
          have hleft := h.1
          rw [shape2_node] at hleft; dsimp only [σ'] at hleft; rw [shape2_succ_eq_iff] at hleft
          exact hi hleft.1
      change ∑ i' : Fin k,
          (∑ p : RawTree2 W₁ W₂ k false l × RawTree2 W₁ W₂ k true l,
            if shape2 (RawTree2.node (j := j) i' p.1 p.2) = σ' ∧
              root2 hEsub π (RawTree2.node (j := j) i' p.1 p.2) = z
            then prob2 hEsub π (RawTree2.node (j := j) i' p.1 p.2) else 0) = _
      simp only [hsum_i, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_filter]
      -- Group surviving pairs `(t₁, t₂)` by edge `e = (root t₁, root t₂) ∈ E''` with
      -- `edgeCoord j (π i e) = z`.
      let S_z := (Finset.univ : Finset ↥E'').filter fun e => edgeCoord hEsub j (π i e) = z
      let F_pairs :=
          Finset.univ.filter fun p : RawTree2 W₁ W₂ k false l × RawTree2 W₁ W₂ k true l =>
        shape2 p.1 = σ₁ ∧ shape2 p.2 = σ₂ ∧
        ((root2 hEsub π p.1).val, (root2 hEsub π p.2).val) ∈ E'' ∧
        root2 hEsub π (RawTree2.node (j := j) i p.1 p.2) = z
      have hpart : ∑ p ∈ F_pairs, prob2 hEsub π (RawTree2.node (j := j) i p.1 p.2) =
          ∑ e ∈ S_z,
            ∑ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
              shape2 t₁ = σ₁ ∧ root2 hEsub π t₁ = edgeCoord hEsub false e),
            ∑ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
              shape2 t₂ = σ₂ ∧ root2 hEsub π t₂ = edgeCoord hEsub true e),
            (k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
              (prob2 hEsub π t₁ / mu2 E'' false (edgeCoord hEsub false e)) *
              (prob2 hEsub π t₂ / mu2 E'' true (edgeCoord hEsub true e)) := by
        -- Map via `Finset.sum_biUnion` over `e ∈ S_z`.
        let block (e : ↥E'') :=
          (Finset.univ.filter fun t₁ : RawTree2 W₁ W₂ k false l =>
            shape2 t₁ = σ₁ ∧ root2 hEsub π t₁ = edgeCoord hEsub false e) ×ˢ
          (Finset.univ.filter fun t₂ : RawTree2 W₁ W₂ k true l =>
            shape2 t₂ = σ₂ ∧ root2 hEsub π t₂ = edgeCoord hEsub true e)
        have hFeq : F_pairs = S_z.biUnion block := by
          ext ⟨t₁, t₂⟩
          simp only [F_pairs, S_z, block, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_product]
          constructor
          · rintro ⟨hs1, hs2, he, hr⟩
            refine ⟨⟨((root2 hEsub π t₁).val, (root2 hEsub π t₂).val), he⟩, ?_,
              ⟨hs1, ?_⟩, ⟨hs2, ?_⟩⟩
            · rwa [root2_node_of_mem hEsub π i t₁ t₂ he] at hr
            · apply Subtype.ext; rfl
            · apply Subtype.ext; rfl
          · rintro ⟨e, hez, ⟨hs1, hr1⟩, ⟨hs2, hr2⟩⟩
            have hpair : ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) = e.val :=
              Prod.ext (congrArg Subtype.val hr1) (congrArg Subtype.val hr2)
            have he_mem : ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E'' :=
                hpair ▸ e.prop
            refine ⟨hs1, hs2, he_mem, ?_⟩
            have hsub_eq :
                (⟨((root2 hEsub π t₁).val, (root2 hEsub π t₂).val), he_mem⟩ : ↥E'') =
                e :=
              Subtype.ext hpair
            rw [root2_node_of_mem hEsub π i t₁ t₂ he_mem, hsub_eq]
            exact hez
        have hdis : (S_z : Set ↥E'').PairwiseDisjoint block := by
          intro e₁ _ e₂ _ hne'
          refine disjoint_left.mpr fun ⟨t₁, t₂⟩ hleft hEneSpec => hne' ?_
          obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hleft
          obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hEneSpec
          have hr1 := (Finset.mem_filter.mp h1a).2.2
          have hr2 := (Finset.mem_filter.mp h1b).2.2
          have hr1' := (Finset.mem_filter.mp h2a).2.2
          have hr2' := (Finset.mem_filter.mp h2b).2.2
          apply Subtype.ext
          exact Prod.ext ((congrArg Subtype.val hr1).symm.trans (congrArg Subtype.val hr1'))
            ((congrArg Subtype.val hr2).symm.trans (congrArg Subtype.val hr2'))
        rw [hFeq, Finset.sum_biUnion hdis]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun t₁ ht₁ => Finset.sum_congr rfl fun t₂ ht₂ => ?_
        have hr1 : root2 hEsub π t₁ = edgeCoord hEsub false e := (Finset.mem_filter.mp ht₁).2.2
        have hr2 : root2 hEsub π t₂ = edgeCoord hEsub true e := (Finset.mem_filter.mp ht₂).2.2
        have he_mem : ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E'' := by
          have : ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) = e.val :=
            Prod.ext (congrArg Subtype.val hr1) (congrArg Subtype.val hr2)
          exact this ▸ e.prop
        have hnode : prob2 hEsub π (RawTree2.node (j := j) i t₁ t₂) =
            (k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
              (prob2 hEsub π t₁ / mu2 E'' false (root2 hEsub π t₁)) *
              (prob2 hEsub π t₂ / mu2 E'' true (root2 hEsub π t₂)) := by
          simp only [prob2, he_mem, ↓reduceIte]
        rw [hnode, hr1, hr2]
      rw [hpart]
      -- Apply IH to the `t₁` and `t₂` sums for each `e ∈ S_z`.
      have hterm : ∀ e ∈ S_z,
          (∑ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
              shape2 t₁ = σ₁ ∧ root2 hEsub π t₁ = edgeCoord hEsub false e),
            ∑ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
              shape2 t₂ = σ₂ ∧ root2 hEsub π t₂ = edgeCoord hEsub true e),
            (k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
              (prob2 hEsub π t₁ / mu2 E'' false (edgeCoord hEsub false e)) *
              (prob2 hEsub π t₂ / mu2 E'' true (edgeCoord hEsub true e))) =
          ((k : ℝ)⁻¹) ^ (2 ^ (l + 1) - 1) * (E''.card : ℝ)⁻¹ := by
        intro e _
        have hleft := prob2_shape_root_sum hEne hEsub hk π l false σ₁ (edgeCoord hEsub false e)
        have hEneSpec := prob2_shape_root_sum hEne hEsub hk π l true σ₂ (edgeCoord hEsub true e)
        have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
        have he_pair : ((edgeCoord hEsub false e).val, (edgeCoord hEsub true e).val) ∈ E'' :=
            e.prop
        obtain ⟨hd1, hd2⟩ := deg2_pos_of_mem he_pair
        have hm1 : mu2 E'' false (edgeCoord hEsub false e) ≠ 0 :=
          (div_pos (Nat.cast_pos.mpr hd1) hEpos).ne'
        have hm2 : mu2 E'' true (edgeCoord hEsub true e) ≠ 0 :=
          (div_pos (Nat.cast_pos.mpr hd2) hEpos).ne'
        have hfac : (∑ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
              shape2 t₁ = σ₁ ∧ root2 hEsub π t₁ = edgeCoord hEsub false e),
            ∑ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
              shape2 t₂ = σ₂ ∧ root2 hEsub π t₂ = edgeCoord hEsub true e),
            (k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
              (prob2 hEsub π t₁ / mu2 E'' false (edgeCoord hEsub false e)) *
              (prob2 hEsub π t₂ / mu2 E'' true (edgeCoord hEsub true e))) =
            (k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
              ((∑ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
                shape2 t₁ = σ₁ ∧
                  root2 hEsub π t₁ = edgeCoord hEsub false e), prob2 hEsub π t₁) /
                mu2 E'' false (edgeCoord hEsub false e)) *
              ((∑ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
                shape2 t₂ = σ₂ ∧
                  root2 hEsub π t₂ = edgeCoord hEsub true e), prob2 hEsub π t₂) /
                mu2 E'' true (edgeCoord hEsub true e)) := by
          symm
          rw [Finset.sum_div, Finset.sum_div]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hfac, hleft, hEneSpec, mul_div_cancel_right₀ _ hm1, mul_div_cancel_right₀ _ hm2]
        have hpow : (k : ℝ)⁻¹ *
            (((k : ℝ)⁻¹) ^ (2 ^ l - 1) * ((k : ℝ)⁻¹) ^ (2 ^ l - 1)) =
            ((k : ℝ)⁻¹) ^ (2 ^ (l + 1) - 1) := by
          rw [← pow_add, ← pow_succ']
          have hleft' : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
          have hhEne_right' : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
          congr 1; omega
        rw [← hpow]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      -- Since `π i` is a bijection on `↥E''`, `S_z.card = deg2 E'' j z`.
      have hSz_card : S_z.card = deg2 E'' j z := by
        have hbij : S_z.card = ((Finset.univ : Finset ↥E'').filter fun e =>
            edgeCoord hEsub j e = z).card := by
          refine Finset.card_bij (fun e _ => π i e) ?_ ?_ ?_
          · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp he).2⟩
          · intro _ _ _ _ h; exact (π i).injective h
          · intro e he
            refine ⟨(π i).symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              (π i).apply_symm_apply e⟩
            simpa using (Finset.mem_filter.mp he).2
        rw [hbij]
        unfold deg2
        refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
        · intro e he
          refine Finset.mem_filter.mpr ⟨e.prop, ?_⟩
          have h := congrArg Subtype.val (Finset.mem_filter.mp he).2
          cases j <;> simpa [edgeCoord] using h
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro e he
          obtain ⟨heE, hcoord⟩ := Finset.mem_filter.mp he
          refine ⟨⟨e, heE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          apply Subtype.ext
          cases j <;> simpa [edgeCoord] using hcoord
      rw [hSz_card]; unfold mu2; ring

/-- Exact conditional probability measure given shape `σ`: `prob2Cond σ t = k ^ (2^l - 1) *
prob2 t`. -/
noncomputable def prob2Cond {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') {j : Bool} {l : ℕ}
    (t : RawTree2 W₁ W₂ k j l) : ℝ :=
  (k : ℝ) ^ (2 ^ l - 1) * prob2 hEsub π t

omit [AddCommGroup G] in
lemma prob2Cond_root_sum {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    (l : ℕ) (j : Bool) (σ : Shape2 k l) (z : ↥(binaryAlphabet W₁ W₂ j)) :
    ∑ t ∈ Finset.univ.filter (fun t : RawTree2 W₁ W₂ k j l =>
      shape2 t = σ ∧ root2 hEsub π t = z),
      prob2Cond hEsub π t = mu2 E'' j z := by
  unfold prob2Cond
  rw [← Finset.mul_sum, prob2_shape_root_sum hEne hEsub hk π l j σ z]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hk0), one_mul]

omit [AddCommGroup G] in
lemma prob2Cond_shape_sum {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    (l : ℕ) (j : Bool) (σ : Shape2 k l) :
    ∑ t ∈ Finset.univ.filter (fun t : RawTree2 W₁ W₂ k j l => shape2 t = σ),
      prob2Cond hEsub π t = 1 := by
  have hmaps : ∀ t ∈ Finset.univ.filter (fun t : RawTree2 W₁ W₂ k j l => shape2 t = σ),
      root2 hEsub π t ∈ (Finset.univ : Finset ↥(binaryAlphabet W₁ W₂ j)) :=
        fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ z : ↥(binaryAlphabet W₁ W₂ j),
      ∑ t ∈ (Finset.univ.filter fun t : RawTree2 W₁ W₂ k j l => shape2 t = σ).filter
        (fun t => root2 hEsub π t = z), prob2Cond hEsub π t = mu2 E'' j z := by
    intro z
    rw [Finset.filter_filter]
    exact prob2Cond_root_sum hEne hEsub hk π l j σ z
  rw [Finset.sum_congr rfl fun z _ => hfib z, sum_mu2 hEne hEsub j]

/-- Exact sum identity for valid `RawTree2`: `root2 - (∑ leaves - ∑ neg2) ∈ ballOn E_init
(2^l)`. -/
lemma tree2_sum_error {W₁ W₂ E_init : Finset G} {E'' : Finset (G × G)}
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) (hEsym : -E_init = E_init)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'')
    (hπerr : ∀ (i : Fin k) (e : ↥E''),
      (e.val.1 + e.val.2) - ((π i e).val.1 + (π i e).val.2) ∈ E_init) :
    ∀ {j : Bool} {l : ℕ} (t : RawTree2 W₁ W₂ k j l), valid2 hEsub π t →
      (root2 hEsub π t).val -
        ((∑ idx : Leaf2 l,
          (leafAt2 t idx).val) - (∑ idx : Neg2 l, (neg2 hEsub π t idx).val)) ∈
        ballOn E_init (2 ^ l - 1)
  | _, 0, .leaf x, _ => by
      have hleaf : ∑ idx : Leaf2 0, (leafAt2 (RawTree2.leaf (k := k) x) idx).val = x.val := by
        change ∑ _u : Unit, x.val = x.val; simp
      have hneg : ∑ idx : Neg2 0, (neg2 hEsub π (RawTree2.leaf (k := k) x) idx).val = 0 := by
        change ∑ _e : Empty, _ = 0; simp
      rw [hleaf, hneg, sub_zero]
      change x.val - x.val ∈ ballOn E_init 0
      rw [sub_self]; exact zero_mem_ballOn E_init 0
  | j, l + 1, .node i t₁ t₂, hv => by
      obtain ⟨hv1, hv2, he⟩ := hv
      have ih1 := tree2_sum_error hEsub hEsym π hπerr t₁ hv1
      have ih2 := tree2_sum_error hEsub hEsym π hπerr t₂ hv2
      let e : ↥E'' := ⟨((root2 hEsub π t₁).val, (root2 hEsub π t₂).val), he⟩
      let out : ↥E'' := π i e
      have hstep : (out.val.1 + out.val.2) - (e.val.1 + e.val.2) ∈ E_init := by
        have hleft := hπerr i e
        have hneg1 := hEsym ▸ Finset.neg_mem_neg hleft
        simpa [out, neg_sub] using hneg1
      have hleaf : ∑ idx : Leaf2 (l + 1), (leafAt2 (RawTree2.node (j := j) i t₁ t₂) idx).val =
          (∑ idx : Leaf2 l,
            (leafAt2 t₁ idx).val) + (∑ idx : Leaf2 l, (leafAt2 t₂ idx).val) := by
        change ∑ p : Bool × Leaf2 l, _ = _
        rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        rfl
      have hneg : ∑ idx : Neg2 (l + 1),
          (neg2 hEsub π (RawTree2.node (j := j) i t₁ t₂) idx).val =
          (∑ idx : Neg2 l, (neg2 hEsub π t₁ idx).val) +
          (∑ idx : Neg2 l, (neg2 hEsub π t₂ idx).val) +
          (edgeCoord hEsub (!j) out).val := by
        change ∑ p : (Neg2 l ⊕ Neg2 l) ⊕ Unit, _ = _
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
        have hdef : (default : Unit) = () := rfl
        rw [hdef]
        have hlast := neg2_node_inr_of_mem hEsub π (j := j) i t₁ t₂ he
        exact congrArg (fun z : ↥(binaryAlphabet W₁ W₂ (!j)) =>
          (∑ x : Neg2 l, (neg2 hEsub π t₁ x).val) +
          (∑ x : Neg2 l, (neg2 hEsub π t₂ x).val) + z.val) hlast
      have hroot_sum : (root2 hEsub π (RawTree2.node (j := j) i t₁ t₂)).val +
          (edgeCoord hEsub (!j) out).val = out.val.1 + out.val.2 := by
        rw [root2_node_of_mem hEsub π i t₁ t₂ he]
        cases j
        · rfl
        · exact add_comm out.val.2 out.val.1
      have hdiff_eq : (root2 hEsub π (RawTree2.node (j := j) i t₁ t₂)).val -
          ((∑ idx : Leaf2 (l + 1), (leafAt2 (RawTree2.node (j := j) i t₁ t₂) idx).val) -
           (∑ idx : Neg2 (l + 1), (neg2 hEsub π (RawTree2.node (j := j) i t₁ t₂) idx).val)) =
          ((out.val.1 + out.val.2) - (e.val.1 + e.val.2)) +
          ((root2 hEsub π t₁).val -
            ((∑ idx : Leaf2 l,
              (leafAt2 t₁ idx).val) - (∑ idx : Neg2 l, (neg2 hEsub π t₁ idx).val))) +
          ((root2 hEsub π t₂).val -
            ((∑ idx : Leaf2 l,
              (leafAt2 t₂ idx).val) - (∑ idx : Neg2 l, (neg2 hEsub π t₂ idx).val))) := by
        rw [hleaf, hneg]
        have hzero : (root2 hEsub π (RawTree2.node (j := j) i t₁ t₂)).val +
            (edgeCoord hEsub (!j) out).val - (out.val.1 + out.val.2) = 0 :=
          sub_eq_zero.mpr hroot_sum
        change _ = _
        dsimp only [e]
        rw [← sub_eq_zero, ← hzero]; abel
      rw [hdiff_eq]
      have hsum := add_mem_ballOn (add_mem_ballOn (mem_ballOn_one hstep) ih1) ih2
      have hleft : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
      have hrad : 1 + (2 ^ l - 1) + (2 ^ l - 1) = 2 ^ (l + 1) - 1 := by rw [pow_succ']; omega
      rwa [hrad] at hsum

omit [AddCommGroup G] in
/-- Valid trees of fixed shape `σ` are uniquely determined by `(root2, neg2)`. -/
lemma valid2_inj_of_shape_root_neg {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') :
    ∀ {j : Bool} {l : ℕ} {t t' : RawTree2 W₁ W₂ k j l},
      valid2 hEsub π t → valid2 hEsub π t' →
      shape2 t = shape2 t' → root2 hEsub π t = root2 hEsub π t' →
      (∀ idx : Neg2 l, neg2 hEsub π t idx = neg2 hEsub π t' idx) → t = t'
  | _, 0, .leaf x, .leaf y, _, _, _, hr, _ => by cases hr; rfl
  | j, _ + 1, .node i₁ a₁ a₂, .node i₂ b₁ b₂, hva, hvb, hs, hr, hn => by
      obtain ⟨hva1, hva2, hea⟩ := hva
      obtain ⟨hvb1, hvb2, heb⟩ := hvb
      rw [shape2_node, shape2_node, shape2_succ_eq_iff] at hs
      obtain ⟨hi, hs1, hs2⟩ := hs
      subst hi
      have hneg_top := hn ((Sum.inr () : (Neg2 _ ⊕ Neg2 _) ⊕ Unit) : Neg2 (_ + 1))
      have hout_eq : π i₁ ⟨((root2 hEsub π a₁).val, (root2 hEsub π a₂).val), hea⟩ =
          π i₁ ⟨((root2 hEsub π b₁).val, (root2 hEsub π b₂).val), heb⟩ := by
        rw [root2_node_of_mem hEsub π i₁ a₁ a₂ hea,
          root2_node_of_mem hEsub π i₁ b₁ b₂ heb] at hr
        rw [neg2_node_inr_of_mem hEsub π i₁ a₁ a₂ hea,
          neg2_node_inr_of_mem hEsub π i₁ b₁ b₂ heb] at hneg_top
        apply Subtype.ext
        cases j
        · exact Prod.ext (congrArg Subtype.val hr) (congrArg Subtype.val hneg_top)
        · exact Prod.ext (congrArg Subtype.val hneg_top) (congrArg Subtype.val hr)
      have hin_eq := (π i₁).injective hout_eq
      have hr1 : root2 hEsub π a₁ = root2 hEsub π b₁ :=
        Subtype.ext (congrArg (Prod.fst ∘ Subtype.val) hin_eq)
      have hr2 : root2 hEsub π a₂ = root2 hEsub π b₂ :=
        Subtype.ext (congrArg (Prod.snd ∘ Subtype.val) hin_eq)
      have ha1 := valid2_inj_of_shape_root_neg hEsub π hva1 hvb1 hs1 hr1 fun n =>
          hn (.inl (.inl n))
      have ha2 := valid2_inj_of_shape_root_neg hEsub π hva2 hvb2 hs2 hr2 fun n =>
          hn (.inl (.inr n))
      rw [ha1, ha2]

end Tree2Defs

end TripleSums
