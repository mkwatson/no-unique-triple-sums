/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.ConditionalLaw

/-!
We describe the probability law of a pair of leaves conditional on the top level of a binary
tree. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section

variable {G : Type*} [DecidableEq G]

/-- Union bound for a nonnegative sum over `s₁ ∪ s₂`. -/
lemma sum_union_le_nonneg {β : Type*} [DecidableEq β]
    {s₁ s₂ : Finset β} {ν : β → ℝ} (hν : ∀ x, 0 ≤ ν x) :
    ∑ x ∈ s₁ ∪ s₂, ν x ≤ (∑ x ∈ s₁, ν x) + ∑ x ∈ s₂, ν x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := ν)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, ν x := Finset.sum_nonneg fun x _ => hν x
  linarith

/-- Finite union bound for nonnegative sums over a `biUnion`. -/
lemma sum_biUnion_le_nonneg {ι β : Type*} [DecidableEq β]
    {I : Finset ι} {f : ι → Finset β} {ν : β → ℝ} (hν : ∀ x, 0 ≤ ν x) :
    ∑ x ∈ I.biUnion f, ν x ≤ ∑ i ∈ I, ∑ x ∈ f i, ν x := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_nonneg hν).trans (add_le_add le_rfl ih)

/-- Embed a leaf subset of child `b : Bool` into `Leaf2 (l + 1)`. -/
def embedLeaf2 {l : ℕ} (b : Bool) (S : Finset (Leaf2 l)) : Finset (Leaf2 (l + 1)) :=
  Finset.image (β := Leaf2 (l + 1)) (fun idx : Leaf2 l => (b, idx)) S

/-- Restrict a leaf subset of `Leaf2 (l + 1)` to child `b : Bool`. -/
noncomputable def restrictLeaf2 {l : ℕ} (b : Bool) (J : Finset (Leaf2 (l + 1))) :
    Finset (Leaf2 l) :=
  open scoped Classical in
  Finset.univ.filter fun idx : Leaf2 l => ((b, idx) : Leaf2 (l + 1)) ∈ J

lemma mem_embedLeaf2 {l : ℕ} (b : Bool) (S : Finset (Leaf2 l)) (x : Leaf2 (l + 1)) :
    x ∈ embedLeaf2 b S ↔ x.1 = b ∧ x.2 ∈ S := by
  rcases x with ⟨i, j⟩
  change (i, j) ∈ S.image (fun idx : Leaf2 l => (b, idx)) ↔ i = b ∧ j ∈ S
  rw [Finset.mem_image]
  constructor
  · rintro ⟨idx, hidx, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, hidx⟩
  · rintro ⟨rfl, hj⟩; exact ⟨j, hj, rfl⟩

lemma mem_restrictLeaf2 {l : ℕ} (b : Bool) (J : Finset (Leaf2 (l + 1))) (idx : Leaf2 l) :
    idx ∈ restrictLeaf2 b J ↔ ((b, idx) : Leaf2 (l + 1)) ∈ J := by
  classical
  unfold restrictLeaf2; simp

lemma card_embedLeaf2 {l : ℕ} (b : Bool) (S : Finset (Leaf2 l)) :
    (embedLeaf2 b S).card = S.card :=
  Finset.card_image_of_injective S fun _ _ h => (Prod.mk.inj h).2

lemma disjoint_embedLeaf2 {l : ℕ} (S₁ S₂ : Finset (Leaf2 l)) :
    Disjoint (embedLeaf2 false S₁) (embedLeaf2 true S₂) :=
  disjoint_left.mpr fun x hzero hleft => by
    have ha := (mem_embedLeaf2 false S₁ x).mp hzero |>.1
    have hb := (mem_embedLeaf2 true S₂ x).mp hleft |>.1
    rw [ha] at hb; exact absurd hb (by decide)

lemma eq_embedLeaf2_union_restrictLeaf2 {l : ℕ} (J : Finset (Leaf2 (l + 1))) :
    J = embedLeaf2 false (restrictLeaf2 false J) ∪ embedLeaf2 true (restrictLeaf2 true J) := by
  ext x
  simp only [Finset.mem_union, mem_embedLeaf2, mem_restrictLeaf2]
  cases h : x.1
  · have hx : ((false, x.2) : Leaf2 (l + 1)) = x := Prod.ext h.symm rfl
    simp only [hx, Bool.false_eq_true, true_and, false_and, or_false]
    exact Iff.rfl
  · have hx : ((true, x.2) : Leaf2 (l + 1)) = x := Prod.ext h.symm rfl
    simp only [hx, Bool.true_eq_false, true_and, false_and, false_or]
    exact Iff.rfl

lemma card_restrictLeaf2_sum {l : ℕ} (J : Finset (Leaf2 (l + 1))) :
    (restrictLeaf2 false J).card + (restrictLeaf2 true J).card = J.card := by
  conv_rhs => rw [eq_embedLeaf2_union_restrictLeaf2 J]
  rw [Finset.card_union_of_disjoint (disjoint_embedLeaf2 _ _),
    card_embedLeaf2, card_embedLeaf2]

lemma restrictLeaf2_embed_union {l : ℕ} (b : Bool) (S₀ S₁ : Finset (Leaf2 l)) :
    restrictLeaf2 b (embedLeaf2 false S₀ ∪ embedLeaf2 true S₁) = if b then S₁ else S₀ :=
      by
  ext idx
  rw [mem_restrictLeaf2]
  let x : Leaf2 (l + 1) := (b, idx)
  change x ∈ embedLeaf2 false S₀ ∪ embedLeaf2 true S₁ ↔ _
  rw [Finset.mem_union, mem_embedLeaf2, mem_embedLeaf2]
  cases b <;> simp [x]

lemma restrictLeaf2_union {l : ℕ} (b : Bool) (J₁ J₂ : Finset (Leaf2 (l + 1))) :
    restrictLeaf2 b (J₁ ∪ J₂) = restrictLeaf2 b J₁ ∪ restrictLeaf2 b J₂ := by
  ext idx
  rw [mem_restrictLeaf2]
  let x : Leaf2 (l + 1) := (b, idx)
  change x ∈ J₁ ∪ J₂ ↔ idx ∈ restrictLeaf2 b J₁ ∪ restrictLeaf2 b J₂
  rw [Finset.mem_union (s := J₁), Finset.mem_union (s := restrictLeaf2 b J₁)]
  exact Iff.or (mem_restrictLeaf2 b J₁ idx).symm (mem_restrictLeaf2 b J₂ idx).symm

/-- Leaf restriction of a `RawTree2` to `J ⊆ Leaf2 l`. -/
def leafSub2 {W₁ W₂ : Finset G} {k : ℕ} {j : Bool} {l : ℕ}
    (J : Finset (Leaf2 l)) (t : RawTree2 W₁ W₂ k j l) :
    (idx : ↥J) → ↥(binaryAlphabet W₁ W₂ (leafType2 j idx.val)) :=
  fun idx => leafAt2 t idx.val

omit [DecidableEq G] in
lemma leafSub2_eq_iff {W₁ W₂ : Finset G} {k : ℕ} {j : Bool} {l : ℕ}
    (J : Finset (Leaf2 l)) (t₁ t₂ : RawTree2 W₁ W₂ k j l) :
    leafSub2 J t₁ = leafSub2 J t₂ ↔ ∀ idx ∈ J, leafAt2 t₁ idx = leafAt2 t₂ idx := by
  constructor
  · intro h idx hidx; exact congrFun h ⟨idx, hidx⟩
  · intro h; funext ⟨idx, hidx⟩; exact h idx hidx

omit [DecidableEq G] in
/-- Product of the leaf alphabet sizes in terms of the root and negative slots. -/
lemma prod_card_leaf2_eq_root_neg2 (W₁ W₂ : Finset G) :
    ∀ (l : ℕ) (j : Bool),
      ∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 j idx)).card : ℝ) =
        ((binaryAlphabet W₁ W₂ j).card : ℝ) *
        ∏ idx : Neg2 l, ((binaryAlphabet W₁ W₂ (negType2 j idx)).card : ℝ)
  | 0, j => by
    change (∏ _u : Unit, ((binaryAlphabet W₁ W₂ j).card : ℝ)) =
      ((binaryAlphabet W₁ W₂ j).card : ℝ) * (∏ e : Empty, _)
    simp
  | l + 1, j => by
    have ih0 := prod_card_leaf2_eq_root_neg2 W₁ W₂ l false
    have ih1 := prod_card_leaf2_eq_root_neg2 W₁ W₂ l true
    have hlhs : ∏ idx : Leaf2 (l + 1), ((binaryAlphabet W₁ W₂ (leafType2 j idx)).card : ℝ) =
        (∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) *
        (∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 true idx)).card : ℝ)) := by
      change ∏ p : Bool × Leaf2 l, _ = _
      rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]; rfl
    have hrhs : ∏ idx : Neg2 (l + 1), ((binaryAlphabet W₁ W₂ (negType2 j idx)).card : ℝ) =
        (∏ idx : Neg2 l, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)) *
        (∏ idx : Neg2 l, ((binaryAlphabet W₁ W₂ (negType2 true idx)).card : ℝ)) *
        ((binaryAlphabet W₁ W₂ (!j)).card : ℝ) := by
      change ∏ p : (Neg2 l ⊕ Neg2 l) ⊕ Unit, _ = _
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
      have hdef : (default : Unit) = () := rfl
      rw [hdef]; rfl
    have hpair : ((binaryAlphabet W₁ W₂ false).card : ℝ) *
        ((binaryAlphabet W₁ W₂ true).card : ℝ) =
        ((binaryAlphabet W₁ W₂ j).card : ℝ) *
          ((binaryAlphabet W₁ W₂ (!j)).card : ℝ) := by
      cases j <;> simp [mul_comm]
    rw [hlhs, hrhs, ih0, ih1]
    calc (((binaryAlphabet W₁ W₂ false).card : ℝ) *
            ∏ idx : Neg2 l, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)) *
          (((binaryAlphabet W₁ W₂ true).card : ℝ) *
            ∏ idx : Neg2 l, ((binaryAlphabet W₁ W₂ (negType2 true idx)).card : ℝ))
        = (((binaryAlphabet W₁ W₂ false).card : ℝ) *
          ((binaryAlphabet W₁ W₂ true).card : ℝ)) *
          ((∏ idx : Neg2 l, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)) *
           (∏ idx : Neg2 l,
             ((binaryAlphabet W₁ W₂ (negType2 true idx)).card : ℝ))) := by ring
      _ = (((binaryAlphabet W₁ W₂ j).card : ℝ) *
        ((binaryAlphabet W₁ W₂ (!j)).card : ℝ)) * _ := by
          rw [hpair]
      _ = _ := by ring

end

section TopSpace

variable {G : Type*} [DecidableEq G]

/-- Valid trees of fixed type `j`, height `l`, and shape `σ`. -/
noncomputable def ValidTree2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (j : Bool) (l : ℕ) (σ : Shape2 k l) :
    Finset (RawTree2 W₁ W₂ k j l) :=
  open scoped Classical in
  Finset.univ.filter fun t => shape2 t = σ ∧ valid2 hEsub π t

lemma mem_validTree2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} {hEsub : E'' ⊆ W₁ ×ˢ W₂}
    {k : ℕ} {π : Fin k → Equiv.Perm ↥E''} {j : Bool} {l : ℕ} {σ : Shape2 k l}
    {t : RawTree2 W₁ W₂ k j l} :
    t ∈ ValidTree2 hEsub π j l σ ↔ shape2 t = σ ∧ valid2 hEsub π t := by
  classical
  unfold ValidTree2; rw [Finset.mem_filter]; simp

/-- Strictly positive probability law `nuTree` on `ValidTree2`. -/
noncomputable def nuTree {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (j : Bool) (l : ℕ) (σ : Shape2 k l)
    (t : ↥(ValidTree2 hEsub π j l σ)) : ℝ :=
  prob2Cond hEsub π t.val

lemma nuTree_pos {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    (j : Bool) (l : ℕ) (σ : Shape2 k l) (t : ↥(ValidTree2 hEsub π j l σ)) :
    0 < nuTree hEsub π j l σ t := by
  classical
  have hv : valid2 hEsub π t.val := (Finset.mem_filter.mp t.prop).2.2
  have hp : 0 < prob2 hEsub π t.val := (prob2_pos_iff_valid2 hEne hEsub hk π t.val).mpr hv
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (pow_pos hkpos _) hp

lemma nuTree_sum {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    (j : Bool) (l : ℕ) (σ : Shape2 k l) :
    ∑ t : ↥(ValidTree2 hEsub π j l σ), nuTree hEsub π j l σ t = 1 := by
  classical
  unfold nuTree
  rw [Finset.univ_eq_attach, Finset.sum_attach (ValidTree2 hEsub π j l σ) (prob2Cond hEsub π)]
  rw [← prob2Cond_shape_sum hEne hEsub hk π l j σ]
  refine Finset.sum_subset (fun t ht => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩) ?_
  intro t ht hnot
  have hs : shape2 t = σ := (Finset.mem_filter.mp ht).2
  have hnv : ¬ valid2 hEsub π t := fun hv =>
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hv⟩)
  have hp0 : prob2 hEsub π t = 0 := by
    have hnn := prob2_nonneg hEsub π t
    by_contra hne0
    exact hnv ((prob2_pos_iff_valid2 hEne hEsub hk π t).mp (lt_of_le_of_ne hnn (Ne.symm hne0)))
  simp [prob2Cond, hp0]

/-- Valid pairs `(t₁, t₂)` of fixed subtree shapes `(σ₁, σ₂)` whose roots form an edge in
`E''`. -/
noncomputable def ValidPair2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (l : ℕ) (σ₁ σ₂ : Shape2 k l) :
    Finset (RawTree2 W₁ W₂ k false l × RawTree2 W₁ W₂ k true l) :=
  open scoped Classical in
  Finset.univ.filter fun p =>
    shape2 p.1 = σ₁ ∧ shape2 p.2 = σ₂ ∧ valid2 hEsub π p.1 ∧ valid2 hEsub π p.2 ∧
    ((root2 hEsub π p.1).val, (root2 hEsub π p.2).val) ∈ E''

lemma mem_validPair2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} {hEsub : E'' ⊆ W₁ ×ˢ W₂}
    {k : ℕ} {π : Fin k → Equiv.Perm ↥E''} {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    {p : RawTree2 W₁ W₂ k false l × RawTree2 W₁ W₂ k true l} :
    p ∈ ValidPair2 hEsub π l σ₁ σ₂ ↔
      shape2 p.1 = σ₁ ∧ shape2 p.2 = σ₂ ∧ valid2 hEsub π p.1 ∧ valid2 hEsub π p.2 ∧
      ((root2 hEsub π p.1).val, (root2 hEsub π p.2).val) ∈ E'' := by
  classical
  unfold ValidPair2; rw [Finset.mem_filter]; simp

/-- Top-level probability law `nuTop` on `ValidPair2`. -/
noncomputable def nuTop {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (l : ℕ) (σ₁ σ₂ : Shape2 k l)
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : ℝ :=
  (E''.card : ℝ)⁻¹ *
    (prob2Cond hEsub π p.val.1 / mu2 E'' false (root2 hEsub π p.val.1)) *
    (prob2Cond hEsub π p.val.2 / mu2 E'' true (root2 hEsub π p.val.2))

/-- Exact bijection between `ValidPair2 l σ₁ σ₂` and `ValidTree2 j (l +
  1) (i, σ₁, σ₂)`. -/
noncomputable def pairToNode {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (l : ℕ) (σ₁ σ₂ : Shape2 k l)
    (i : Fin k) (j : Bool) :
    ↥(ValidPair2 hEsub π l σ₁ σ₂) ≃ ↥(ValidTree2 hEsub π j (l + 1) (i, σ₁,
      σ₂)) :=
  { toFun := fun p =>
      ⟨.node i p.val.1 p.val.2, by
        obtain ⟨hs1, hs2, hv1, hv2, he⟩ := mem_validPair2.mp p.prop
        refine mem_validTree2.mpr ⟨?_, ⟨hv1, hv2, he⟩⟩
        rw [shape2_node, shape2_succ_eq_iff]; exact ⟨rfl, hs1, hs2⟩⟩
    invFun := fun t =>
      match ht : t.val with
      | .node i' t₁ t₂ =>
        ⟨(t₁, t₂), by
          have hmem := mem_validTree2.mp t.prop
          rw [ht] at hmem
          obtain ⟨hs, hv1, hv2, he⟩ := hmem
          rw [shape2_node, shape2_succ_eq_iff] at hs
          exact mem_validPair2.mpr ⟨hs.2.1, hs.2.2, hv1, hv2, he⟩⟩
    left_inv := fun ⟨⟨t₁, t₂⟩, _⟩ => rfl
    right_inv := fun ⟨t, ht⟩ => by
      cases t with
      | node i' t₁ t₂ =>
        have hs := (mem_validTree2.mp ht).1
        rw [shape2_node, shape2_succ_eq_iff] at hs
        obtain ⟨rfl, _, _⟩ := hs
        rfl }

lemma nuTop_eq_nuTree {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') (l : ℕ) (σ₁ σ₂ : Shape2 k l)
    (i : Fin k) (j : Bool) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    nuTop hEsub π l σ₁ σ₂ p =
      nuTree hEsub π j (l + 1) (i, σ₁, σ₂) (pairToNode hEsub π l σ₁ σ₂ i j p) := by
  classical
  have he : ((root2 hEsub π p.val.1).val, (root2 hEsub π p.val.2).val) ∈ E'' :=
    (Finset.mem_filter.mp p.prop).2.2.2.2.2
  change nuTop hEsub π l σ₁ σ₂ p =
    prob2Cond hEsub π (RawTree2.node (j := j) i p.val.1 p.val.2)
  have hnode : prob2 hEsub π (RawTree2.node (j := j) i p.val.1 p.val.2) =
      (k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
        (prob2 hEsub π p.val.1 / mu2 E'' false (root2 hEsub π p.val.1)) *
        (prob2 hEsub π p.val.2 / mu2 E'' true (root2 hEsub π p.val.2)) := by
    simp only [prob2, he, ↓reduceIte]
  dsimp only [nuTop, prob2Cond]
  rw [hnode]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl_one : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
  have hpow : (k : ℝ) ^ (2 ^ (l + 1) - 1) * (k : ℝ)⁻¹ =
      (k : ℝ) ^ (2 ^ l - 1) * (k : ℝ) ^ (2 ^ l - 1) := by
    rw [← pow_add, show 2 ^ (l + 1) - 1 = (2 ^ l - 1 + (2 ^ l - 1)) + 1 by
      rw [pow_succ']; omega, pow_succ, mul_inv_cancel_right₀ hk0]
  calc (E''.card : ℝ)⁻¹ *
        ((k : ℝ) ^ (2 ^ l - 1) *
          prob2 hEsub π p.val.1 / mu2 E'' false (root2 hEsub π p.val.1)) *
        ((k : ℝ) ^ (2 ^ l - 1) * prob2 hEsub π p.val.2 / mu2 E'' true (root2 hEsub π p.val.2))
      = ((k : ℝ) ^ (2 ^ l - 1) * (k : ℝ) ^ (2 ^ l - 1)) * (E''.card : ℝ)⁻¹ *
        (prob2 hEsub π p.val.1 / mu2 E'' false (root2 hEsub π p.val.1)) *
        (prob2 hEsub π p.val.2 / mu2 E'' true (root2 hEsub π p.val.2)) := by ring
    _ = ((k : ℝ) ^ (2 ^ (l + 1) - 1) * (k : ℝ)⁻¹) * (E''.card : ℝ)⁻¹ * _ * _ := by
        rw [← hpow]
    _ = _ := by ring

lemma nuTop_pos {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    (l : ℕ) (σ₁ σ₂ : Shape2 k l) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    0 < nuTop hEsub π l σ₁ σ₂ p := by
  let i₀ : Fin k := ⟨0, by omega⟩
  rw [nuTop_eq_nuTree hEsub hk π l σ₁ σ₂ i₀ false p]
  exact nuTree_pos hEne hEsub hk π false (l + 1) (i₀, σ₁, σ₂) _

lemma nuTop_sum {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    (l : ℕ) (σ₁ σ₂ : Shape2 k l) :
    ∑ p : ↥(ValidPair2 hEsub π l σ₁ σ₂), nuTop hEsub π l σ₁ σ₂ p = 1 := by
  let i₀ : Fin k := ⟨0, by omega⟩
  simp_rw [nuTop_eq_nuTree hEsub hk π l σ₁ σ₂ i₀ false]
  rw [Equiv.sum_comp (pairToNode hEsub π l σ₁ σ₂ i₀ false)]
  exact nuTree_sum hEne hEsub hk π false (l + 1) (i₀, σ₁, σ₂)

/-- Projection of a `ValidPair2` onto its left valid tree. -/
noncomputable def fstValid {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : ↥(ValidTree2 hEsub π false l σ₁) := by
  classical
  have h := (Finset.mem_filter.mp p.prop).2
  exact ⟨p.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.2.1⟩⟩

/-- Projection of a `ValidPair2` onto its right valid tree. -/
noncomputable def sndValid {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : ↥(ValidTree2 hEsub π true l σ₂) := by
  classical
  have h := (Finset.mem_filter.mp p.prop).2
  exact ⟨p.val.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2.2.1⟩⟩

/-- Input edge `(root t₁, root t₂) ∈ E''` of a `ValidPair2`. -/
noncomputable def inPairTop {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : ↥E'' := by
  classical
  exact ⟨((root2 hEsub π p.val.1).val, (root2 hEsub π p.val.2).val),
    (Finset.mem_filter.mp p.prop).2.2.2.2.2⟩

/-- Output edge `π i (inPairTop p) ∈ E''`. -/
noncomputable def outPairTop {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (i : Fin k) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : ↥E'' :=
  π i (inPairTop hEsub π p)

/-- Coordinate `b : Bool` of `outPairTop i p` (`false` = `W₁`, `true` = `W₂`). -/
noncomputable def outAtTop {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (b : Bool) (i : Fin k) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
      ↥(binaryAlphabet W₁ W₂ b) :=
  edgeCoord hEsub b (outPairTop hEsub π i p)

/-- Leaf restriction on `ValidPair2` (independent of the top `i : Fin k` and root type `j`). -/
def leafPair2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} {hEsub : E'' ⊆ W₁ ×ˢ W₂}
    {k : ℕ} {π : Fin k → Equiv.Perm ↥E''} {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (J : Finset (Leaf2 (l + 1))) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    (idx : ↥J) → ↥(binaryAlphabet W₁ W₂ (leafType2 false idx.val)) :=
  fun idx => match idx.val with
    | (false, idx₁) => leafAt2 p.val.1 idx₁
    | (true, idx₂) => leafAt2 p.val.2 idx₂

lemma outAtTop_eq_root2_pairToNode {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (π : Fin k → Equiv.Perm ↥E'')
    {l : ℕ} {σ₁ σ₂ : Shape2 k l} (b : Bool) (i : Fin k)
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    outAtTop hEsub π b i p = root2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i b p).val := by
  classical
  have he : ((root2 hEsub π p.val.1).val, (root2 hEsub π p.val.2).val) ∈ E'' :=
    (Finset.mem_filter.mp p.prop).2.2.2.2.2
  rw [outAtTop, outPairTop, inPairTop]
  change edgeCoord hEsub b (π i ⟨((root2 hEsub π p.val.1).val, (root2 hEsub π p.val.2).val),
    he⟩) =
    root2 hEsub π (RawTree2.node (j := b) i p.val.1 p.val.2)
  exact (root2_node_of_mem hEsub π i p.val.1 p.val.2 he).symm

lemma leafPair2_eq_iff {W₁ W₂ : Finset G} {E'' : Finset (G × G)} {hEsub : E'' ⊆
    W₁ ×ˢ W₂}
    {k : ℕ} {π : Fin k → Equiv.Perm ↥E''} {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (J : Finset (Leaf2 (l + 1))) (p q : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    leafPair2 J p = leafPair2 J q ↔
      leafSub2 (restrictLeaf2 false J) p.val.1 = leafSub2 (restrictLeaf2 false J) q.val.1 ∧
      leafSub2 (restrictLeaf2 true J) p.val.2 = leafSub2 (restrictLeaf2 true J) q.val.2 := by
  rw [leafSub2_eq_iff, leafSub2_eq_iff]
  constructor
  · intro h
    refine ⟨fun idx hidx => ?_, fun idx hidx => ?_⟩
    · have heval := congrFun h ⟨(false, idx), (mem_restrictLeaf2 false J idx).mp hidx⟩
      exact heval
    · have heval' := congrFun h ⟨(true, idx), (mem_restrictLeaf2 true J idx).mp hidx⟩
      exact heval'
  · rintro ⟨heval, heval'⟩
    funext ⟨idx, hidx⟩
    rcases idx with ⟨b, idx'⟩
    cases b
    · exact heval idx' ((mem_restrictLeaf2 false J idx').mpr hidx)
    · exact heval' idx' ((mem_restrictLeaf2 true J idx').mpr hidx)

/-- Exact volume equivalence between `ValidPair2` and `ValidTree2 (l + 1)` via `pairToNode`. -/
lemma fibreMass_top_eq_fibreMass_node {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    {l : ℕ} {σ₁ σ₂ : Shape2 k l} (i : Fin k) (j : Bool)
    {β : Type*} [DecidableEq β] (f : ↥(ValidTree2 hEsub π j (l + 1) (i, σ₁, σ₂)) → β)
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    fibreMass (nuTop hEsub π l σ₁ σ₂)
      (fun q => f (pairToNode hEsub π l σ₁ σ₂ i j q)) p =
      fibreMass (nuTree hEsub π j (l + 1) (i, σ₁,
        σ₂)) f (pairToNode hEsub π l σ₁ σ₂ i j p) := by
  exact (fibreMass_equiv (pairToNode hEsub π l σ₁ σ₂ i j) (nuTop hEsub π l σ₁ σ₂)
    (nuTree hEsub π j (l + 1) (i, σ₁, σ₂))
    (fun q => (nuTop_eq_nuTree hEsub hk π l σ₁ σ₂ i j q).symm) f p).symm

/-- Exact conditional independence of `(fstValid p, sndValid p)` given `inPairTop p` under
`nuTop`. -/
lemma fibreMass_top_cond_indep {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (π : Fin k → Equiv.Perm ↥E'')
    {l : ℕ} {σ₁ σ₂ : Shape2 k l} {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : ↥(ValidTree2 hEsub π false l σ₁) → β)
    (g : ↥(ValidTree2 hEsub π true l σ₂) → γ)
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    fibreMass (nuTop hEsub π l σ₁ σ₂)
      (fun q => (inPairTop hEsub π q, f (fstValid hEsub π q), g (sndValid hEsub π q))) p =
    (E''.card : ℝ)⁻¹ *
      (fibreMass (nuTree hEsub π false l σ₁)
        (fun t₁ => (root2 hEsub π t₁.val, f t₁)) (fstValid hEsub π p) /
        mu2 E'' false (root2 hEsub π p.val.1)) *
      (fibreMass (nuTree hEsub π true l σ₂)
        (fun t₂ => (root2 hEsub π t₂.val, g t₂)) (sndValid hEsub π p) /
        mu2 E'' true (root2 hEsub π p.val.2)) := by
  classical
  let B₁ := fibreAt (fun t₁ : ↥(ValidTree2 hEsub π false l σ₁) =>
    (root2 hEsub π t₁.val, f t₁)) (fstValid hEsub π p)
  let B₂ := fibreAt (fun t₂ : ↥(ValidTree2 hEsub π true l σ₂) =>
    (root2 hEsub π t₂.val, g t₂)) (sndValid hEsub π p)
  let B_top := fibreAt (fun q : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
    (inPairTop hEsub π q, f (fstValid hEsub π q), g (sndValid hEsub π q))) p
  have he_p : ((root2 hEsub π p.val.1).val, (root2 hEsub π p.val.2).val) ∈ E'' :=
    (Finset.mem_filter.mp p.prop).2.2.2.2.2
  have hbij : ∑ q ∈ B_top, nuTop hEsub π l σ₁ σ₂ q =
      ∑ r ∈ B₁ ×ˢ B₂,
        (E''.card : ℝ)⁻¹ *
          (nuTree hEsub π false l σ₁ r.1 / mu2 E'' false (root2 hEsub π p.val.1)) *
          (nuTree hEsub π true l σ₂ r.2 / mu2 E'' true (root2 hEsub π p.val.2)) := by
    refine Finset.sum_bij
      (fun q _ => (fstValid hEsub π q, sndValid hEsub π q)) ?_ ?_ ?_ ?_
    · intro q hq
      have hbox := (mem_fibreAt (fun q : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
        (inPairTop hEsub π q, f (fstValid hEsub π q), g (sndValid hEsub π q))) p q).mp hq
      obtain ⟨hin, hfg⟩ := Prod.mk.inj hbox
      obtain ⟨hf, hg⟩ := Prod.mk.inj hfg
      have hr1 : root2 hEsub π q.val.1 = root2 hEsub π p.val.1 :=
        Subtype.ext (congrArg (Prod.fst ∘ Subtype.val) hin)
      have hr2 : root2 hEsub π q.val.2 = root2 hEsub π p.val.2 :=
        Subtype.ext (congrArg (Prod.snd ∘ Subtype.val) hin)
      exact Finset.mem_product.mpr
        ⟨(mem_fibreAt ..).mpr (Prod.ext hr1 hf), (mem_fibreAt ..).mpr (Prod.ext hr2 hg)⟩
    · intro q₁ _ q₂ _ h
      obtain ⟨hmem_fibreAt_left, hmem_fibreAt_right⟩ := Prod.mk.inj h
      exact Subtype.ext (Prod.ext (congrArg Subtype.val hmem_fibreAt_left) (congrArg
        Subtype.val hmem_fibreAt_right))
    · intro ⟨t₁, t₂⟩ hr
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp hr
      have hmem_fibreAt_left := (mem_fibreAt (fun t₁ : ↥(ValidTree2 hEsub π false l σ₁) =>
        (root2 hEsub π t₁.val, f t₁)) (fstValid hEsub π p) t₁).mp ht1
      have hmem_fibreAt_right := (mem_fibreAt (fun t₂ : ↥(ValidTree2 hEsub π true l σ₂) =>
        (root2 hEsub π t₂.val, g t₂)) (sndValid hEsub π p) t₂).mp ht2
      obtain ⟨hr1, hf⟩ := Prod.mk.inj hmem_fibreAt_left
      obtain ⟨hr2, hg⟩ := Prod.mk.inj hmem_fibreAt_right
      have hmem1 := (Finset.mem_filter.mp t₁.prop).2
      have hmem2 := (Finset.mem_filter.mp t₂.prop).2
      have he : ((root2 hEsub π t₁.val).val, (root2 hEsub π t₂.val).val) ∈ E'' := by
        rw [hr1, hr2]; exact he_p
      let q : ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
        ⟨(t₁.val, t₂.val),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem1.1, hmem2.1, hmem1.2, hmem2.2, he⟩⟩
      have hfq : fstValid hEsub π q = t₁ := Subtype.ext rfl
      have hsq : sndValid hEsub π q = t₂ := Subtype.ext rfl
      refine ⟨q, (mem_fibreAt ..).mpr ?_, Prod.ext hfq hsq⟩
      refine Prod.ext (Subtype.ext (Prod.ext (congrArg Subtype.val hr1)
        (congrArg Subtype.val hr2))) (Prod.ext ?_ ?_)
      · rw [hfq]; exact hf
      · rw [hsq]; exact hg
    · intro q hq
      have hbox := (mem_fibreAt (fun q : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
        (inPairTop hEsub π q, f (fstValid hEsub π q), g (sndValid hEsub π q))) p q).mp hq
      have hin := (Prod.mk.inj hbox).1
      have hr1 : root2 hEsub π q.val.1 = root2 hEsub π p.val.1 :=
        Subtype.ext (congrArg (Prod.fst ∘ Subtype.val) hin)
      have hr2 : root2 hEsub π q.val.2 = root2 hEsub π p.val.2 :=
        Subtype.ext (congrArg (Prod.snd ∘ Subtype.val) hin)
      dsimp only [nuTop, nuTree, fstValid, sndValid]
      rw [hr1, hr2]
  change ∑ q ∈ B_top, nuTop hEsub π l σ₁ σ₂ q = _
  rw [hbij, Finset.sum_product]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  rfl

/-- Exact marginal of `fstValid` under `nuTop` equals `nuTree false l σ₁`. -/
lemma fibreMass_top_fst {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    {l : ℕ} {σ₁ σ₂ : Shape2 k l} {β : Type*} [DecidableEq β]
    (f : ↥(ValidTree2 hEsub π false l σ₁) → β)
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    fibreMass (nuTop hEsub π l σ₁ σ₂) (fun q => f (fstValid hEsub π q)) p =
      fibreMass (nuTree hEsub π false l σ₁) f (fstValid hEsub π p) := by
  classical
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  let B_top := fibreAt (fun q : ↥(ValidPair2 hEsub π l σ₁ σ₂) => f (fstValid hEsub π q)) p
  let B₁ := fibreAt f (fstValid hEsub π p)
  have hmaps : ∀ q ∈ B_top, fstValid hEsub π q ∈ B₁ := fun q hq =>
    (mem_fibreAt f (fstValid hEsub π p) (fstValid hEsub π q)).mpr
      ((mem_fibreAt (fun q : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
        f (fstValid hEsub π q)) p q).mp hq)
  change ∑ q ∈ B_top, nuTop hEsub π l σ₁ σ₂ q =
    ∑ t₁ ∈ B₁, nuTree hEsub π false l σ₁ t₁
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
  have hfib_sum : ∑ q ∈ B_top.filter (fun q => fstValid hEsub π q = t₁),
      nuTop hEsub π l σ₁ σ₂ q = nuTree hEsub π false l σ₁ t₁ := by
    let N₁ := (Finset.univ : Finset ↥(binaryAlphabet W₁ W₂ true)).filter fun y =>
      ((root2 hEsub π t₁.val).val, y.val) ∈ E''
    have hm2 : ∀ q ∈ B_top.filter (fun q => fstValid hEsub π q = t₁),
        root2 hEsub π q.val.2 ∈ N₁ := fun q hq => by
      have heq := (Finset.mem_filter.mp hq).2
      have he := (Finset.mem_filter.mp q.prop).2.2.2.2.2
      have hq_eq : q.val.1 = t₁.val := congrArg Subtype.val heq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_eq ▸ he⟩
    rw [← Finset.sum_fiberwise_of_maps_to hm2]
    have hinner : ∀ y ∈ N₁,
        ∑ q ∈ (B_top.filter (fun q => fstValid hEsub π q = t₁)).filter
          (fun q => root2 hEsub π q.val.2 = y), nuTop hEsub π l σ₁ σ₂ q =
        (E''.card : ℝ)⁻¹ *
          (nuTree hEsub π false l σ₁ t₁ / mu2 E'' false (root2 hEsub π t₁.val)) := by
      intro y hy
      have hey : ((root2 hEsub π t₁.val).val, y.val) ∈ E'' := (Finset.mem_filter.mp hy).2
      have hm2_pos : 0 < mu2 E'' true y :=
        div_pos (Nat.cast_pos.mpr (deg2_pos_of_mem hey).2) hEpos
      have hbij : ∑ q ∈ (B_top.filter (fun q => fstValid hEsub π q = t₁)).filter
            (fun q => root2 hEsub π q.val.2 = y), nuTop hEsub π l σ₁ σ₂ q =
          ∑ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
            shape2 t₂ = σ₂ ∧ root2 hEsub π t₂ = y),
            ((E''.card : ℝ)⁻¹ *
              (nuTree hEsub π false l σ₁ t₁ / mu2 E'' false (root2 hEsub π t₁.val)) /
              mu2 E'' true y) * prob2Cond hEsub π t₂ := by
        have hbij' : ∑ q ∈ (B_top.filter (fun q => fstValid hEsub π q = t₁)).filter
              (fun q => root2 hEsub π q.val.2 = y), nuTop hEsub π l σ₁ σ₂ q =
            ∑ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
              shape2 t₂ = σ₂ ∧ valid2 hEsub π t₂ ∧ root2 hEsub π t₂ = y),
              ((E''.card : ℝ)⁻¹ *
                (nuTree hEsub π false l σ₁ t₁ / mu2 E'' false (root2 hEsub π t₁.val)) /
                mu2 E'' true y) * prob2Cond hEsub π t₂ := by
          refine Finset.sum_bij (fun q _ => q.val.2) ?_ ?_ ?_ ?_
          · intro q hq
            have hmem := (Finset.mem_filter.mp q.prop).2
            have hr2 := (Finset.mem_filter.mp hq).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2.1, hmem.2.2.2.1, hr2⟩
          · intro q₁ hq₁ q₂ hq₂ heq_right
            have h1a : q₁.val.1 = t₁.val :=
              congrArg Subtype.val (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
            have h1b : q₂.val.1 = t₁.val :=
              congrArg Subtype.val (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
            exact Subtype.ext (Prod.ext (h1a.trans h1b.symm) heq_right)
          · intro t₂ ht₂
            obtain ⟨hs2, hv2, hr2⟩ := (Finset.mem_filter.mp ht₂).2
            have hmem1 := (Finset.mem_filter.mp t₁.prop).2
            let q : ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
              ⟨(t₁.val, t₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hmem1.1, hs2, hmem1.2, hv2, hr2.symm ▸ hey⟩⟩
            have hfq : fstValid hEsub π q = t₁ := Subtype.ext rfl
            refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨(mem_fibreAt ..).mpr
                (by rw [hfq]; exact (mem_fibreAt ..).mp ht₁), hfq⟩, hr2⟩,
                rfl⟩
          · intro q hq
            have hq_eq : q.val.1 = t₁.val :=
              congrArg Subtype.val (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
            have hroot2_eq : root2 hEsub π q.val.2 = y := (Finset.mem_filter.mp hq).2
            simp [nuTop, nuTree, hq_eq, hroot2_eq]; ring
        rw [hbij']
        refine Finset.sum_subset (fun t₂ ht₂ => by
          obtain ⟨hs2, _, hr2⟩ := (Finset.mem_filter.mp ht₂).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, hr2⟩) ?_
        intro t₂ ht₂ hnot
        obtain ⟨hs2, hr2⟩ := (Finset.mem_filter.mp ht₂).2
        have hnv : ¬ valid2 hEsub π t₂ := fun hv =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, hv, hr2⟩)
        have hp0 : prob2 hEsub π t₂ = 0 := by
          by_contra hne0
          exact hnv ((prob2_pos_iff_valid2 hEne hEsub hk π t₂).mp
            (lt_of_le_of_ne (prob2_nonneg hEsub π t₂) (Ne.symm hne0)))
        simp [prob2Cond, hp0]
      rw [hbij, ← Finset.mul_sum, prob2Cond_root_sum hEne hEsub hk π l true σ₂ y,
        div_mul_cancel₀ _ hm2_pos.ne']
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hN1_card : N₁.card = deg2 E'' false (root2 hEsub π t₁.val) := by
      unfold deg2
      refine Finset.card_bij (fun y _ => ((root2 hEsub π t₁.val).val, y.val)) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩
      · intro _ _ _ _ h; exact Subtype.ext (Prod.mk.inj h).2
      · intro e he
        obtain ⟨heE, hf⟩ := Finset.mem_filter.mp he
        refine ⟨⟨e.2, (Finset.mem_product.mp (hEsub heE)).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hpair : ((root2 hEsub π t₁.val).val, e.2) = e := Prod.ext hf.symm rfl
            rwa [hpair]⟩,
          Prod.ext hf.symm rfl⟩
    have hdpos : 0 < deg2 E'' false (root2 hEsub π t₁.val) := by
      have hv1 := (Finset.mem_filter.mp t₁.prop).2.2
      have hp1 : 0 < prob2Cond hEsub π t₁.val := nuTree_pos hEne hEsub hk π false l σ₁ t₁
      have hle : prob2Cond hEsub π t₁.val ≤ mu2 E'' false (root2 hEsub π t₁.val) := by
        rw [← prob2Cond_root_sum hEne hEsub hk π l false σ₁ (root2 hEsub π t₁.val)]
        exact Finset.single_le_sum (fun u _ => mul_nonneg (by positivity) (prob2_nonneg hEsub π u))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp t₁.prop).2.1, rfl⟩)
      have hmpos : 0 < mu2 E'' false (root2 hEsub π t₁.val) := lt_of_lt_of_le hp1 hle
      unfold mu2 at hmpos
      exact_mod_cast (div_pos_iff_of_pos_right hEpos).mp hmpos
    have hdR : (deg2 E'' false (root2 hEsub π t₁.val) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hdpos.ne'
    rw [hN1_card]; unfold mu2; field_simp
  exact hfib_sum

/-- Exact marginal of `sndValid` under `nuTop` equals `nuTree true l σ₂`. -/
lemma fibreMass_top_snd {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    {l : ℕ} {σ₁ σ₂ : Shape2 k l} {γ : Type*} [DecidableEq γ]
    (g : ↥(ValidTree2 hEsub π true l σ₂) → γ)
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    fibreMass (nuTop hEsub π l σ₁ σ₂) (fun q => g (sndValid hEsub π q)) p =
      fibreMass (nuTree hEsub π true l σ₂) g (sndValid hEsub π p) := by
  classical
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  let B_top := fibreAt (fun q : ↥(ValidPair2 hEsub π l σ₁ σ₂) => g (sndValid hEsub π q)) p
  let B₂ := fibreAt g (sndValid hEsub π p)
  have hmaps : ∀ q ∈ B_top, sndValid hEsub π q ∈ B₂ := fun q hq =>
    (mem_fibreAt g (sndValid hEsub π p) (sndValid hEsub π q)).mpr
      ((mem_fibreAt (fun q : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
        g (sndValid hEsub π q)) p q).mp hq)
  change ∑ q ∈ B_top, nuTop hEsub π l σ₁ σ₂ q =
    ∑ t₂ ∈ B₂, nuTree hEsub π true l σ₂ t₂
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
  let N₂ := (Finset.univ : Finset ↥(binaryAlphabet W₁ W₂ false)).filter fun x =>
    (x.val, (root2 hEsub π t₂.val).val) ∈ E''
  have hm1 : ∀ q ∈ B_top.filter (fun q => sndValid hEsub π q = t₂),
      root2 hEsub π q.val.1 ∈ N₂ := fun q hq => by
    have hq_eq : q.val.2 = t₂.val := congrArg Subtype.val (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hq_eq ▸ (Finset.mem_filter.mp q.prop).2.2.2.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm1]
  have hinner : ∀ x ∈ N₂,
      ∑ q ∈ (B_top.filter (fun q => sndValid hEsub π q = t₂)).filter
        (fun q => root2 hEsub π q.val.1 = x), nuTop hEsub π l σ₁ σ₂ q =
      (E''.card : ℝ)⁻¹ *
        (nuTree hEsub π true l σ₂ t₂ / mu2 E'' true (root2 hEsub π t₂.val)) := by
    intro x hx
    have hex : (x.val, (root2 hEsub π t₂.val).val) ∈ E'' := (Finset.mem_filter.mp hx).2
    have hm1_pos : 0 < mu2 E'' false x :=
      div_pos (Nat.cast_pos.mpr (deg2_pos_of_mem hex).1) hEpos
    have hbij : ∑ q ∈ (B_top.filter (fun q => sndValid hEsub π q = t₂)).filter
          (fun q => root2 hEsub π q.val.1 = x), nuTop hEsub π l σ₁ σ₂ q =
        ∑ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
          shape2 t₁ = σ₁ ∧ root2 hEsub π t₁ = x),
          ((E''.card : ℝ)⁻¹ *
            (nuTree hEsub π true l σ₂ t₂ / mu2 E'' true (root2 hEsub π t₂.val)) /
            mu2 E'' false x) * prob2Cond hEsub π t₁ := by
      have hbij' : ∑ q ∈ (B_top.filter (fun q => sndValid hEsub π q = t₂)).filter
            (fun q => root2 hEsub π q.val.1 = x), nuTop hEsub π l σ₁ σ₂ q =
          ∑ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
            shape2 t₁ = σ₁ ∧ valid2 hEsub π t₁ ∧ root2 hEsub π t₁ = x),
            ((E''.card : ℝ)⁻¹ *
              (nuTree hEsub π true l σ₂ t₂ / mu2 E'' true (root2 hEsub π t₂.val)) /
              mu2 E'' false x) * prob2Cond hEsub π t₁ := by
        refine Finset.sum_bij (fun q _ => q.val.1) ?_ ?_ ?_ ?_
        · intro q hq
          have hmem := (Finset.mem_filter.mp q.prop).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hmem.1, hmem.2.2.1, (Finset.mem_filter.mp hq).2⟩
        · intro q₁ hq₁ q₂ hq₂ heq_left
          have h2a : q₁.val.2 = t₂.val :=
            congrArg Subtype.val (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
          have h2b : q₂.val.2 = t₂.val :=
            congrArg Subtype.val (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
          exact Subtype.ext (Prod.ext heq_left (h2a.trans h2b.symm))
        · intro t₁ ht₁
          obtain ⟨hs1, hv1, hr1⟩ := (Finset.mem_filter.mp ht₁).2
          have hmem2 := (Finset.mem_filter.mp t₂.prop).2
          let q : ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
            ⟨(t₁, t₂.val), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hs1, hmem2.1, hv1, hmem2.2, hr1.symm ▸ hex⟩⟩
          have hsq : sndValid hEsub π q = t₂ := Subtype.ext rfl
          refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨(mem_fibreAt ..).mpr
              (by rw [hsq]; exact (mem_fibreAt ..).mp ht₂), hsq⟩, hr1⟩, rfl⟩
        · intro q hq
          have hq_eq : q.val.2 = t₂.val :=
            congrArg Subtype.val (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
          have hroot2_eq : root2 hEsub π q.val.1 = x := (Finset.mem_filter.mp hq).2
          simp [nuTop, nuTree, hroot2_eq, hq_eq]; ring
      rw [hbij']
      refine Finset.sum_subset (fun t₁ ht₁ => by
        obtain ⟨hs1, _, hr1⟩ := (Finset.mem_filter.mp ht₁).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, hr1⟩) ?_
      intro t₁ ht₁ hnot
      obtain ⟨hs1, hr1⟩ := (Finset.mem_filter.mp ht₁).2
      have hnv : ¬ valid2 hEsub π t₁ := fun hv =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, hv, hr1⟩)
      have hp0 : prob2 hEsub π t₁ = 0 := by
        by_contra hne0
        exact hnv ((prob2_pos_iff_valid2 hEne hEsub hk π t₁).mp
          (lt_of_le_of_ne (prob2_nonneg hEsub π t₁) (Ne.symm hne0)))
      simp [prob2Cond, hp0]
    rw [hbij, ← Finset.mul_sum, prob2Cond_root_sum hEne hEsub hk π l false σ₁ x,
      div_mul_cancel₀ _ hm1_pos.ne']
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hN2_card : N₂.card = deg2 E'' true (root2 hEsub π t₂.val) := by
    unfold deg2
    refine Finset.card_bij (fun x _ => (x.val, (root2 hEsub π t₂.val).val)) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩
    · intro _ _ _ _ h; exact Subtype.ext (Prod.mk.inj h).1
    · intro e he
      obtain ⟨heE, hs⟩ := Finset.mem_filter.mp he
      refine ⟨⟨e.1, (Finset.mem_product.mp (hEsub heE)).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hpair : (e.1, (root2 hEsub π t₂.val).val) = e := Prod.ext rfl hs.symm
          rwa [hpair]⟩,
        Prod.ext rfl hs.symm⟩
  have hdpos : 0 < deg2 E'' true (root2 hEsub π t₂.val) := by
    have hp2 : 0 < prob2Cond hEsub π t₂.val := nuTree_pos hEne hEsub hk π true l σ₂ t₂
    have hle : prob2Cond hEsub π t₂.val ≤ mu2 E'' true (root2 hEsub π t₂.val) := by
      rw [← prob2Cond_root_sum hEne hEsub hk π l true σ₂ (root2 hEsub π t₂.val)]
      exact Finset.single_le_sum (fun u _ => mul_nonneg (by positivity) (prob2_nonneg hEsub π u))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp t₂.prop).2.1, rfl⟩)
    have hmpos : 0 < mu2 E'' true (root2 hEsub π t₂.val) := lt_of_lt_of_le hp2 hle
    unfold mu2 at hmpos
    exact_mod_cast (div_pos_iff_of_pos_right hEpos).mp hmpos
  have hdR : (deg2 E'' true (root2 hEsub π t₂.val) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  rw [hN2_card]; unfold mu2; field_simp

/-- Exact root volume under `nuTree` equals `mu2`. -/
lemma fibreMass_tree_root {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    (j : Bool) (l : ℕ) (σ : Shape2 k l) (t : ↥(ValidTree2 hEsub π j l σ)) :
    fibreMass (nuTree hEsub π j l σ) (fun u => root2 hEsub π u.val) t =
      mu2 E'' j (root2 hEsub π t.val) := by
  classical
  unfold fibreMass
  rw [← prob2Cond_root_sum hEne hEsub hk π l j σ (root2 hEsub π t.val)]
  have hbij : ∑ u ∈ fibreAt (fun u : ↥(ValidTree2 hEsub π j l σ) => root2 hEsub π u.val) t,
        nuTree hEsub π j l σ u =
      ∑ u ∈ Finset.univ.filter (fun u : RawTree2 W₁ W₂ k j l =>
        shape2 u = σ ∧ valid2 hEsub π u ∧ root2 hEsub π u = root2 hEsub π t.val),
        prob2Cond hEsub π u := by
    refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
    · intro u hu
      have hm := (Finset.mem_filter.mp u.prop).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1, hm.2,
        (mem_fibreAt (fun v : ↥(ValidTree2 hEsub π j l σ) => root2 hEsub π v.val) t u).mp hu⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨hs, hv, hr⟩ := (Finset.mem_filter.mp hu).2
      exact ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hv⟩⟩,
        (mem_fibreAt ..).mpr hr, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  refine Finset.sum_subset (fun u hu => by
    obtain ⟨hs, _, hr⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hr⟩) ?_
  intro u hu hnot
  obtain ⟨hs, hr⟩ := (Finset.mem_filter.mp hu).2
  have hnv : ¬ valid2 hEsub π u := fun hv =>
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hv, hr⟩)
  have hp0 : prob2 hEsub π u = 0 := by
    by_contra hne0
    exact hnv ((prob2_pos_iff_valid2 hEne hEsub hk π u).mp
      (lt_of_le_of_ne (prob2_nonneg hEsub π u) (Ne.symm hne0)))
  simp [prob2Cond, hp0]

/-- Exact uniform volume `(E''.card)⁻¹` of `inPairTop` under `nuTop`. -/
lemma fibreMass_top_inPair {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    {l : ℕ} {σ₁ σ₂ : Shape2 k l} (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    fibreMass (nuTop hEsub π l σ₁ σ₂) (inPairTop hEsub π) p = (E''.card : ℝ)⁻¹ := by
  classical
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have he := (Finset.mem_filter.mp p.prop).2.2.2.2.2
  have hm1_pos : 0 < mu2 E'' false (root2 hEsub π p.val.1) :=
    div_pos (Nat.cast_pos.mpr (deg2_pos_of_mem he).1) hEpos
  have hm2_pos : 0 < mu2 E'' true (root2 hEsub π p.val.2) :=
    div_pos (Nat.cast_pos.mpr (deg2_pos_of_mem he).2) hEpos
  have hci := fibreMass_top_cond_indep hEsub π
    (fun _ : ↥(ValidTree2 hEsub π false l σ₁) => ())
    (fun _ : ↥(ValidTree2 hEsub π true l σ₂) => ()) p
  have hbox_eq : fibreAt (inPairTop hEsub π) p =
      fibreAt (fun q => (inPairTop hEsub π q, (), ())) p := by
    ext q; simp [mem_fibreAt]
  have hbox1 : fibreAt (fun t₁ : ↥(ValidTree2 hEsub π false l σ₁) =>
      (root2 hEsub π t₁.val, ()))
      (fstValid hEsub π p) =
      fibreAt (fun t₁ : ↥(ValidTree2 hEsub π false l σ₁) => root2 hEsub π t₁.val)
      (fstValid hEsub π p) := by ext t₁; simp [mem_fibreAt]
  have hbox2 : fibreAt (fun t₂ : ↥(ValidTree2 hEsub π true l σ₂) =>
      (root2 hEsub π t₂.val, ()))
      (sndValid hEsub π p) =
      fibreAt (fun t₂ : ↥(ValidTree2 hEsub π true l σ₂) => root2 hEsub π t₂.val)
      (sndValid hEsub π p) := by ext t₂; simp [mem_fibreAt]
  unfold fibreMass at hci ⊢
  rw [hbox_eq, hci, hbox1, hbox2]
  change (E''.card : ℝ)⁻¹ *
    (fibreMass (nuTree hEsub π false l σ₁) (fun t₁ =>
      root2 hEsub π t₁.val) (fstValid hEsub π p) / _) *
    (fibreMass (nuTree hEsub π true l σ₂) (fun t₂ =>
      root2 hEsub π t₂.val) (sndValid hEsub π p) / _) = _
  rw [fibreMass_tree_root hEne hEsub hk π false l σ₁,
    fibreMass_tree_root hEne hEsub hk π true l σ₂]
  change (E''.card : ℝ)⁻¹ * (mu2 E'' false (root2 hEsub π p.val.1) / _) *
    (mu2 E'' true (root2 hEsub π p.val.2) / _) = _
  rw [div_self hm1_pos.ne', div_self hm2_pos.ne', mul_one, mul_one]

/-- Exact marginal volume `mu2 E'' b (outAtTop b i p)` under `nuTop`. -/
lemma fibreMass_top_outAt {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    {l : ℕ} {σ₁ σ₂ : Shape2 k l} (b : Bool) (i : Fin k)
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    fibreMass (nuTop hEsub π l σ₁ σ₂) (outAtTop hEsub π b i) p =
      mu2 E'' b (outAtTop hEsub π b i p) := by
  have heq : outAtTop hEsub π b i =
      fun q => root2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i b q).val :=
    funext fun q => outAtTop_eq_root2_pairToNode hEsub π b i q
  rw [heq, fibreMass_top_eq_fibreMass_node hEsub hk π i b (fun u => root2 hEsub π u.val) p,
    fibreMass_tree_root hEne hEsub hk π b (l + 1) (i, σ₁, σ₂)]

/-- Normalized base-`K` pointwise surprisal `surprisal / log K`. -/
noncomputable def hK {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (K : ℕ) (ν : Ω → ℝ) (f : Ω → β) (w : Ω) : ℝ :=
  surprisal ν f w / Real.log (K : ℝ)

/-- Normalized base-`K` pointwise mutual information `pointwiseInfo / log K`. -/
noncomputable def iK {Ω β γ : Type*} [Fintype Ω] [DecidableEq β] [DecidableEq γ]
    (K : ℕ) (ν : Ω → ℝ) (f : Ω → β) (g : Ω → γ) (w : Ω) : ℝ :=
  pointwiseInfo ν f g w / Real.log (K : ℝ)

lemma iK_eq_hK {Ω β γ : Type*} [Fintype Ω] [DecidableEq β] [DecidableEq γ]
    (K : ℕ) (ν : Ω → ℝ) (f : Ω → β) (g : Ω → γ) (w : Ω) :
    iK K ν f g w = hK K ν f w + hK K ν g w - hK K ν (fun u => (f u, g u)) w := by
  unfold iK hK pointwiseInfo; ring

/-- Exact conditional-surprisal additivity `hK(X_J | inPair) = hK(X_{J₁} | x₁) + hK(X_{J₂} |
x₂)`. -/
lemma hK_top_cond_leaves_eq {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    {l : ℕ} {σ₁ σ₂ : Shape2 k l} (K : ℕ) (J : Finset (Leaf2 (l + 1)))
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    hK K (nuTop hEsub π l σ₁ σ₂) (fun q => (inPairTop hEsub π q, leafPair2 J q)) p -
      hK K (nuTop hEsub π l σ₁ σ₂) (inPairTop hEsub π) p =
    (hK K (nuTree hEsub π false l σ₁)
        (fun t₁ => (root2 hEsub π t₁.val, leafSub2 (restrictLeaf2 false J) t₁.val))
        (fstValid hEsub π p) -
      hK K (nuTree hEsub π false l σ₁) (fun t₁ =>
        root2 hEsub π t₁.val) (fstValid hEsub π p)) +
    (hK K (nuTree hEsub π true l σ₂)
        (fun t₂ => (root2 hEsub π t₂.val, leafSub2 (restrictLeaf2 true J) t₂.val))
        (sndValid hEsub π p) -
      hK K (nuTree hEsub π true l σ₂) (fun t₂ =>
        root2 hEsub π t₂.val) (sndValid hEsub π p)) := by
  classical
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have hbox : fibreAt (fun q : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
      (inPairTop hEsub π q, leafPair2 J q)) p =
      fibreAt (fun q => (inPairTop hEsub π q,
        leafSub2 (restrictLeaf2 false J) (fstValid hEsub π q).val,
        leafSub2 (restrictLeaf2 true J) (sndValid hEsub π q).val)) p := by
    ext q; simp only [mem_fibreAt, Prod.mk.injEq, leafPair2_eq_iff]; rfl
  have hvol : fibreMass (nuTop hEsub π l σ₁ σ₂)
      (fun q => (inPairTop hEsub π q, leafPair2 J q)) p =
      (E''.card : ℝ)⁻¹ *
        (fibreMass (nuTree hEsub π false l σ₁)
          (fun t₁ => (root2 hEsub π t₁.val, leafSub2 (restrictLeaf2 false J) t₁.val))
          (fstValid hEsub π p) / mu2 E'' false (root2 hEsub π p.val.1)) *
        (fibreMass (nuTree hEsub π true l σ₂)
          (fun t₂ => (root2 hEsub π t₂.val, leafSub2 (restrictLeaf2 true J) t₂.val))
          (sndValid hEsub π p) / mu2 E'' true (root2 hEsub π p.val.2)) := by
    unfold fibreMass; rw [hbox]
    exact fibreMass_top_cond_indep hEsub π
      (fun t₁ => leafSub2 (restrictLeaf2 false J) t₁.val)
      (fun t₂ => leafSub2 (restrictLeaf2 true J) t₂.val) p
  have hv1 : 0 < fibreMass (nuTree hEsub π false l σ₁)
      (fun t₁ => (root2 hEsub π t₁.val, leafSub2 (restrictLeaf2 false J) t₁.val))
      (fstValid hEsub π p) :=
    fibreMass_pos (nuTree_pos hEne hEsub hk π false l σ₁) _ _
  have hv2 : 0 < fibreMass (nuTree hEsub π true l σ₂)
      (fun t₂ => (root2 hEsub π t₂.val, leafSub2 (restrictLeaf2 true J) t₂.val))
      (sndValid hEsub π p) :=
    fibreMass_pos (nuTree_pos hEne hEsub hk π true l σ₂) _ _
  have he := (Finset.mem_filter.mp p.prop).2.2.2.2.2
  have hm1 : 0 < mu2 E'' false (root2 hEsub π p.val.1) :=
    div_pos (Nat.cast_pos.mpr (deg2_pos_of_mem he).1) hEpos
  have hm2 : 0 < mu2 E'' true (root2 hEsub π p.val.2) :=
    div_pos (Nat.cast_pos.mpr (deg2_pos_of_mem he).2) hEpos
  unfold hK surprisal
  rw [hvol, fibreMass_top_inPair hEne hEsub hk π p,
    fibreMass_tree_root hEne hEsub hk π false l σ₁,
      fibreMass_tree_root hEne hEsub hk π true l σ₂]
  change (-Real.log ((E''.card : ℝ)⁻¹ * _ * _) / _) - (-Real.log (E''.card : ℝ)⁻¹ / _) = _
  rw [Real.log_mul (mul_pos (inv_pos.mpr hEpos) (div_pos hv1 hm1)).ne' (div_pos hv2 hm2).ne',
    Real.log_mul (inv_pos.mpr hEpos).ne' (div_pos hv1 hm1).ne',
    Real.log_div hv1.ne' hm1.ne', Real.log_div hv2.ne' hm2.ne']
  change _ = ((-Real.log _ / _) - (-Real.log (mu2 E'' false (root2 hEsub π p.val.1)) / _)) +
    ((-Real.log _ / _) - (-Real.log (mu2 E'' true (root2 hEsub π p.val.2)) / _))
  ring

end TopSpace

end TripleSums
