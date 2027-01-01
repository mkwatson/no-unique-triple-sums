/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Clipping

/-!
We control prescribed coordinates under resampling and obtain a witness for two alphabets.
(Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section ScoresAndClipping

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma resample_sum_err {W₁ W₂ F₀ : Finset G} {r₀ : ℕ} {E'' : Finset (G × G)}
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (π : Fin k → Equiv.Perm ↥E'')
    (hπerr : ∀ (i : Fin k) (e : ↥E''),
      (e.val.1 + e.val.2) - ((π i e).val.1 + (π i e).val.2) ∈ ballOn F₀ r₀)
    {l L : ℕ} (hlL : l < L) {σ₁ σ₂ : Shape2 k l} (i₁ i₂ : Fin k)
    (S T_idx : Finset (Leaf2 (l + 1))) (hST_disj : Disjoint S T_idx)
    (hST_un : S ∪ T_idx = Finset.univ)
    {rSlot :
      ℕ} (eSlot : Fin rSlot ≃ (↥T_idx ⊕ Neg2 (l + 1)) ⊕ (↥T_idx ⊕ Neg2 (l + 1)))
    (e₀ : ↥E'') (w₁ w₂ : ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (hqeq : leafPair2 S w₁ = leafPair2 S w₂)
    (hu1 : (outAtTop hEsub π false i₁ w₁).val = (π i₁ e₀).val.1)
    (hv2 : (outAtTop hEsub π false i₂ w₂).val = (π i₂ e₀).val.1)
    (valSlot : Fin rSlot → G)
    (hval : ∀ j : Fin rSlot, valSlot j =
      match eSlot j with
      | .inl (.inl idx) =>
          (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx.val).val
      | .inl (.inr idx) =>
          (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx).val
      | .inr (.inl idx) =>
          (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx.val).val
      | .inr (.inr idx) =>
          (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx).val) :
    let sideSlot (j : Fin rSlot) : Bool := match eSlot j with | .inl _ => true | .inr _ => false
    ((π i₁ e₀).val.1 - (π i₂ e₀).val.1) -
      ((∑ j ∈ Finset.univ.filter (fun j => sideSlot j = true), valSlot j) -
       (∑ j ∈ Finset.univ.filter (fun j => sideSlot j = false), valSlot j)) ∈
      ballOn F₀ (4 * 2 ^ L * r₀) := by
  classical
  intro sideSlot
  let t₁ := pairToNode hEsub π l σ₁ σ₂ i₁ false w₁
  let t₂ := pairToNode hEsub π l σ₁ σ₂ i₂ false w₂
  have he1 := tree2_sum_error hEsub (neg_ballOn F₀ r₀) π hπerr t₁.val
    (mem_validTree2.mp t₁.prop).2
  have he2 := tree2_sum_error hEsub (neg_ballOn F₀ r₀) π hπerr t₂.val
    (mem_validTree2.mp t₂.prop).2
  have he1' := ballOn_ballOn_subset F₀ _ r₀ he1
  have he2' := ballOn_ballOn_subset F₀ _ r₀ he2
  have hsub_mem := add_mem_ballOn he1' (neg_mem_ballOn he2')
  have hrad : (2 ^ (l + 1) - 1) * r₀ + (2 ^ (l + 1) - 1) * r₀ ≤ 4 * 2 ^ L * r₀ := by
    have hp : 2 ^ (l + 1) - 1 ≤ 2 ^ L :=
      (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    calc (2 ^ (l + 1) - 1) * r₀ + (2 ^ (l + 1) - 1) * r₀
        ≤ 2 ^ L * r₀ + 2 ^ L * r₀ := Nat.add_le_add (Nat.mul_le_mul_right r₀ hp)
          (Nat.mul_le_mul_right r₀ hp)
      _ = 2 * (2 ^ L * r₀) := by ring
      _ ≤ 4 * (2 ^ L * r₀) := Nat.mul_le_mul_right _ (by decide)
      _ = 4 * 2 ^ L * r₀ := by ring
  let Slot := (↥T_idx ⊕ Neg2 (l + 1)) ⊕ (↥T_idx ⊕ Neg2 (l + 1))
  have hsum_t : ∑ j ∈ Finset.univ.filter (fun j => sideSlot j = true), valSlot j =
      (∑ idx ∈ T_idx, (leafAt2 t₁.val idx).val) +
      (∑ idx : Neg2 (l + 1), (neg2 hEsub π t₂.val idx).val) := by
    rw [Finset.sum_filter, ← Equiv.sum_comp eSlot.symm]
    let gT : Slot → G := fun s => match s with
      | .inl (.inl idx) => (leafAt2 t₁.val idx.val).val
      | .inl (.inr idx) => (neg2 hEsub π t₂.val idx).val
      | .inr _ => 0
    have hcongr : ∀ s : Slot,
        (if sideSlot (eSlot.symm s) = true then valSlot (eSlot.symm s) else 0) = gT s := by
      intro s; rw [hval]; dsimp only [sideSlot, gT, t₁, t₂]
      have hsym : eSlot (eSlot.symm s) = s := Equiv.apply_symm_apply eSlot s
      simp only [hsym]; rcases s with (idx | idx) | (idx | idx) <;> rfl
    simp_rw [hcongr]; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; dsimp only [gT]
    rw [Finset.sum_const_zero, add_zero, Finset.sum_coe_sort T_idx (fun idx =>
      (leafAt2 t₁.val idx).val)]
  have hsum_f : ∑ j ∈ Finset.univ.filter (fun j => sideSlot j = false), valSlot j =
      (∑ idx ∈ T_idx, (leafAt2 t₂.val idx).val) +
      (∑ idx : Neg2 (l + 1), (neg2 hEsub π t₁.val idx).val) := by
    rw [Finset.sum_filter, ← Equiv.sum_comp eSlot.symm]
    let gF : Slot → G := fun s => match s with
      | .inl _ => 0
      | .inr (.inl idx) => (leafAt2 t₂.val idx.val).val
      | .inr (.inr idx) => (neg2 hEsub π t₁.val idx).val
    have hcongr : ∀ s : Slot,
        (if sideSlot (eSlot.symm s) = false then valSlot (eSlot.symm s) else 0) = gF s := by
      intro s; rw [hval]; dsimp only [sideSlot, gF, t₁, t₂]
      have hsym : eSlot (eSlot.symm s) = s := Equiv.apply_symm_apply eSlot s
      simp only [hsym]; rcases s with (idx | idx) | (idx | idx) <;> rfl
    simp_rw [hcongr]; rw [Fintype.sum_sum_type]; dsimp only [gF]
    rw [Finset.sum_const_zero, zero_add, Fintype.sum_sum_type]; dsimp only [gF]
    rw [Finset.sum_coe_sort T_idx (fun idx => (leafAt2 t₂.val idx).val)]
  have hS_cancel : ∑ idx ∈ S, (leafAt2 t₁.val idx).val =
      ∑ idx ∈ S, (leafAt2 t₂.val idx).val := by
    refine Finset.sum_congr rfl fun idx hidx => ?_
    have h := congrArg Subtype.val (congrFun hqeq ⟨idx, hidx⟩)
    rcases idx with ⟨c, idx'⟩; cases c <;> exact h
  have hsplit_l1 : ∑ idx : Leaf2 (l + 1), (leafAt2 t₁.val idx).val =
      (∑ idx ∈ S, (leafAt2 t₁.val idx).val) + ∑ idx ∈ T_idx, (leafAt2 t₁.val idx).val :=
        by
    rw [← Finset.sum_union hST_disj, hST_un]
  have hsplit_l2 : ∑ idx : Leaf2 (l + 1), (leafAt2 t₂.val idx).val =
      (∑ idx ∈ S, (leafAt2 t₂.val idx).val) + ∑ idx ∈ T_idx, (leafAt2 t₂.val idx).val :=
        by
    rw [← Finset.sum_union hST_disj, hST_un]
  have hr1 : (root2 hEsub π t₁.val).val = (π i₁ e₀).val.1 := by
    rw [← outAtTop_eq_root2_pairToNode hEsub π false i₁ w₁]; exact hu1
  have hr2 : (root2 hEsub π t₂.val).val = (π i₂ e₀).val.1 := by
    rw [← outAtTop_eq_root2_pairToNode hEsub π false i₂ w₂]; exact hv2
  have halg : ((π i₁ e₀).val.1 - (π i₂ e₀).val.1) -
      ((∑ j ∈ Finset.univ.filter (fun j => sideSlot j = true), valSlot j) -
       (∑ j ∈ Finset.univ.filter (fun j => sideSlot j = false), valSlot j)) =
      ((root2 hEsub π t₁.val).val -
        ((∑ idx : Leaf2 (l + 1), (leafAt2 t₁.val idx).val) -
         (∑ idx : Neg2 (l + 1), (neg2 hEsub π t₁.val idx).val))) +
      -((root2 hEsub π t₂.val).val -
        ((∑ idx : Leaf2 (l + 1), (leafAt2 t₂.val idx).val) -
         (∑ idx : Neg2 (l + 1), (neg2 hEsub π t₂.val idx).val))) := by
    rw [hsum_t, hsum_f, hsplit_l1, hsplit_l2, hS_cancel, hr1, hr2]; abel
  rw [halg]
  exact ballOn_mono Subset.rfl hrad hsub_mem

omit [AddCommGroup G] in
/-- The mass of a prescribed pattern decays with the product of its slot alphabet sizes. -/
private lemma resample_prescribed_bound {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    {K : ℕ} (hK2 : 2 ≤ K) {θ δ η ε ρ_ev c₁ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hρ_lb : (K : ℝ) ^ (-ε) ≤ (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)))
    (hθ_lb : (K : ℝ) ^ (-ε) ≤ θ) (hsmall : 20 * η + 6 * δ + 4 * ε ≤ 0.01)
    (hneg_fac : θ⁻¹ * ((E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)) * θ)⁻¹ ^
      (3 * 2 ^ (l + 1) - 2) ≤ (K : ℝ) ^ (0.01 : ℝ))
    (hρ_pos : 0 < ρ_ev) (hc₁_def : c₁ = ρ_ev / 8)
    (i₁ i₂ : Fin k) (S T_idx : Finset (Leaf2 (l + 1))) (hT_notS : ∀ x ∈ T_idx, x ∉ S)
    (F : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (hF_sub : F ⊆ goodTop2 hEsub π l σ₁ σ₂ K θ δ)
    (hF_mass : ρ_ev ≤ ∑ p ∈ F, nuTop hEsub π l σ₁ σ₂ p)
    (hη_ge : ∀ p ∈ F, ∀ J : Finset (Leaf2 (l + 1)),
      leafRefLog W₁ W₂ K J - η ≤ hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ∧
      hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ≤ leafRefLog W₁ W₂ K J + η)
    (hF_clip1 : ∀ p ∈ F, clippedMaxTop2 hEsub π K false i₁ p = S)
    (hF_clip2 : ∀ p ∈ F, clippedMaxTop2 hEsub π K false i₂ p = S)
    (hF_loss1 : ∀ p ∈ F, lossTop2 hEsub π K i₁ p < 0.11)
    (hF_loss2 : ∀ p ∈ F, lossTop2 hEsub π K i₂ p < 0.11)
    (p₀ : ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (A_uv : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂)) (hp₀A : p₀ ∈ A_uv)
    (hA_spec : ∀ w ∈ A_uv, w ∈ F ∧
      outAtTop hEsub π false i₁ w = outAtTop hEsub π false i₁ p₀ ∧
      outAtTop hEsub π false i₂ w = outAtTop hEsub π false i₂ p₀)
    (Z_uv : ℝ) (hZ_def : Z_uv = ∑ w ∈ A_uv, nuTop hEsub π l σ₁ σ₂ w)
    (hZ_ge : c₁ * fibreMass (nuTop hEsub π l σ₁ σ₂)
      (fun w => (outAtTop hEsub π false i₁ w, outAtTop hEsub π false i₂ w)) p₀ ≤ Z_uv)
    (Q_supp : Finset ((idx : ↥S) → ↥(binaryAlphabet W₁ W₂ (leafType2 false idx.val))))
    (hQ_def : Q_supp = A_uv.image (leafPair2 S))
    (box1 box2 : ((idx : ↥S) → ↥(binaryAlphabet W₁ W₂ (leafType2 false idx.val))) →
      Finset ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (hbox1_def : ∀ q, box1 q = F.filter fun w =>
      outAtTop hEsub π false i₁ w = outAtTop hEsub π false i₁ p₀ ∧ leafPair2 S w = q)
    (hbox2_def : ∀ q, box2 q = F.filter fun w =>
      outAtTop hEsub π false i₂ w = outAtTop hEsub π false i₂ p₀ ∧ leafPair2 S w = q)
    (W1 W2 qWeight : ((idx : ↥S) →
      ↥(binaryAlphabet W₁ W₂ (leafType2 false idx.val))) → ℝ)
    (hW1_def : ∀ q, W1 q = ∑ w ∈ box1 q, nuTop hEsub π l σ₁ σ₂ w)
    (hW2_def : ∀ q, W2 q = ∑ w ∈ box2 q, nuTop hEsub π l σ₁ σ₂ w)
    (hqW_def : ∀ q, qWeight q =
      (∑ w ∈ A_uv.filter (fun w => leafPair2 S w = q), nuTop hEsub π l σ₁ σ₂ w) / Z_uv)
    (hW1_ge : ∀ q ∈ Q_supp, ∃ p_q ∈ A_uv, leafPair2 S p_q = q ∧
      c₁ * fibreMass (nuTop hEsub π l σ₁ σ₂) (fun w =>
        (outAtTop hEsub π false i₁ w, leafPair2 S w)) p_q ≤ W1 q)
    (hW2_ge : ∀ q ∈ Q_supp, ∃ p_q ∈ A_uv, leafPair2 S p_q = q ∧
      c₁ * fibreMass (nuTop hEsub π l σ₁ σ₂) (fun w =>
        (outAtTop hEsub π false i₂ w, leafPair2 S w)) p_q ≤ W2 q)
    (ν_res : ↥(ValidPair2 hEsub π l σ₁ σ₂) × ↥(ValidPair2 hEsub π l σ₁ σ₂) →
      ℝ)
    (hν_res_def : ∀ w₁ w₂, ν_res (w₁, w₂) =
      if leafPair2 S w₁ = leafPair2 S w₂ ∧ leafPair2 S w₁ ∈ Q_supp ∧
          w₁ ∈ box1 (leafPair2 S w₁) ∧ w₂ ∈ box2 (leafPair2 S w₁) then
        qWeight (leafPair2 S w₁) * (nuTop hEsub π l σ₁ σ₂ w₁ / W1 (leafPair2 S w₁)) *
          (nuTop hEsub π l σ₁ σ₂ w₂ / W2 (leafPair2 S w₁))
      else 0)
    {rSlot :
      ℕ} (eSlot : Fin rSlot ≃ (↥T_idx ⊕ Neg2 (l + 1)) ⊕ (↥T_idx ⊕ Neg2 (l + 1)))
    (RSlot : Fin rSlot → Finset G)
    (hRSlot_def : ∀ j, RSlot j = binaryAlphabet W₁ W₂ (match eSlot j with
      | .inl (.inl idx) => leafType2 false idx.val | .inl (.inr idx) => negType2 false idx
      | .inr (.inl idx) => leafType2 false idx.val | .inr (.inr idx) => negType2 false idx))
    (aSlot : ↥(ValidPair2 hEsub π l σ₁ σ₂) × ↥(ValidPair2 hEsub π l σ₁ σ₂) →
      (j : Fin rSlot) → ↥(RSlot j))
    (haSlot_val_gen : ∀ w₁ w₂ j, (aSlot (w₁, w₂) j : G) =
      match eSlot j with
      | .inl (.inl idx) =>
          (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx.val).val
      | .inl (.inr idx) =>
          (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx).val
      | .inr (.inl idx) =>
          (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx.val).val
      | .inr (.inr idx) =>
          (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx).val)
    (b : Bool) (J : Finset (Fin rSlot)) (hJne : J.Nonempty)
    (hJside : ∀ j ∈ J, (match eSlot j with | .inl _ => true | .inr _ => false) = b)
    (t : (j : ↥J) → ↥(RSlot j.val)) :
    open scoped Classical in
    ∑ pair ∈
      Finset.univ.filter (fun pair :
      ↥(ValidPair2 hEsub π l σ₁ σ₂) × ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
        ∀ j : ↥J, aSlot pair j.val = t j), ν_res pair ≤
      ((8 / ρ_ev) ^ 3) * (K : ℝ) ^ J.card / ∏ j ∈ J, ((RSlot j).card : ℝ) := by
  classical
  let Ω := ↥(ValidPair2 hEsub π l σ₁ σ₂)
  let ν := nuTop hEsub π l σ₁ σ₂
  have hν_pos := nuTop_pos hEne hEsub hk π l σ₁ σ₂
  have hν_nn : ∀ p : Ω, 0 ≤ ν p := fun p => (hν_pos p).le
  have hν_sum := nuTop_sum hEne hEsub hk π l σ₁ σ₂
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hc₁_pos : 0 < c₁ := by rw [hc₁_def]; positivity
  have hZ_pos : 0 < Z_uv := lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p₀)) hZ_ge
  let u₀ := outAtTop hEsub π false i₁ p₀
  let v₀ := outAtTop hEsub π false i₂ p₀
  let qFn := leafPair2 (hEsub := hEsub) (π := π) (σ₁ := σ₁) (σ₂ := σ₂) S
  let projLeaf (j : Fin rSlot) : Option (Leaf2 (l + 1)) :=
    match b, eSlot j with
    | true, .inl (.inl idx) => some idx.val
    | false, .inr (.inl idx) => some idx.val
    | _, _ => none
  let projNeg (j : Fin rSlot) : Option (Neg2 (l + 1)) :=
    match b, eSlot j with
    | true, .inl (.inr idx) => some idx
    | false, .inr (.inr idx) => some idx
    | _, _ => none
  let J_leaf_slots := J.filter fun j => (projLeaf j).isSome
  let J_neg_slots := J.filter fun j => (projNeg j).isSome
  have hJ_part : J = J_leaf_slots ∪ J_neg_slots := by
    ext j; simp only [J_leaf_slots, J_neg_slots, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      have hs := hJside j hj; dsimp only [projLeaf, projNeg] at hs ⊢
      cases b
      · cases h : eSlot j with
        | inl _ => rw [h] at hs; simp at hs
        | inr s => cases s with | inl _ => exact Or.inl ⟨hj, rfl⟩ | inr _ =>
            exact Or.inr ⟨hj, rfl⟩
      · cases h : eSlot j with
        | inr _ => rw [h] at hs; simp at hs
        | inl s => cases s with | inl _ => exact Or.inl ⟨hj, rfl⟩ | inr _ =>
            exact Or.inr ⟨hj, rfl⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hJ_disj : Disjoint J_leaf_slots J_neg_slots :=
    disjoint_left.mpr fun j hslot hmem_filter_right => by
      have a := (Finset.mem_filter.mp hslot).2; have c :=
        (Finset.mem_filter.mp hmem_filter_right).2
      dsimp only [projLeaf, projNeg] at a c
      cases b <;> (cases h : eSlot j with
        | inl s => rw [h] at a c; cases s <;> simp at a c
        | inr s => rw [h] at a c; cases s <;> simp at a c)
  have hJ_card : J.card = J_leaf_slots.card + J_neg_slots.card := by
    rw [hJ_part, Finset.card_union_of_disjoint hJ_disj]
  have hJ_prod : ∏ j ∈ J, ((RSlot j).card : ℝ) =
      (∏ j ∈
        J_leaf_slots, ((RSlot j).card : ℝ)) * (∏ j ∈ J_neg_slots, ((RSlot j).card : ℝ)) :=
        by
    rw [hJ_part, Finset.prod_union hJ_disj]
  let J₁ : Finset (Leaf2 (l + 1)) :=
    (Finset.univ : Finset (Leaf2 (l + 1))).filter fun idx =>
      ∃ j ∈ J_leaf_slots, projLeaf j = some idx
  let J₂ : Finset (Neg2 (l + 1)) :=
    (Finset.univ : Finset (Neg2 (l + 1))).filter fun idx =>
      ∃ j ∈ J_neg_slots, projNeg j = some idx
  have hJ1_disjS : Disjoint J₁ S := disjoint_left.mpr fun idx hslot hS => by
    obtain ⟨j, _, hpj⟩ := (Finset.mem_filter.mp hslot).2; dsimp only [projLeaf] at hpj
    cases b
    · cases h : eSlot j with
      | inl _ => rw [h] at hpj; cases hpj
      | inr s => cases s with
        | inl idx' => rw [h] at hpj; cases hpj; exact hT_notS idx'.val idx'.prop hS
        | inr _ => rw [h] at hpj; cases hpj
    · cases h : eSlot j with
      | inr _ => rw [h] at hpj; cases hpj
      | inl s => cases s with
        | inl idx' => rw [h] at hpj; cases hpj; exact hT_notS idx'.val idx'.prop hS
        | inr _ => rw [h] at hpj; cases hpj
  have hJ1_inj : ∀ (j₁) (hj₁ : j₁ ∈ J_leaf_slots) (j₂) (hj₂ : j₂ ∈ J_leaf_slots),
      (projLeaf j₁).get (Finset.mem_filter.mp hj₁).2 =
      (projLeaf j₂).get (Finset.mem_filter.mp hj₂).2 → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq; apply eSlot.injective
    have hfilter := (Finset.mem_filter.mp hj₁).2; have hmem_filter_right :=
      (Finset.mem_filter.mp hj₂).2
    have hopt : projLeaf j₁ = projLeaf j₂ := by
        rw [← Option.some_get hfilter, ← Option.some_get hmem_filter_right, heq]
    dsimp only [projLeaf] at hfilter hmem_filter_right hopt
    cases b
    · cases e1 : eSlot j₁ with
      | inl _ => rw [e1] at hfilter; cases hfilter
      | inr s1 => cases s1 with
        | inr _ => rw [e1] at hfilter; cases hfilter
        | inl i1 => cases e2 : eSlot j₂ with
          | inl _ => rw [e2] at hmem_filter_right; cases hmem_filter_right
          | inr s2 => cases s2 with
            | inr _ => rw [e2] at hmem_filter_right; cases hmem_filter_right
            | inl i2 =>
                rw [e1, e2] at hopt; rw [show i1 = i2 from Subtype.ext (Option.some.inj hopt)]
    · cases e1 : eSlot j₁ with
      | inr _ => rw [e1] at hfilter; cases hfilter
      | inl s1 => cases s1 with
        | inr _ => rw [e1] at hfilter; cases hfilter
        | inl i1 => cases e2 : eSlot j₂ with
          | inr _ => rw [e2] at hmem_filter_right; cases hmem_filter_right
          | inl s2 => cases s2 with
            | inr _ => rw [e2] at hmem_filter_right; cases hmem_filter_right
            | inl i2 =>
                rw [e1, e2] at hopt; rw [show i1 = i2 from Subtype.ext (Option.some.inj hopt)]
  have hJ2_inj : ∀ (j₁) (hj₁ : j₁ ∈ J_neg_slots) (j₂) (hj₂ : j₂ ∈ J_neg_slots),
      (projNeg j₁).get (Finset.mem_filter.mp hj₁).2 =
      (projNeg j₂).get (Finset.mem_filter.mp hj₂).2 → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq; apply eSlot.injective
    have hfilter := (Finset.mem_filter.mp hj₁).2; have hmem_filter_right :=
      (Finset.mem_filter.mp hj₂).2
    have hopt : projNeg j₁ = projNeg j₂ := by
        rw [← Option.some_get hfilter, ← Option.some_get hmem_filter_right, heq]
    dsimp only [projNeg] at hfilter hmem_filter_right hopt
    cases b
    · cases e1 : eSlot j₁ with
      | inl _ => rw [e1] at hfilter; cases hfilter
      | inr s1 => cases s1 with
        | inl _ => rw [e1] at hfilter; cases hfilter
        | inr i1 => cases e2 : eSlot j₂ with
          | inl _ => rw [e2] at hmem_filter_right; cases hmem_filter_right
          | inr s2 => cases s2 with
            | inl _ => rw [e2] at hmem_filter_right; cases hmem_filter_right
            | inr i2 => rw [e1, e2] at hopt; rw [Option.some.inj hopt]
    · cases e1 : eSlot j₁ with
      | inr _ => rw [e1] at hfilter; cases hfilter
      | inl s1 => cases s1 with
        | inl _ => rw [e1] at hfilter; cases hfilter
        | inr i1 => cases e2 : eSlot j₂ with
          | inr _ => rw [e2] at hmem_filter_right; cases hmem_filter_right
          | inl s2 => cases s2 with
            | inl _ => rw [e2] at hmem_filter_right; cases hmem_filter_right
            | inr i2 => rw [e1, e2] at hopt; rw [Option.some.inj hopt]
  have hJ1_card : J₁.card = J_leaf_slots.card := by
    symm
    refine Finset.card_bij (fun j hj => (projLeaf j).get (Finset.mem_filter.mp hj).2) ?_ hJ1_inj ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj,
        (Option.some_get _).symm⟩
    · intro idx hidx; obtain ⟨j, hj, hpj⟩ :=
        (Finset.mem_filter.mp hidx).2; exact ⟨j, hj, by simp [hpj]⟩
  have hJ2_card : J₂.card = J_neg_slots.card := by
    symm
    refine Finset.card_bij (fun j hj => (projNeg j).get (Finset.mem_filter.mp hj).2) ?_ hJ2_inj ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj,
        (Option.some_get _).symm⟩
    · intro idx hidx; obtain ⟨j, hj, hpj⟩ :=
        (Finset.mem_filter.mp hidx).2; exact ⟨j, hj, by simp [hpj]⟩
  have hprod1 : ∏ j ∈ J_leaf_slots, ((RSlot j).card : ℝ) =
      ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) := by
    refine Finset.prod_bij (fun j hj => (projLeaf j).get (Finset.mem_filter.mp hj).2)
      (fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, (Option.some_get _).symm⟩) hJ1_inj
      (fun idx hidx => by obtain ⟨j, hj, hpj⟩ :=
        (Finset.mem_filter.mp hidx).2; exact ⟨j, hj, by simp [hpj]⟩) ?_
    intro j hj; have hslot := (Finset.mem_filter.mp hj).2; dsimp only
      [projLeaf] at hslot
    cases b
    · cases e1 : eSlot j with
      | inl _ => rw [e1] at hslot; cases hslot
      | inr s => cases s with
        | inr _ => rw [e1] at hslot; cases hslot
        | inl idx =>
          have hget : (projLeaf j).get (Finset.mem_filter.mp hj).2 = idx.val :=
            Option.some.inj (by rw [Option.some_get]; dsimp only [projLeaf]; rw [e1])
          rw [hget, hRSlot_def j, e1]
    · cases e1 : eSlot j with
      | inr _ => rw [e1] at hslot; cases hslot
      | inl s => cases s with
        | inr _ => rw [e1] at hslot; cases hslot
        | inl idx =>
          have hget : (projLeaf j).get (Finset.mem_filter.mp hj).2 = idx.val :=
            Option.some.inj (by rw [Option.some_get]; dsimp only [projLeaf]; rw [e1])
          rw [hget, hRSlot_def j, e1]
  have hprod2 : ∏ j ∈ J_neg_slots, ((RSlot j).card : ℝ) =
      ∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ) := by
    refine Finset.prod_bij (fun j hj => (projNeg j).get (Finset.mem_filter.mp hj).2)
      (fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, (Option.some_get _).symm⟩) hJ2_inj
      (fun idx hidx => by obtain ⟨j, hj, hpj⟩ :=
        (Finset.mem_filter.mp hidx).2; exact ⟨j, hj, by simp [hpj]⟩) ?_
    intro j hj; have hslot := (Finset.mem_filter.mp hj).2; dsimp only
      [projNeg] at hslot
    cases b
    · cases e1 : eSlot j with
      | inl _ => rw [e1] at hslot; cases hslot
      | inr s => cases s with
        | inl _ => rw [e1] at hslot; cases hslot
        | inr idx =>
          have hget : (projNeg j).get (Finset.mem_filter.mp hj).2 = idx :=
            Option.some.inj (by rw [Option.some_get]; dsimp only [projNeg]; rw [e1])
          rw [hget, hRSlot_def j, e1]
    · cases e1 : eSlot j with
      | inr _ => rw [e1] at hslot; cases hslot
      | inl s => cases s with
        | inl _ => rw [e1] at hslot; cases hslot
        | inr idx =>
          have hget : (projNeg j).get (Finset.mem_filter.mp hj).2 = idx :=
            Option.some.inj (by rw [Option.some_get]; dsimp only [projNeg]; rw [e1])
          rw [hget, hRSlot_def j, e1]
  let P_leaf (w : Ω) : Prop := ∀ j : ↥J_leaf_slots,
    (match b with | true => aSlot (w, p₀) j.val | false => aSlot (p₀, w) j.val) =
      t ⟨j.val, (Finset.mem_filter.mp j.prop).1⟩
  let P_neg (w : Ω) : Prop := ∀ j : ↥J_neg_slots,
    (match b with | true => aSlot (p₀, w) j.val | false => aSlot (w, p₀) j.val) =
      t ⟨j.val, (Finset.mem_filter.mp j.prop).1⟩
  have hmatch_iff : ∀ w₁ w₂ : Ω,
      (∀ j : ↥J, aSlot (w₁, w₂) j.val = t j) ↔
      (if b then P_leaf w₁ ∧ P_neg w₂ else P_neg w₁ ∧ P_leaf w₂) := by
    intro w₁ w₂; cases b
    · have hleaf_indep : ∀ j : ↥J_leaf_slots, aSlot (w₁, w₂) j.val =
        aSlot (p₀, w₂) j.val := by
        intro ⟨j, hj⟩
        have hslot := (Finset.mem_filter.mp hj).2
        dsimp only [projLeaf] at hslot
        apply Subtype.ext; rw [haSlot_val_gen w₁ w₂ j, haSlot_val_gen p₀ w₂ j]
        cases e1 : eSlot j with
        | inl _ => rw [e1] at hslot; cases hslot
        | inr s =>
          cases s with
          | inr _ => rw [e1] at hslot; cases hslot
          | inl _ => rfl
      have hneg_indep : ∀ j : ↥J_neg_slots, aSlot (w₁, w₂) j.val =
          aSlot (w₁, p₀) j.val := by
        intro ⟨j, hj⟩
        have hslot := (Finset.mem_filter.mp hj).2
        dsimp only [projNeg] at hslot
        apply Subtype.ext; rw [haSlot_val_gen w₁ w₂ j, haSlot_val_gen w₁ p₀ j]
        cases e1 : eSlot j with
        | inl _ => rw [e1] at hslot; cases hslot
        | inr s =>
          cases s with
          | inl _ => rw [e1] at hslot; cases hslot
          | inr _ => rfl
      simp only [Bool.false_eq_true, ↓reduceIte]; constructor
      · intro h; refine ⟨fun j => ?_, fun j => ?_⟩
        · change aSlot (w₁, p₀) j.val =
            _; rw [← hneg_indep j]; exact h ⟨j.val, (Finset.mem_filter.mp j.prop).1⟩
        · change aSlot (p₀, w₂) j.val =
            _; rw [← hleaf_indep j]; exact h ⟨j.val, (Finset.mem_filter.mp j.prop).1⟩
      · rintro ⟨hn, hl⟩ ⟨j, hj⟩
        rw [hJ_part] at hj
        rcases Finset.mem_union.mp hj with hjl | hjn
        · rw [hleaf_indep ⟨j, hjl⟩]; exact hl ⟨j, hjl⟩
        · rw [hneg_indep ⟨j, hjn⟩]; exact hn ⟨j, hjn⟩
    · have hleaf_indep : ∀ j : ↥J_leaf_slots, aSlot (w₁, w₂) j.val =
        aSlot (w₁, p₀) j.val := by
        intro ⟨j, hj⟩
        have hslot := (Finset.mem_filter.mp hj).2
        dsimp only [projLeaf] at hslot
        apply Subtype.ext; rw [haSlot_val_gen w₁ w₂ j, haSlot_val_gen w₁ p₀ j]
        cases e1 : eSlot j with
        | inr _ => rw [e1] at hslot; cases hslot
        | inl s =>
          cases s with
          | inr _ => rw [e1] at hslot; cases hslot
          | inl _ => rfl
      have hneg_indep : ∀ j : ↥J_neg_slots, aSlot (w₁, w₂) j.val =
          aSlot (p₀, w₂) j.val := by
        intro ⟨j, hj⟩
        have hslot := (Finset.mem_filter.mp hj).2
        dsimp only [projNeg] at hslot
        apply Subtype.ext; rw [haSlot_val_gen w₁ w₂ j, haSlot_val_gen p₀ w₂ j]
        cases e1 : eSlot j with
        | inr _ => rw [e1] at hslot; cases hslot
        | inl s =>
          cases s with
          | inl _ => rw [e1] at hslot; cases hslot
          | inr _ => rfl
      simp only [↓reduceIte]; constructor
      · intro h; refine ⟨fun j => ?_, fun j => ?_⟩
        · change aSlot (w₁, p₀) j.val =
            _; rw [← hleaf_indep j]; exact h ⟨j.val, (Finset.mem_filter.mp j.prop).1⟩
        · change aSlot (p₀, w₂) j.val =
            _; rw [← hneg_indep j]; exact h ⟨j.val, (Finset.mem_filter.mp j.prop).1⟩
      · rintro ⟨hl, hn⟩ ⟨j, hj⟩
        rw [hJ_part] at hj
        rcases Finset.mem_union.mp hj with hjl | hjn
        · rw [hleaf_indep ⟨j, hjl⟩]; exact hl ⟨j, hjl⟩
        · rw [hneg_indep ⟨j, hjn⟩]; exact hn ⟨j, hjn⟩
  have hsum_filt : ∑ pair ∈ Finset.univ.filter (fun pair : Ω × Ω =>
      ∀ j : ↥J, aSlot pair j.val = t j),
        ν_res pair =
      ∑ q ∈ Q_supp, qWeight q *
        ((∑ w₁ ∈ (box1 q).filter (if b then P_leaf else P_neg), ν w₁) / W1 q) *
        ((∑ w₂ ∈ (box2 q).filter (if b then P_neg else P_leaf), ν w₂) / W2 q) := by
    have hrew : ∑ pair ∈ Finset.univ.filter (fun pair : Ω × Ω =>
        ∀ j : ↥J, aSlot pair j.val = t j),
          ν_res pair =
        ∑ w₁ : Ω, ∑ w₂ : Ω,
          if (if b then P_leaf w₁ ∧ P_neg w₂ else P_neg w₁ ∧
            P_leaf w₂) then ν_res (w₁, w₂) else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
      by_cases h : ∀ j : ↥J, aSlot (w₁, w₂) j.val = t j
      · rw [ite_eq_left h, ite_eq_left ((hmatch_iff w₁ w₂).mp h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h ((hmatch_iff w₁ w₂).mpr h')]
    rw [hrew]
    have hbi : ∑ w₁ : Ω, ∑ w₂ : Ω,
          (if (if b then P_leaf w₁ ∧ P_neg w₂ else P_neg w₁ ∧
            P_leaf w₂) then ν_res (w₁, w₂) else 0) =
        ∑ q ∈ Q_supp, ∑ w₁ ∈ (box1 q).filter (if b then P_leaf else P_neg),
          ∑ w₂ ∈ (box2 q).filter (if b then P_neg else P_leaf),
            qWeight q * (ν w₁ / W1 q) * (ν w₂ / W2 q) := by
      have hzero1 : ∀ w₁ : Ω, w₁ ∉ Q_supp.biUnion (fun q =>
          (box1 q).filter (if b then P_leaf else P_neg)) →
          ∑ w₂ : Ω,
            (if (if b then P_leaf w₁ ∧ P_neg w₂ else P_neg w₁ ∧
            P_leaf w₂) then ν_res (w₁, w₂) else 0) = 0 := by
        intro w₁ hnot; refine Finset.sum_eq_zero fun w₂ _ => ?_
        by_cases hp : if b then P_leaf w₁ ∧ P_neg w₂ else P_neg w₁ ∧ P_leaf w₂
        · rw [ite_eq_left hp, hν_res_def w₁ w₂]; refine ite_eq_right fun hr => hnot ?_
          refine Finset.mem_biUnion.mpr ⟨qFn w₁, hr.2.1,
            Finset.mem_filter.mpr ⟨hr.2.2.1, ?_⟩⟩
          cases b <;> exact hp.1
        · rw [ite_eq_right hp]
      rw [← Finset.sum_subset (Finset.subset_univ _) fun w₁ _ hw =>
        hzero1 w₁ hw, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun w₁ hw₁ => ?_
        have hw1b : w₁ ∈ box1 q := (Finset.mem_filter.mp hw₁).1
        have hw1p := (Finset.mem_filter.mp hw₁).2
        have hqw1 : qFn w₁ = q := by
            rw [hbox1_def q] at hw1b; exact (Finset.mem_filter.mp hw1b).2.2
        change leafPair2 S w₁ = q at hqw1
        have hzero2 : ∀ w₂ : Ω, w₂ ∉ (box2 q).filter (if b then P_neg else P_leaf) →
            (if (if b then P_leaf w₁ ∧ P_neg w₂ else P_neg w₁ ∧
              P_leaf w₂) then ν_res (w₁, w₂) else 0) = 0 := by
          intro w₂ hnot
          by_cases hp : if b then P_leaf w₁ ∧ P_neg w₂ else P_neg w₁ ∧ P_leaf w₂
          · rw [ite_eq_left hp, hν_res_def w₁ w₂]; refine ite_eq_right fun hr => hnot ?_
            have hr2 : w₂ ∈ box2 q := by simpa [hqw1] using hr.2.2.2
            refine Finset.mem_filter.mpr ⟨hr2, ?_⟩; cases b <;> exact hp.2
          · rw [ite_eq_right hp]
        rw [← Finset.sum_subset (Finset.subset_univ _) fun w₂ _ hw => hzero2 w₂ hw]
        refine Finset.sum_congr rfl fun w₂ hw₂ => ?_
        have hw2b : w₂ ∈ box2 q := (Finset.mem_filter.mp hw₂).1
        have hw2p := (Finset.mem_filter.mp hw₂).2
        have hqw2 : qFn w₂ = q := by
            rw [hbox2_def q] at hw2b; exact (Finset.mem_filter.mp hw2b).2.2
        change leafPair2 S w₂ = q at hqw2
        have hpairP : if b then P_leaf w₁ ∧ P_neg w₂ else P_neg w₁ ∧ P_leaf w₂ := by
            cases b <;> exact ⟨hw1p, hw2p⟩
        rw [ite_eq_left hpairP, hν_res_def w₁ w₂]
        have hcond : leafPair2 S w₁ = leafPair2 S w₂ ∧ leafPair2 S w₁ ∈ Q_supp ∧
            w₁ ∈ box1 (leafPair2 S w₁) ∧ w₂ ∈ box2 (leafPair2 S w₁) :=
          ⟨hqw1.trans hqw2.symm, hqw1 ▸ hq, hqw1 ▸ hw1b, hqw1 ▸ hw2b⟩
        rw [ite_eq_left hcond, hqw1]
      · intro q₁ _ q₂ _ hne; exact disjoint_left.mpr fun w hslot hmem_filter_right => by
          have hb1 := (Finset.mem_filter.mp hslot).1; have hb2 :=
            (Finset.mem_filter.mp hmem_filter_right).1
          rw [hbox1_def q₁] at hb1; rw [hbox1_def q₂] at hb2
          exact hne ((Finset.mem_filter.mp hb1).2.2.symm.trans (Finset.mem_filter.mp hb2).2.2)
    rw [hbi]; refine Finset.sum_congr rfl fun q _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_div]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
  have hP_leaf_det : ∀ w₁ w₂ : Ω, P_leaf w₁ → P_leaf w₂ →
      ∀ idx : ↥J₁, leafPair2 J₁ w₁ idx = leafPair2 J₁ w₂ idx := by
    intro w₁ w₂ hw₁ hw₂ ⟨idx, hIndex⟩
    obtain ⟨j, hj, hpj⟩ := (Finset.mem_filter.mp hIndex).2
    have hval := congrArg Subtype.val ((hw₁ ⟨j, hj⟩).trans (hw₂ ⟨j, hj⟩).symm)
    apply Subtype.ext; dsimp only [projLeaf] at hpj
    cases b
    · cases e1 : eSlot j with
      | inl _ => rw [e1] at hpj; cases hpj
      | inr s => cases s with
        | inr _ => rw [e1] at hpj; cases hpj
        | inl idx' =>
          rw [e1] at hpj; have hidx_eq : idx'.val = idx := Option.some.inj hpj
          have hfilter := haSlot_val_gen p₀ w₁ j; have hmem_filter_right :=
              haSlot_val_gen p₀ w₂ j; rw [e1] at hfilter hmem_filter_right
          have heq_g := hfilter.symm.trans (hval.trans hmem_filter_right)
          subst hidx_eq
          dsimp only [leafPair2]; rcases idx' with ⟨⟨c, idx''⟩, _⟩; cases c <;> exact heq_g
    · cases e1 : eSlot j with
      | inr _ => rw [e1] at hpj; cases hpj
      | inl s => cases s with
        | inr _ => rw [e1] at hpj; cases hpj
        | inl idx' =>
          rw [e1] at hpj; have hidx_eq : idx'.val = idx := Option.some.inj hpj
          have hfilter := haSlot_val_gen w₁ p₀ j; have hmem_filter_right :=
              haSlot_val_gen w₂ p₀ j; rw [e1] at hfilter hmem_filter_right
          have heq_g := hfilter.symm.trans (hval.trans hmem_filter_right)
          subst hidx_eq
          dsimp only [leafPair2]; rcases idx' with ⟨⟨c, idx''⟩, _⟩; cases c <;> exact heq_g
  have hleaf_fac : ∀ q ∈ Q_supp,
      (if b then (∑ w₁ ∈ (box1 q).filter P_leaf, ν w₁) / W1 q
       else (∑ w₂ ∈ (box2 q).filter P_leaf, ν w₂) / W2 q) ≤
      c₁⁻¹ * (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) /
        ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) := by
    intro q hq; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p_q, hpqA, hpqq, hW2ge⟩ := hW2_ge q hq
      obtain ⟨hpqF, _, hpqv⟩ := hA_spec p_q hpqA
      exact resample_leaf_core hW₁ hW₂ hEne hEsub hk π hK2 hθ1 hθ_lb hsmall hc₁_pos
        S J₁ hJ1_disjS F hF_sub hη_ge q i₂ v₀ (box2 q) (W2 q) p_q P_leaf hP_leaf_det
        (fun w hw => by rw [hbox2_def q] at hw; exact ⟨(Finset.mem_filter.mp hw).1,
          (Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).2.2⟩)
        hF_clip2 hpqv hpqq hW2ge
    · simp only [↓reduceIte]
      obtain ⟨p_q, hpqA, hpqq, hW1ge⟩ := hW1_ge q hq
      obtain ⟨hpqF, hpqu, _⟩ := hA_spec p_q hpqA
      exact resample_leaf_core hW₁ hW₂ hEne hEsub hk π hK2 hθ1 hθ_lb hsmall hc₁_pos
        S J₁ hJ1_disjS F hF_sub hη_ge q i₁ u₀ (box1 q) (W1 q) p_q P_leaf hP_leaf_det
        (fun w hw => by rw [hbox1_def q] at hw; exact ⟨(Finset.mem_filter.mp hw).1,
          (Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).2.2⟩)
        hF_clip1 hpqu hpqq hW1ge
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hW1pos : (0 : ℝ) < (W₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)
  have hW2pos : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)
  have hprodJ1_pos : 0 < ∏ idx ∈ J₁,
      ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) :=
    Finset.prod_pos fun idx _ =>
      by cases h : leafType2 false idx <;> simp [binaryAlphabet, hW1pos, hW2pos]
  have hprodJ2_pos : 0 < ∏ idx ∈ J₂,
      ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ) :=
    Finset.prod_pos fun idx _ =>
      by cases h : negType2 false idx <;> simp [binaryAlphabet, hW1pos, hW2pos]
  have hc1_inv : c₁⁻¹ = 8 / ρ_ev := by rw [hc₁_def]; field_simp
  have hc1_ge1 : (1 : ℝ) ≤ 8 / ρ_ev := by
    have hρ_le1 : ρ_ev ≤ 1 :=
        hF_mass.trans ((Finset.sum_le_univ_sum_of_nonneg hν_nn).trans_eq hν_sum)
    rw [one_le_div hρ_pos]; linarith
  have hqW_sum : ∑ q ∈ Q_supp, qWeight q = 1 := by
    simp_rw [hqW_def]; rw [← Finset.sum_div, hQ_def,
      Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem _ hw) ν,
      ← hZ_def, div_self hZ_pos.ne']
  have hqW_nn : ∀ q ∈ Q_supp, 0 ≤ qWeight q := fun q _ => by
    rw [hqW_def]; exact div_nonneg (Finset.sum_nonneg fun _ _ => hν_nn _) hZ_pos.le
  rw [hsum_filt, hJ_prod, hprod1, hprod2]
  rcases J₂.eq_empty_or_nonempty with hJ2e | hJ2ne
  · have hJ2card0 : J₂.card = 0 := by rw [hJ2e, Finset.card_empty]
    have hJ1_eq_J : J₁.card = J.card := by omega
    have hJ1_pos : 1 ≤ J₁.card := by have := Finset.card_pos.mpr hJne; omega
    have hprod2_one : ∏ idx ∈ J₂,
        ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ) = 1 :=
        by
      rw [hJ2e, Finset.prod_empty]
    have hneg_le1 : ∀ q ∈ Q_supp,
        (if b then (∑ w₂ ∈ (box2 q).filter P_neg, ν w₂) / W2 q
         else (∑ w₁ ∈ (box1 q).filter P_neg, ν w₁) / W1 q) ≤ 1 := by
      intro q hq; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨p_q, _, _, hslot⟩ := hW1_ge q hq
        have hw1p : 0 < W1 q := lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p_q))
          hslot
        rw [div_le_one hw1p, hW1_def q]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hν_nn _
      · simp only [↓reduceIte]
        obtain ⟨p_q, _, _, hmem_filter_right⟩ := hW2_ge q hq
        have hw2p : 0 < W2 q := lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p_q))
          hmem_filter_right
        rw [div_le_one hw2p, hW2_def q]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hν_nn _
    have hterm : ∀ q ∈ Q_supp,
        qWeight q *
          ((∑ w₁ ∈ (box1 q).filter (if b then P_leaf else P_neg), ν w₁) / W1 q) *
          ((∑ w₂ ∈ (box2 q).filter (if b then P_neg else P_leaf), ν w₂) / W2 q) ≤
        qWeight q * (c₁⁻¹ * (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) /
          ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) := by
      intro q hq; have hl := hleaf_fac q hq; have hn := hneg_le1 q hq
      obtain ⟨p_q1, _, _, hslot⟩ := hW1_ge q hq; obtain ⟨p_q2, _, _,
        hmem_filter_right⟩ := hW2_ge q hq
      have hw1p : 0 < W1 q := lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p_q1))
        hslot
      have hw2p : 0 < W2 q := lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p_q2))
        hmem_filter_right
      have hfac_nn : 0 ≤ c₁⁻¹ * (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) /
          ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) :=
        div_nonneg (mul_nonneg (inv_nonneg.mpr hc₁_pos.le) (Real.rpow_pos_of_pos hKpos _).le)
          hprodJ1_pos.le
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hl hn ⊢
        have hnn2' : 0 ≤ (∑ w₂ ∈ (box2 q).filter P_leaf, ν w₂) / W2 q :=
          div_nonneg (Finset.sum_nonneg fun _ _ => hν_nn _) hw2p.le
        calc qWeight q * ((∑ w₁ ∈ (box1 q).filter P_neg, ν w₁) / W1 q) *
              ((∑ w₂ ∈ (box2 q).filter P_leaf, ν w₂) / W2 q)
            ≤ qWeight q * 1 * _ := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hn hl hnn2' zero_le_one) (hqW_nn q hq)
          _ = _ := by ring
      · simp only [↓reduceIte] at hl hn ⊢
        have hnn2' : 0 ≤ (∑ w₂ ∈ (box2 q).filter P_neg, ν w₂) / W2 q :=
          div_nonneg (Finset.sum_nonneg fun _ _ => hν_nn _) hw2p.le
        calc qWeight q * ((∑ w₁ ∈ (box1 q).filter P_leaf, ν w₁) / W1 q) *
              ((∑ w₂ ∈ (box2 q).filter P_neg, ν w₂) / W2 q)
            ≤ qWeight q * _ * 1 := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hl hn hnn2' hfac_nn) (hqW_nn q hq)
          _ = _ := by ring
    calc ∑ q ∈ Q_supp, _
        ≤ ∑ q ∈
          Q_supp, qWeight q * (c₁⁻¹ * (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) /
            ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) :=
              Finset.sum_le_sum hterm
      _ = (∑ q ∈ Q_supp, qWeight q) *
          (c₁⁻¹ * (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) /
            ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) :=
              (Finset.sum_mul ..).symm
      _ = c₁⁻¹ * (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) /
            ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) := by
              rw [hqW_sum, one_mul]
      _ ≤ (8 / ρ_ev) ^ 3 * (K : ℝ) ^ J.card /
            ((∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) *
             (∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ))) := by
          rw [hprod2_one, mul_one, hc1_inv]
          refine div_le_div_of_nonneg_right ?_ hprodJ1_pos.le
          have hpow_c : 8 / ρ_ev ≤ (8 / ρ_ev) ^ 3 := by
            have hsq : (1 : ℝ) ≤ (8 / ρ_ev) ^ 2 := by nlinarith only [hc1_ge1]
            nlinarith only [hc1_ge1, hsq]
          have hpow_K : (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) ≤
              (K : ℝ) ^ J.card := by
            rw [← Real.rpow_natCast, ← hJ1_eq_J]
            refine Real.rpow_le_rpow_of_exponent_le hKge1 ?_
            have hcardJ₁_one : (1 : ℝ) ≤ (J₁.card : ℝ) := by exact_mod_cast hJ1_pos
            linarith
          exact mul_le_mul hpow_c hpow_K (Real.rpow_pos_of_pos hKpos _).le (by positivity)
  · have hJ2_pos : 1 ≤ J₂.card := Finset.card_pos.mpr hJ2ne
    have ha2_ex : ∃ a₂ : (idx : ↥J₂) →
        ↥(binaryAlphabet W₁ W₂ (negType2 false idx.val)),
        ∀ w : Ω, P_neg w → ∀ idx : ↥J₂,
          neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ (if b then i₂ else i₁) false w).val
            idx.val = a₂ idx := by
      let pickJ (idx : ↥J₂) : {j : Fin rSlot // j ∈ J_neg_slots ∧
          projNeg j = some idx.val} :=
        let h :=
            (Finset.mem_filter.mp idx.prop).2; ⟨Classical.choose h, Classical.choose_spec h⟩
      refine ⟨fun idx =>
        ⟨(t ⟨(pickJ idx).val, (Finset.mem_filter.mp (pickJ idx).prop.1).1⟩).val, ?_⟩,
        fun w hw idx => ?_⟩
      · have hpj := (pickJ idx).prop.2
        have hmem := (t ⟨(pickJ idx).val, (Finset.mem_filter.mp (pickJ idx).prop.1).1⟩).prop
        dsimp only [projNeg] at hpj
        cases b
        · cases e1 : eSlot (pickJ idx).val with
          | inl _ => rw [e1] at hpj; cases hpj
          | inr s => cases s with
            | inl _ => rw [e1] at hpj; cases hpj
            | inr i' =>
              rw [e1] at hpj; have hi : i' = idx.val := Option.some.inj hpj
              have hR_eq : RSlot (pickJ idx).val =
                  binaryAlphabet W₁ W₂ (negType2 false idx.val) := by
                rw [hRSlot_def, e1, hi]
              exact hR_eq ▸ hmem
        · cases e1 : eSlot (pickJ idx).val with
          | inr _ => rw [e1] at hpj; cases hpj
          | inl s => cases s with
            | inl _ => rw [e1] at hpj; cases hpj
            | inr i' =>
              rw [e1] at hpj; have hi : i' = idx.val := Option.some.inj hpj
              have hR_eq : RSlot (pickJ idx).val =
                  binaryAlphabet W₁ W₂ (negType2 false idx.val) := by
                rw [hRSlot_def, e1, hi]
              exact hR_eq ▸ hmem
      · have heq := congrArg Subtype.val (hw ⟨(pickJ idx).val, (pickJ idx).prop.1⟩)
        have hpj := (pickJ idx).prop.2; dsimp only [projNeg] at hpj; apply Subtype.ext
        cases b
        · cases e1 : eSlot (pickJ idx).val with
          | inl _ => rw [e1] at hpj; cases hpj
          | inr s => cases s with
            | inl _ => rw [e1] at hpj; cases hpj
            | inr i' =>
              rw [e1] at hpj; have hi : i' = idx.val := Option.some.inj hpj
              have hfilter := haSlot_val_gen w p₀ (pickJ idx).val; rw [e1] at hfilter
              exact (congrArg (fun i =>
                (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₁ false w).val i).val)
                  hi.symm).trans
                (hfilter.symm.trans heq)
        · cases e1 : eSlot (pickJ idx).val with
          | inr _ => rw [e1] at hpj; cases hpj
          | inl s => cases s with
            | inl _ => rw [e1] at hpj; cases hpj
            | inr i' =>
              rw [e1] at hpj; have hi : i' = idx.val := Option.some.inj hpj
              have hfilter := haSlot_val_gen p₀ w (pickJ idx).val; rw [e1] at hfilter
              exact (congrArg (fun i =>
                (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₂ false w).val i).val)
                  hi.symm).trans
                (hfilter.symm.trans heq)
    have hQ_p₀ : leafPair2 S p₀ ∈ Q_supp := by
        rw [hQ_def]; exact Finset.mem_image_of_mem _ hp₀A
    have hneg_sum : ∑ q ∈ Q_supp, qWeight q *
          (if b then (∑ w₂ ∈ (box2 q).filter P_neg, ν w₂) / W2 q
           else (∑ w₁ ∈ (box1 q).filter P_neg, ν w₁) / W1 q) ≤
        c₁⁻¹ ^ 2 * (K : ℝ) ^ (0.13 : ℝ) /
          ∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ) := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at ha2_ex ⊢
        exact resample_neg_sum_core hW₁ hW₂ hEne hEsub hk π hK2 hθ hθ1 hρ_lb hθ_lb hsmall
          hneg_fac hc₁_pos i₁ i₂ S F hF_sub hη_ge hF_clip1 hF_clip2 hF_loss1 hF_loss2
          p₀ A_uv hp₀A hA_spec Z_uv hZ_ge Q_supp hQ_p₀ qWeight hqW_def
          J₂ P_neg i₁ (Or.inl rfl) u₀ box1 W1 (fun q _ => hbox1_def q)
          (fun q hq => by
            obtain ⟨p_q, hpqA, hpqq, hge⟩ := hW1_ge q hq
            exact ⟨p_q, hpqA, hpqq, (hA_spec p_q hpqA).2.1, hge⟩) ha2_ex
      · simp only [↓reduceIte] at ha2_ex ⊢
        exact resample_neg_sum_core hW₁ hW₂ hEne hEsub hk π hK2 hθ hθ1 hρ_lb hθ_lb hsmall
          hneg_fac hc₁_pos i₁ i₂ S F hF_sub hη_ge hF_clip1 hF_clip2 hF_loss1 hF_loss2
          p₀ A_uv hp₀A hA_spec Z_uv hZ_ge Q_supp hQ_p₀ qWeight hqW_def
          J₂ P_neg i₂ (Or.inr rfl) v₀ box2 W2 (fun q _ => hbox2_def q)
          (fun q hq => by
            obtain ⟨p_q, hpqA, hpqq, hge⟩ := hW2_ge q hq
            exact ⟨p_q, hpqA, hpqq, (hA_spec p_q hpqA).2.2, hge⟩) ha2_ex
    have hcomb : ∑ q ∈ Q_supp, qWeight q *
          ((∑ w₁ ∈ (box1 q).filter (if b then P_leaf else P_neg), ν w₁) / W1 q) *
          ((∑ w₂ ∈ (box2 q).filter (if b then P_neg else P_leaf), ν w₂) / W2 q) ≤
        (c₁⁻¹ * (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) /
          ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) *
        (∑ q ∈ Q_supp, qWeight q *
          (if b then (∑ w₂ ∈ (box2 q).filter P_neg, ν w₂) / W2 q
           else (∑ w₁ ∈ (box1 q).filter P_neg, ν w₁) / W1 q)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
      have hl := hleaf_fac q hq
      obtain ⟨p_q1, _, _, hslot⟩ := hW1_ge q hq; obtain ⟨p_q2, _, _,
        hmem_filter_right⟩ := hW2_ge q hq
      have hw1p : 0 < W1 q := lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p_q1))
        hslot
      have hw2p : 0 < W2 q := lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p_q2))
        hmem_filter_right
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
        have hn1 : 0 ≤ qWeight q * ((∑ w₁ ∈ (box1 q).filter P_neg, ν w₁) / W1 q) :=
          mul_nonneg (hqW_nn q hq) (div_nonneg (Finset.sum_nonneg fun _ _ => hν_nn _) hw1p.le)
        calc qWeight q * ((∑ w₁ ∈ (box1 q).filter P_neg, ν w₁) / W1 q) *
              ((∑ w₂ ∈ (box2 q).filter P_leaf, ν w₂) / W2 q)
            ≤ qWeight q * ((∑ w₁ ∈ (box1 q).filter P_neg, ν w₁) / W1 q) * _ :=
              mul_le_mul_of_nonneg_left hl hn1
          _ = _ := by ring
      · simp only [↓reduceIte] at hl ⊢
        have hn2 : 0 ≤ qWeight q * ((∑ w₂ ∈ (box2 q).filter P_neg, ν w₂) / W2 q) :=
          mul_nonneg (hqW_nn q hq) (div_nonneg (Finset.sum_nonneg fun _ _ => hν_nn _) hw2p.le)
        calc qWeight q * ((∑ w₁ ∈ (box1 q).filter P_leaf, ν w₁) / W1 q) *
              ((∑ w₂ ∈ (box2 q).filter P_neg, ν w₂) / W2 q)
            = (qWeight q * ((∑ w₂ ∈ (box2 q).filter P_neg, ν w₂) / W2 q)) *
              ((∑ w₁ ∈ (box1 q).filter P_leaf, ν w₁) / W1 q) := by ring
          _ ≤ (qWeight q * ((∑ w₂ ∈ (box2 q).filter P_neg, ν w₂) / W2 q)) * _ :=
              mul_le_mul_of_nonneg_left hl hn2
          _ = _ := by ring
    calc ∑ q ∈ Q_supp, _
        ≤ (c₁⁻¹ * (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) /
            ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) *
          (c₁⁻¹ ^ 2 * (K : ℝ) ^ (0.13 : ℝ) /
            ∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)) :=
          hcomb.trans
            (mul_le_mul_of_nonneg_left hneg_sum (div_nonneg (by positivity) hprodJ1_pos.le))
      _ = (8 / ρ_ev) ^ 3 * (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.14) /
            ((∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) *
             (∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ))) := by
          have hKadd : (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) *
              (K : ℝ) ^ (0.13 : ℝ) =
              (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.14) := by
            rw [← Real.rpow_add hKpos]; congr 1; ring
          rw [div_mul_div_comm, hc1_inv]; congr 1
          calc 8 / ρ_ev * (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) *
                ((8 / ρ_ev) ^ 2 * (K : ℝ) ^ (0.13 : ℝ))
              = (8 / ρ_ev) ^ 3 * ((K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) *
                (K : ℝ) ^ (0.13 : ℝ)) := by ring
            _ = _ := by rw [hKadd]
      _ ≤ (8 / ρ_ev) ^ 3 * (K : ℝ) ^ J.card /
            ((∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) *
             (∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ))) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (mul_pos hprodJ1_pos hprodJ2_pos).le
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le hKge1 ?_
          have hcardR : (J.card : ℝ) = (J₁.card : ℝ) + (J₂.card : ℝ) := by
            have : J.card = J₁.card + J₂.card := by omega
            exact_mod_cast this
          have h2ge1 : (1 : ℝ) ≤ (J₂.card : ℝ) := by exact_mod_cast hJ2_pos
          linarith

/-- Resampling capture witness: given a positive-mass collision event `F ⊆ goodTop2` where `i₁
≠ i₂` share the clipped maximizer `S` and have loss `< 0.11`, produces an edge `e ∈ E''` whose
difference `(π i₁ e).1 - (π i₂ e).1` admits a `HasTwoAlphabetWitness` with
  constant `(8 / ρ_ev)^3`,
error `ballOn F₀ (4 * 2^L * r₀)`, and at most `4 * 2^L` slots. -/
theorem resample_two_alphabet_witness {W₁ W₂ F₀ : Finset G} {r₀ : ℕ}
    {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    (hπerr : ∀ (i : Fin k) (e : ↥E''),
      (e.val.1 + e.val.2) - ((π i e).val.1 + (π i e).val.2) ∈ ballOn F₀ r₀)
    {l L : ℕ} (hlL : l < L) {σ₁ σ₂ : Shape2 k l}
    {K : ℕ} (hK2 : 2 ≤ K) {θ δ η ε : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hρ_lb : (K : ℝ) ^ (-ε) ≤ (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)))
    (hθ_lb : (K : ℝ) ^ (-ε) ≤ θ)
    (hsmall : 20 * η + 6 * δ + 4 * ε ≤ 0.01)
    (hneg_fac : θ⁻¹ * ((E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)) * θ)⁻¹ ^
      (3 * 2 ^ (l + 1) - 2) ≤ (K : ℝ) ^ (0.01 : ℝ))
    (i₁ i₂ : Fin k) (S : Finset (Leaf2 (l + 1)))
    (F : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (hF_sub : F ⊆ goodTop2 hEsub π l σ₁ σ₂ K θ δ)
    (hη_ge : ∀ p ∈ F, ∀ J : Finset (Leaf2 (l + 1)),
      leafRefLog W₁ W₂ K J - η ≤ hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ∧
      hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ≤ leafRefLog W₁ W₂ K J + η)
    (hF_clip1 : ∀ p ∈ F, clippedMaxTop2 hEsub π K false i₁ p = S)
    (hF_clip2 : ∀ p ∈ F, clippedMaxTop2 hEsub π K false i₂ p = S)
    (hF_loss1 : ∀ p ∈ F, lossTop2 hEsub π K i₁ p < 0.11)
    (hF_loss2 : ∀ p ∈ F, lossTop2 hEsub π K i₂ p < 0.11)
    {ρ_ev : ℝ} (hρ_pos : 0 < ρ_ev)
    (hF_mass : ρ_ev ≤ ∑ p ∈ F, nuTop hEsub π l σ₁ σ₂ p) :
    ∃ e : ↥E'', ∃ n₁p n₂p n₁m n₂m : ℕ, n₁p + n₂p + n₁m + n₂m ≤
      4 * 2 ^ L ∧
      HasTwoAlphabetWitness W₁ W₂ K (ballOn F₀ (4 * 2 ^ L * r₀)) ((8 / ρ_ev) ^ 3)
        n₁p n₂p n₁m n₂m ((π i₁ e).val.1 - (π i₂ e).val.1) := by
  classical
  let Ω := ↥(ValidPair2 hEsub π l σ₁ σ₂)
  let ν := nuTop hEsub π l σ₁ σ₂
  have hν_pos := nuTop_pos hEne hEsub hk π l σ₁ σ₂
  have hν_nn : ∀ p : Ω, 0 ≤ ν p := fun p => (hν_pos p).le
  have hν_sum := nuTop_sum hEne hEsub hk π l σ₁ σ₂
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  let uFn : Ω → ↥(binaryAlphabet W₁ W₂ false) := outAtTop hEsub π false i₁
  let vFn : Ω → ↥(binaryAlphabet W₁ W₂ false) := outAtTop hEsub π false i₂
  let qFn := leafPair2 (hEsub := hEsub) (π := π) (σ₁ := σ₁) (σ₂ := σ₂) S
  -- 1. Heavy-fibre pruning (`c₁ = ρ_ev / 8`).
  let c₁ : ℝ := ρ_ev / 8
  have hc₁_pos : 0 < c₁ := by positivity
  let F_light1 := F.filter fun p =>
    ∑ u ∈ F.filter (fun u => (uFn u, qFn u) = (uFn p, qFn p)), ν u <
      c₁ * fibreMass ν (fun w => (uFn w, qFn w)) p
  let F_light2 := F.filter fun p =>
    ∑ u ∈ F.filter (fun u => (vFn u, qFn u) = (vFn p, qFn p)), ν u <
      c₁ * fibreMass ν (fun w => (vFn w, qFn w)) p
  have hl1 := heavy_fibre_prune ν hν_nn hν_sum F (fun w => (uFn w, qFn w)) c₁ hc₁_pos.le
  have hl2 := heavy_fibre_prune ν hν_nn hν_sum F (fun w => (vFn w, qFn w)) c₁ hc₁_pos.le
  let F' := F \ (F_light1 ∪ F_light2)
  have hF'_mass : (3 / 4 : ℝ) * ρ_ev ≤ ∑ p ∈ F', ν p := by
    have hsub : F ⊆ F' ∪ (F_light1 ∪ F_light2) := fun p hp => by
      by_cases h : p ∈ F_light1 ∪ F_light2
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hν_nn p
    have hright := sum_union_le_nonneg (s₁ := F') (s₂ := F_light1 ∪ F_light2) hν_nn
    have hsum' := sum_union_le_nonneg (s₁ := F_light1) (s₂ := F_light2) hν_nn
    dsimp only [F_light1, F_light2] at hright hsum'
    dsimp only [c₁] at hl1 hl2 hright hsum'; linarith
  let F'_light := F'.filter fun p =>
    ∑ u ∈ F'.filter (fun u => (uFn u, vFn u) = (uFn p, vFn p)), ν u <
      c₁ * fibreMass ν (fun w => (uFn w, vFn w)) p
  have hl3 := heavy_fibre_prune ν hν_nn hν_sum F' (fun w => (uFn w, vFn w)) c₁ hc₁_pos.le
  let F'' := F' \ F'_light
  have hF''_mass : (5 / 8 : ℝ) * ρ_ev ≤ ∑ p ∈ F'', ν p := by
    have hsub : F' ⊆ F'' ∪ F'_light := fun p hp => by
      by_cases h : p ∈ F'_light
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hν_nn p
    have hright := sum_union_le_nonneg (s₁ := F'') (s₂ := F'_light) hν_nn
    dsimp only [F'_light] at hright
    dsimp only [c₁] at hl3 hright; linarith
  have hF''_ne : F''.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hF''_mass
    linarith
  obtain ⟨p₀, hp₀''⟩ := hF''_ne
  have hp₀' : p₀ ∈ F' := (Finset.mem_sdiff.mp hp₀'').1
  have hp₀F : p₀ ∈ F := (Finset.mem_sdiff.mp hp₀').1
  let e₀ : ↥E'' := inPairTop hEsub π p₀
  let u₀ : ↥(binaryAlphabet W₁ W₂ false) := uFn p₀
  let v₀ : ↥(binaryAlphabet W₁ W₂ false) := vFn p₀
  have hu₀_eq : u₀.val = (π i₁ e₀).val.1 := rfl
  have hv₀_eq : v₀.val = (π i₂ e₀).val.1 := rfl
  -- 2. Define the resampling distribution `ν_res` on `Ω × Ω` conditioned at `(u₀, v₀)`.
  let A_uv := F'.filter fun w => (uFn w, vFn w) = (uFn p₀, vFn p₀)
  let Z_uv : ℝ := ∑ w ∈ A_uv, ν w
  have hZ_ge : c₁ * fibreMass ν (fun w => (uFn w, vFn w)) p₀ ≤ Z_uv := by
    have hnot : p₀ ∉ F'_light := (Finset.mem_sdiff.mp hp₀'').2
    by_contra hlt; rw [not_le] at hlt
    exact hnot (Finset.mem_filter.mpr ⟨hp₀', hlt⟩)
  have hZ_pos : 0 < Z_uv := lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p₀)) hZ_ge
  let Q_supp := A_uv.image qFn
  let box1 (q : _) := F.filter fun w => uFn w = u₀ ∧ qFn w = q
  let box2 (q : _) := F.filter fun w => vFn w = v₀ ∧ qFn w = q
  let W1 (q : _) : ℝ := ∑ w ∈ box1 q, ν w
  let W2 (q : _) : ℝ := ∑ w ∈ box2 q, ν w
  have hW1_ge : ∀ q ∈ Q_supp, ∃ p_q ∈ A_uv, qFn p_q = q ∧
      c₁ * fibreMass ν (fun w => (uFn w, qFn w)) p_q ≤ W1 q := by
    intro q hq
    obtain ⟨p_q, hpq, rfl⟩ := Finset.mem_image.mp hq
    have hpq' : p_q ∈ F' := (Finset.mem_filter.mp hpq).1
    have hpqF : p_q ∈ F := (Finset.mem_sdiff.mp hpq').1
    have hu_eq : uFn p_q = u₀ := (Prod.mk.inj (Finset.mem_filter.mp hpq).2).1
    have hnot1 : p_q ∉ F_light1 := fun h =>
      (Finset.mem_sdiff.mp hpq').2 (Finset.mem_union_left _ h)
    have hge : c₁ * fibreMass ν (fun w => (uFn w, qFn w)) p_q ≤
        ∑ w ∈ F.filter (fun w => (uFn w, qFn w) = (uFn p_q, qFn p_q)), ν w := by
      by_contra hlt; rw [not_le] at hlt
      exact hnot1 (Finset.mem_filter.mpr ⟨hpqF, hlt⟩)
    have heq_box : F.filter (fun w => (uFn w, qFn w) = (uFn p_q, qFn p_q)) = box1 (qFn p_q) := by
      ext w; simp [box1, hu_eq]
    rw [heq_box] at hge
    exact ⟨p_q, hpq, rfl, hge⟩
  have hW2_ge : ∀ q ∈ Q_supp, ∃ p_q ∈ A_uv, qFn p_q = q ∧
      c₁ * fibreMass ν (fun w => (vFn w, qFn w)) p_q ≤ W2 q := by
    intro q hq
    obtain ⟨p_q, hpq, rfl⟩ := Finset.mem_image.mp hq
    have hpq' : p_q ∈ F' := (Finset.mem_filter.mp hpq).1
    have hpqF : p_q ∈ F := (Finset.mem_sdiff.mp hpq').1
    have hv_eq : vFn p_q = v₀ := (Prod.mk.inj (Finset.mem_filter.mp hpq).2).2
    have hnot2 : p_q ∉ F_light2 := fun h =>
      (Finset.mem_sdiff.mp hpq').2 (Finset.mem_union_right _ h)
    have hge : c₁ * fibreMass ν (fun w => (vFn w, qFn w)) p_q ≤
        ∑ w ∈ F.filter (fun w => (vFn w, qFn w) = (vFn p_q, qFn p_q)), ν w := by
      by_contra hlt; rw [not_le] at hlt
      exact hnot2 (Finset.mem_filter.mpr ⟨hpqF, hlt⟩)
    have heq_box : F.filter (fun w => (vFn w, qFn w) = (vFn p_q, qFn p_q)) = box2 (qFn p_q) := by
      ext w; simp [box2, hv_eq]
    rw [heq_box] at hge
    exact ⟨p_q, hpq, rfl, hge⟩
  let qWeight (q : _) : ℝ := (∑ w ∈ A_uv.filter (fun w => qFn w = q), ν w) / Z_uv
  let ν_res (pair : Ω × Ω) : ℝ :=
    if h : qFn pair.1 = qFn pair.2 ∧ qFn pair.1 ∈ Q_supp ∧
        pair.1 ∈ box1 (qFn pair.1) ∧ pair.2 ∈ box2 (qFn pair.1) then
      qWeight (qFn pair.1) * (ν pair.1 / W1 (qFn pair.1)) * (ν pair.2 / W2 (qFn pair.1))
    else 0
  have hν_res_nn : ∀ pair : Ω × Ω, 0 ≤ ν_res pair := by
    intro ⟨w₁, w₂⟩; dsimp only [ν_res]; split_ifs with h
    · obtain ⟨_, hq, _, _⟩ := h
      obtain ⟨p_q, _, _, hsum⟩ := hW1_ge _ hq
      obtain ⟨p_q', _, _, hright⟩ := hW2_ge _ hq
      have hw1p : 0 < W1 (qFn w₁) :=
          lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p_q)) hsum
      have hw2p : 0 < W2 (qFn w₁) :=
          lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p_q')) hright
      have hqnn : 0 ≤ qWeight (qFn w₁) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => hν_nn _) hZ_pos.le
      exact mul_nonneg (mul_nonneg hqnn (div_nonneg (hν_nn w₁) hw1p.le))
        (div_nonneg (hν_nn w₂) hw2p.le)
    · exact le_rfl
  have hν_res_sum : ∑ pair : Ω × Ω, ν_res pair = 1 := by
    have hsplit : ∑ pair : Ω × Ω, ν_res pair =
        ∑ q ∈ Q_supp, ∑ w₁ ∈ box1 q, ∑ w₂ ∈ box2 q,
          qWeight q * (ν w₁ / W1 q) * (ν w₂ / W2 q) := by
      rw [Fintype.sum_prod_type]
      -- Direct sum by fibering `w₁` over `q ∈ Q_supp`.
      have hright : ∑ w₁ : Ω, ∑ w₂ : Ω, ν_res (w₁, w₂) =
          ∑ w₁ ∈ Q_supp.biUnion box1, ∑ w₂ ∈ box2 (qFn w₁),
            qWeight (qFn w₁) * (ν w₁ / W1 (qFn w₁)) * (ν w₂ / W2 (qFn w₁)) := by
        have hzero : ∀ w₁ : Ω, w₁ ∉ Q_supp.biUnion box1 →
            ∑ w₂ : Ω, ν_res (w₁, w₂) = 0 := by
          intro w₁ hnot
          refine Finset.sum_eq_zero fun w₂ _ => dite_eq_right fun h => hnot ?_
          exact Finset.mem_biUnion.mpr ⟨qFn w₁, h.2.1, h.2.2.1⟩
        rw [← Finset.sum_subset (Finset.subset_univ _) fun w₁ _ hw => hzero w₁ hw]
        refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
        obtain ⟨q, hq, hw1b⟩ := Finset.mem_biUnion.mp hw₁
        have hqw1 : qFn w₁ = q := (Finset.mem_filter.mp hw1b).2.2
        have hzero2 : ∀ w₂ : Ω, w₂ ∉ box2 (qFn w₁) → ν_res (w₁, w₂) = 0 :=
            fun w₂ hnot =>
          dite_eq_right fun h => hnot h.2.2.2
        rw [← Finset.sum_subset (Finset.subset_univ _) fun w₂ _ hw => hzero2 w₂ hw]
        refine Finset.sum_congr rfl fun w₂ hw₂ => ?_
        have hqw2 : qFn w₂ = qFn w₁ := (Finset.mem_filter.mp hw₂).2.2
        have hcond : qFn w₁ = qFn w₂ ∧ qFn w₁ ∈ Q_supp ∧
            w₁ ∈ box1 (qFn w₁) ∧ w₂ ∈ box2 (qFn w₁) :=
          ⟨hqw2.symm, hqw1 ▸ hq, hqw1 ▸ hw1b, hw₂⟩
        dsimp only [ν_res]; rw [dite_eq_left hcond]
      rw [hright, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun w₁ hw₁ => ?_
        rw [(Finset.mem_filter.mp hw₁).2.2]
      · intro q₁ _ q₂ _ hne
        exact disjoint_left.mpr fun w hsum hright =>
          hne ((Finset.mem_filter.mp hsum).2.2.symm.trans (Finset.mem_filter.mp hright).2.2)
    rw [hsplit]
    have hinner : ∀ q ∈ Q_supp,
        ∑ w₁ ∈ box1 q, ∑ w₂ ∈ box2 q, qWeight q * (ν w₁ / W1 q) * (ν w₂ / W2 q) =
          qWeight q := by
      intro q hq
      obtain ⟨p_q, _, _, hsum⟩ := hW1_ge q hq
      obtain ⟨p_q', _, _, hright⟩ := hW2_ge q hq
      have hw1p : 0 < W1 q := lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p_q)) hsum
      have hw2p : 0 < W2 q :=
        lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p_q')) hright
      simp_rw [← Finset.mul_sum, ← Finset.sum_div]
      change ∑ w₁ ∈ box1 q, qWeight q * (ν w₁ / W1 q) * (W2 q / W2 q) = qWeight q
      simp_rw [div_self hw2p.ne', mul_one]
      rw [← Finset.mul_sum, ← Finset.sum_div]
      change qWeight q * (W1 q / W1 q) = qWeight q
      rw [div_self hw1p.ne', mul_one]
    rw [Finset.sum_congr rfl hinner]
    unfold qWeight; rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to
      (fun w hw => Finset.mem_image_of_mem _ hw) ν]
    exact div_self hZ_pos.ne'
  -- 3. Define slot index type `Slot := (Leaf2 \ S) ⊕ Neg2 ⊕ (Leaf2 \ S) ⊕ Neg2`, side,
  -- alphabet, map `a`.
  let T_idx := Finset.univ \ S
  let Slot := (↥T_idx ⊕ Neg2 (l + 1)) ⊕ (↥T_idx ⊕ Neg2 (l + 1))
  let rSlot : ℕ := Fintype.card Slot
  have hrSlot_le : rSlot ≤ 4 * 2 ^ L := by
    have hcard_s : rSlot = 2 * T_idx.card + 2 * (2 ^ (l + 1) - 1) := by
      dsimp only [rSlot, Slot]
      simp only [Fintype.card_sum, Fintype.card_coe, card_neg2]; ring
    have hT_le : T_idx.card ≤ 2 ^ (l + 1) := by
      calc T_idx.card ≤ (Finset.univ : Finset (Leaf2 (l + 1))).card := Finset.card_le_univ _
        _ = 2 ^ (l + 1) := by rw [Finset.card_univ, card_leaf2]
    have hpow_le : 2 ^ (l + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let eSlot : Fin rSlot ≃ Slot := (Fintype.equivFin Slot).symm
  let slotType (s : Slot) : Bool :=
    match s with
    | .inl (.inl idx) => leafType2 false idx.val
    | .inl (.inr idx) => negType2 false idx
    | .inr (.inl idx) => leafType2 false idx.val
    | .inr (.inr idx) => negType2 false idx
  let RSlot (j : Fin rSlot) : Finset G := binaryAlphabet W₁ W₂ (slotType (eSlot j))
  let sideSlot (j : Fin rSlot) : Bool :=
    match eSlot j with
    | .inl _ => true
    | .inr _ => false
  let aSlot (pair : Ω × Ω) (j : Fin rSlot) : ↥(RSlot j) :=
    match h : eSlot j with
    | .inl (.inl idx) =>
        have hR : RSlot j = binaryAlphabet W₁ W₂ (leafType2 false idx.val) := by
            simp [RSlot, h, slotType]
        ⟨match idx.val with
          | (false, idx₁) => (leafAt2 pair.1.val.1 idx₁).val
          | (true, idx₂) => (leafAt2 pair.1.val.2 idx₂).val, by
            rw [hR]; rcases idx.val with ⟨c, idx'⟩; cases c <;> exact Subtype.prop _⟩
    | .inl (.inr idx) =>
        have hR : RSlot j = binaryAlphabet W₁ W₂ (negType2 false idx) :=
          by simp [RSlot, h, slotType]
        ⟨(neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₂ false pair.2).val idx).val,
          by rw [hR]; exact Subtype.prop _⟩
    | .inr (.inl idx) =>
        have hR : RSlot j = binaryAlphabet W₁ W₂ (leafType2 false idx.val) := by
            simp [RSlot, h, slotType]
        ⟨match idx.val with
          | (false, idx₁) => (leafAt2 pair.2.val.1 idx₁).val
          | (true, idx₂) => (leafAt2 pair.2.val.2 idx₂).val, by
            rw [hR]; rcases idx.val with ⟨c, idx'⟩; cases c <;> exact Subtype.prop _⟩
    | .inr (.inr idx) =>
        have hR : RSlot j = binaryAlphabet W₁ W₂ (negType2 false idx) :=
          by simp [RSlot, h, slotType]
        ⟨(neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₁ false pair.1).val idx).val,
          by rw [hR]; exact Subtype.prop _⟩
  have haSlot_val_gen : ∀ (w₁ w₂ : Ω) (j : Fin rSlot), (aSlot (w₁, w₂) j : G) =
      match eSlot j with
      | .inl (.inl idx) =>
          (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx.val).val
      | .inl (.inr idx) =>
          (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx).val
      | .inr (.inl idx) =>
          (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx.val).val
      | .inr (.inr idx) =>
          (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx).val := by
    intro w₁ w₂ j; dsimp only [aSlot]
    split
    · rename_i idx h
      have hsum : (match eSlot j with
        | .inl (.inl idx) =>
            (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx.val).val
        | .inl (.inr idx) =>
            (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx).val
        | .inr (.inl idx) =>
            (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx.val).val
        | .inr (.inr idx) =>
            (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx).val) =
        (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx.val).val := by rw [h]
      rw [hsum]; rcases idx with ⟨⟨c, idx'⟩, _⟩; cases c <;> rfl
    · rename_i idx h
      have hsum : (match eSlot j with
        | .inl (.inl idx) =>
            (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx.val).val
        | .inl (.inr idx) =>
            (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx).val
        | .inr (.inl idx) =>
            (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx.val).val
        | .inr (.inr idx) =>
            (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx).val) =
        (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx).val := by rw [h]
      rw [hsum]
    · rename_i idx h
      have hsum : (match eSlot j with
        | .inl (.inl idx) =>
            (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx.val).val
        | .inl (.inr idx) =>
            (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx).val
        | .inr (.inl idx) =>
            (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx.val).val
        | .inr (.inr idx) =>
            (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx).val) =
        (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx.val).val := by rw [h]
      rw [hsum]; rcases idx with ⟨⟨c, idx'⟩, _⟩; cases c <;> rfl
    · rename_i idx h
      have hsum : (match eSlot j with
        | .inl (.inl idx) =>
            (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx.val).val
        | .inl (.inr idx) =>
            (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx).val
        | .inr (.inl idx) =>
            (leafAt2 (pairToNode hEsub π l σ₁ σ₂ i₂ false w₂).val idx.val).val
        | .inr (.inr idx) =>
            (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx).val) =
        (neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i₁ false w₁).val idx).val := by rw [h]
      rw [hsum]
  -- 4. Verify sum-error identity whenever `0 < ν_res pair`.
  have herr : ∀ pair : Ω × Ω, 0 < ν_res pair →
      ((π i₁ e₀).val.1 - (π i₂ e₀).val.1) -
        ((∑ j ∈ Finset.univ.filter (fun j => sideSlot j = true), (aSlot pair j : G)) -
         (∑ j ∈ Finset.univ.filter (fun j => sideSlot j = false), (aSlot pair j : G))) ∈
        ballOn F₀ (4 * 2 ^ L * r₀) := by
    intro ⟨w₁, w₂⟩ hpos
    have hcond : qFn w₁ = qFn w₂ ∧ qFn w₁ ∈ Q_supp ∧
        w₁ ∈ box1 (qFn w₁) ∧ w₂ ∈ box2 (qFn w₁) := by
      by_contra hnot; simp [ν_res, hnot] at hpos
    obtain ⟨hqeq, _, hw1b, hw2b⟩ := hcond
    exact resample_sum_err hEsub π hπerr hlL i₁ i₂ S T_idx disjoint_sdiff_self_right
      (Finset.union_sdiff_of_subset (Finset.subset_univ S)) eSlot e₀ w₁ w₂ hqeq
      (congrArg Subtype.val (Finset.mem_filter.mp hw1b).2.1)
      (congrArg Subtype.val (Finset.mem_filter.mp hw2b).2.1)
      (fun j => (aSlot (w₁, w₂) j : G)) (haSlot_val_gen w₁ w₂)
  -- 5. Verify prescription bound on both sides `b = true` and `b = false` via
  -- `resample_prescribed_bound`.
  have hpres : ∀ (b : Bool) (J : Finset (Fin rSlot)), J.Nonempty →
      (∀ j ∈ J, sideSlot j = b) →
      ∀ t : (j : ↥J) → ↥(RSlot j.val),
        ∑ pair ∈ Finset.univ.filter (fun pair : Ω × Ω =>
          ∀ j : ↥J, aSlot pair j.val = t j),
          ν_res pair ≤
        ((8 / ρ_ev) ^ 3) * (K : ℝ) ^ J.card / ∏ j ∈ J, ((RSlot j).card : ℝ) := by
    intro b J hJne hJside t
    exact resample_prescribed_bound hW₁ hW₂ hEne hEsub hk π hK2 hθ hθ1 hρ_lb hθ_lb hsmall
      hneg_fac
      hρ_pos rfl i₁ i₂ S T_idx (fun x hx => (Finset.mem_sdiff.mp hx).2) F hF_sub hF_mass hη_ge
      hF_clip1 hF_clip2 hF_loss1 hF_loss2 p₀ A_uv (Finset.mem_filter.mpr ⟨hp₀', rfl⟩)
      (fun w hw => let h := Finset.mem_filter.mp hw
        ⟨(Finset.mem_sdiff.mp h.1).1, (Prod.mk.inj h.2).1, (Prod.mk.inj h.2).2⟩)
      Z_uv rfl hZ_ge Q_supp rfl box1 box2 (fun _ => rfl) (fun _ => rfl)
      W1 W2 qWeight (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hW1_ge hW2_ge
      ν_res (fun _ _ => by dsimp only [ν_res]; split_ifs <;> rfl)
      eSlot RSlot (fun _ => rfl) aSlot haSlot_val_gen b J hJne hJside t
  -- 6. Apply `hasTwoAlphabetWitness_of_general` via `Fintype.equivFin (Ω × Ω)` to conclude.
  let eΩ : Ω × Ω ≃ Fin (Fintype.card (Ω × Ω)) := Fintype.equivFin (Ω × Ω)
  have hν_fin_sum : ∑ k : Fin (Fintype.card (Ω × Ω)), ν_res (eΩ.symm k) = 1 := by
    rw [Fintype.sum_equiv eΩ.symm _ ν_res (fun _ => rfl)]; exact hν_res_sum
  have hpres_fin : ∀ (b : Bool) (J : Finset (Fin rSlot)), J.Nonempty →
      (∀ j ∈ J, sideSlot j = b) →
      ∀ t : (j : ↥J) → ↥(RSlot j.val),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Ω × Ω)) =>
            ∀ j : ↥J, aSlot (eΩ.symm k) j.val = t j), ν_res (eΩ.symm k) ≤
        ((8 / ρ_ev) ^ 3) * (K : ℝ) ^ J.card / ∏ j ∈ J, ((RSlot j).card : ℝ) := by
    intro b J hJne hJside t
    have heq : ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Ω × Ω)) =>
          ∀ j : ↥J, aSlot (eΩ.symm k) j.val = t j), ν_res (eΩ.symm k) =
        ∑ pair ∈ Finset.univ.filter (fun pair : Ω × Ω =>
          ∀ j : ↥J, aSlot pair j.val = t j),
          ν_res pair := by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Fintype.sum_equiv eΩ.symm _ _ (fun _ => rfl)
    rw [heq]; exact hpres b J hJne hJside t
  obtain ⟨n₁p, n₂p, n₁m, n₂m, hsum_n, hwit⟩ :=
      hasTwoAlphabetWitness_of_general (W₁ := W₁) (W₂ := W₂)
    (R := RSlot) (fun j => by dsimp only [RSlot]; cases slotType (eSlot j)
      <;> simp [binaryAlphabet])
    sideSlot (fun k => ν_res (eΩ.symm k)) (fun k => aSlot (eΩ.symm k))
    (fun k => hν_res_nn (eΩ.symm k)) hν_fin_sum (fun k hk => herr (eΩ.symm k) hk) hpres_fin
  exact ⟨e₀, n₁p, n₂p, n₁m, n₂m, hsum_n ▸ hrSlot_le, hwit⟩

end ScoresAndClipping

end TripleSums
