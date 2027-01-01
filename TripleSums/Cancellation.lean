/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.PrescribedCoordinates

/-!
Resampling the leaves bounds the probability of cancellation in a ternary tree. (Section 5 of
the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section CancellationTheorem

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] in
/-- Bound the mass of prescribed slots after cancellation when the side flag is true. -/
private lemma cancel_prescribed_true
    {rest : Finset G} (hRne : rest.Nonempty)
    (T : Equiv.Perm (Fin 3 → ↥rest))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ↥rest), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → ↥rest))
    {m K r : ℕ} (hK : 1 ≤ K) {s lam δ c₁ C_const : ℝ}
    (hs : 1 <
      s) (hlam9 : 9 / 10 < lam) (hδ : 0 ≤ δ) (hδ_small : 15 * (4 : ℝ) ^ m * δ < 1 / 10)
    (hcard' : (Fintype.card ↥rest : ℝ) ≤ s ^ 2)
    (hK_leaf : s ^ (lam + (4 : ℝ) ^ (m + 1) * δ) ≤ (K : ℝ))
    (hK_neg : s ^ (1 / 10 + 4 * (4 : ℝ) ^ (m + 1) * δ + 3 * δ) ≤ (K : ℝ))
    (hK_lam : s ^ lam ≤ (K : ℝ))
    (hc1_pos : 0 < c₁) (hC_ge1 : 1 / c₁ ≤ C_const)
    (hC_ge2 : c₁⁻¹ * c₁⁻¹ ≤
      C_const) (hC_ge3 : c₁⁻¹ * c₁⁻¹ * c₁⁻¹ ≤ C_const)
    (a b : Fin 3) (S_b : Finset (Leaf3 m))
    (u₀ v₀ : ↥rest) (ω₀ : Tree3 ↥rest (m + 1))
    (hu₀ : outTriple T ω₀ a = u₀) (hv₀ : inTriple T ω₀ b = v₀)
    (Q_supp : Finset (Leaf3 (m + 1) → Option ↥rest))
    (F_uq F_vq F_uvq : (Leaf3 (m + 1) → Option ↥rest) → Finset (Tree3 ↥rest (m + 1)))
    (Z_uv : ℝ) (Z_u Z_v p_q : (Leaf3 (m + 1) → Option ↥rest) → ℝ)
    (hZ_uv_pos : 0 < Z_uv)
    (hZ_uv_ge : c₁ * fibreMass (unif3 ↥rest (m + 1)) (fun t =>
      (outTriple T t a, inTriple T t b)) ω₀ ≤ Z_uv)
    (hpq_def : ∀ q, p_q q = (∑ t ∈ F_uvq q, unif3 ↥rest (m + 1) t) / Z_uv)
    (hpq_sum : ∑ q ∈ Q_supp, p_q q = 1)
    (hZu_def : ∀ q, Z_u q = ∑ t ∈ F_uq q, unif3 ↥rest (m + 1) t)
    (hZv_def : ∀ q, Z_v q = ∑ t ∈ F_vq q, unif3 ↥rest (m + 1) t)
    (hFuq_spec : ∀ q ω, ω ∈ F_uq q →
      ω ∈ cancelEvent T E_3 s lam δ m a b S_b ∧ outTriple T ω a = u₀ ∧
        leafSub (embedChildLeaves b S_b) ω = q)
    (hFvq_spec : ∀ q ω, ω ∈ F_vq q →
      ω ∈ cancelEvent T E_3 s lam δ m a b S_b ∧ inTriple T ω b = v₀ ∧
        leafSub (embedChildLeaves b S_b) ω = q)
    (hFuvq_spec : ∀ q ω, ω ∈ F_uvq q →
      outTriple T ω a = u₀ ∧ inTriple T ω b = v₀ ∧
        leafSub (embedChildLeaves b S_b) ω = q)
    (hZu_ge : ∀ q ∈ Q_supp, ∃ ω_q ∈ cancelEvent T E_3 s lam δ m a b S_b,
      outTriple T ω_q a = u₀ ∧ inTriple T ω_q b = v₀ ∧
        leafSub (embedChildLeaves b S_b) ω_q = q ∧
      c₁ * fibreMass (unif3 ↥rest (m + 1)) (fun t =>
        (outTriple T t a, leafSub (embedChildLeaves b S_b) t)) ω_q ≤ Z_u q ∧
      c₁ * fibreMass (unif3 ↥rest (m + 1)) (fun t =>
        (inTriple T t b, leafSub (embedChildLeaves b S_b) t)) ω_q ≤ Z_v q)
    (S_u S_v : Finset (Leaf3 (m + 1)))
    (hSu_not : ∀ x ∈ S_u, x ∉ embedChildLeaves b S_b)
    (eSlot : Fin r ≃ (↥S_u ⊕ Neg3 m) ⊕ (↥S_v ⊕ Neg3 (m + 1)))
    (J : Finset (Fin r)) (hJne : J.Nonempty)
    (hJside : ∀ j ∈ J, (match eSlot j with | .inl _ => true | .inr _ => false) = true)
    (t : (j : ↥J) → ↥rest) :
    open scoped Classical in
    ∑ q ∈ Q_supp, p_q q *
      ((∑ ω₁ ∈ (F_uq q).filter (fun ω₁ => ∀ j : ↥J, match eSlot j.val with
          | .inl (.inl x) => leafAt ω₁ x.val = t j
          | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
          | _ => True), unif3 ↥rest (m + 1) ω₁ / Z_u q) *
       (∑ ω₂ ∈ (F_vq q).filter (fun ω₂ => ∀ j : ↥J, match eSlot j.val with
          | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
          | .inr (.inl x) => leafAt ω₂ x.val = t j
          | _ => True), unif3 ↥rest (m + 1) ω₂ / Z_v q)) ≤
      C_const * (K : ℝ) ^ J.card / (rest.card : ℝ) ^ J.card := by
  classical
  have hne : Nonempty ↥rest := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
  let ν := unif3 ↥rest (m + 1)
  have hν_pos := unif3_pos hne (m + 1)
  have hν_nn : ∀ ω, 0 ≤ ν ω := fun ω => (hν_pos ω).le
  let S := embedChildLeaves b S_b
  let Q := leafSub (α := ↥rest) S
  let u (x : Tree3 ↥rest (m + 1)) := outTriple T x a
  let v (x : Tree3 ↥rest (m + 1)) := inTriple T x b
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  have hZu_pos : ∀ q ∈ Q_supp, 0 < Z_u q := fun q hq => by
    obtain ⟨ω_q, _, _, _, _, hleft, _⟩ := hZu_ge q hq
    exact lt_of_lt_of_le (mul_pos hc1_pos (fibreMass_pos hν_pos _ _)) hleft
  have hZv_pos : ∀ q ∈ Q_supp, 0 < Z_v q := fun q hq => by
    obtain ⟨ω_q, _, _, _, _, _, hright⟩ := hZu_ge q hq
    exact lt_of_lt_of_le (mul_pos hc1_pos (fibreMass_pos hν_pos _ _)) hright
  have hpq_nn : ∀ q, 0 ≤ p_q q := fun q => by
    rw [hpq_def q]; exact div_nonneg (Finset.sum_nonneg fun _ _ => hν_nn _) hZ_uv_pos.le
  let J₁_slot := J.filter fun j => match eSlot j with | .inl (.inl _) => true | _ => false
  let J₂_slot := J.filter fun j => match eSlot j with | .inl (.inr _) => true | _ => false
  have hJ_split : J₁_slot.card + J₂_slot.card = J.card := by
    have hdis : Disjoint J₁_slot J₂_slot := disjoint_left.mpr fun j hleft hright => by
      have hleft' := (Finset.mem_filter.mp hleft).2
      have hright' := (Finset.mem_filter.mp hright).2
      cases h : eSlot j with
      | inr _ => rw [h] at hleft'; cases hleft'
      | inl s => cases s with
        | inl _ => rw [h] at hright'; cases hright'
        | inr _ => rw [h] at hleft'; cases hleft'
    rw [← Finset.card_union_of_disjoint hdis]
    congr 1; ext j
    simp only [J₁_slot, J₂_slot, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    · intro hj
      have hsd := hJside j hj
      cases h : eSlot j with
      | inr _ => rw [h] at hsd; cases hsd
      | inl s => cases s <;> simp [hj]
  let J₁ : Finset (Leaf3 (m + 1)) := J₁_slot.biUnion fun j =>
    match eSlot j with | .inl (.inl x) => {x.val} | _ => ∅
  let J₂ : Finset (Neg3 m) := J₂_slot.biUnion fun j =>
    match eSlot j with | .inl (.inr n) => {n} | _ => ∅
  have hJ1_card : J₁.card = J₁_slot.card := by
    have hdis : (J₁_slot : Set (Fin r)).PairwiseDisjoint (fun j =>
        match eSlot j with | .inl (.inl x) => ({x.val} : Finset (Leaf3 (m + 1))) | _ => ∅) := by
      intro j₁ hj₁ j₂ hj₂ hne'
      have hleft := (Finset.mem_filter.mp hj₁).2
      have hright := (Finset.mem_filter.mp hj₂).2
      cases hs1 : eSlot j₁ with
      | inr _ => rw [hs1] at hleft; cases hleft
      | inl s1 => cases s1 with
        | inr _ => rw [hs1] at hleft; cases hleft
        | inl x1 => cases hs2 : eSlot j₂ with
          | inr _ => rw [hs2] at hright; cases hright
          | inl s2 => cases s2 with
            | inr _ => rw [hs2] at hright; cases hright
            | inl x2 =>
              change Disjoint
                (match eSlot j₁ with
                  | .inl (.inl x) => ({x.val} : Finset (Leaf3 (m + 1)))
                  | _ => ∅)
                (match eSlot j₂ with
                  | .inl (.inl x) => ({x.val} : Finset (Leaf3 (m + 1)))
                  | _ => ∅)
              rw [hs1, hs2]; simp only [Finset.disjoint_singleton]
              intro heq; apply hne'
              exact eSlot.injective (by rw [hs1, hs2, show x1 = x2 from Subtype.ext heq])
    rw [Finset.card_biUnion hdis]
    calc ∑ j ∈ J₁_slot, (match eSlot j with
          | .inl (.inl x) => ({x.val} : Finset (Leaf3 (m + 1))) | _ => ∅).card
        = ∑ _j ∈ J₁_slot, 1 := Finset.sum_congr rfl fun j hj => by
            have hleft := (Finset.mem_filter.mp hj).2
            cases hs : eSlot j with
            | inr _ => rw [hs] at hleft; cases hleft
            | inl s => cases s with | inl _ => rfl | inr _ => rw [hs] at hleft; cases hleft
      _ = J₁_slot.card := by simp
  have hJ2_card : J₂.card = J₂_slot.card := by
    have hdis : (J₂_slot : Set (Fin r)).PairwiseDisjoint (fun j =>
        match eSlot j with | .inl (.inr n) => ({n} : Finset (Neg3 m)) | _ => ∅) := by
      intro j₁ hj₁ j₂ hj₂ hne'
      have hleft := (Finset.mem_filter.mp hj₁).2
      have hright := (Finset.mem_filter.mp hj₂).2
      cases hs1 : eSlot j₁ with
      | inr _ => rw [hs1] at hleft; cases hleft
      | inl s1 => cases s1 with
        | inl _ => rw [hs1] at hleft; cases hleft
        | inr n1 => cases hs2 : eSlot j₂ with
          | inr _ => rw [hs2] at hright; cases hright
          | inl s2 => cases s2 with
            | inl _ => rw [hs2] at hright; cases hright
            | inr n2 =>
              change Disjoint
                (match eSlot j₁ with | .inl (.inr n) => ({n} : Finset (Neg3 m)) | _ => ∅)
                (match eSlot j₂ with | .inl (.inr n) => ({n} : Finset (Neg3 m)) | _ => ∅)
              rw [hs1, hs2]; simp only [Finset.disjoint_singleton]
              intro heq; apply hne'
              exact eSlot.injective (by rw [hs1, hs2, heq])
    rw [Finset.card_biUnion hdis]
    calc ∑ j ∈ J₂_slot, (match eSlot j with
          | .inl (.inr n) => ({n} : Finset (Neg3 m)) | _ => ∅).card
        = ∑ _j ∈ J₂_slot, 1 := Finset.sum_congr rfl fun j hj => by
            have hleft := (Finset.mem_filter.mp hj).2
            cases hs : eSlot j with
            | inr _ => rw [hs] at hleft; cases hleft
            | inl s => cases s with | inl _ => rw [hs] at hleft; cases hleft | inr _ => rfl
      _ = J₂_slot.card := by simp
  have hfac1 : ∀ q ∈ Q_supp,
      (∑ ω₁ ∈ (F_uq q).filter (fun ω₁ => ∀ j : ↥J, match eSlot j.val with
        | .inl (.inl x) => leafAt ω₁ x.val = t j
        | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
        | _ => True), ν ω₁ / Z_u q) ≤
      (if J₁_slot.Nonempty then c₁⁻¹ *
        s ^ (lam * (J₁.card : ℝ) + (4 : ℝ) ^ (m + 1) * δ) /
        (rest.card : ℝ) ^ J₁.card else 1) := by
    intro q hq
    split_ifs with hJ1ne
    · rw [← Finset.sum_div]
      let E₁ := (F_uq q).filter fun ω₁ => ∀ j : ↥J, match eSlot j.val with
        | .inl (.inl x) => leafAt ω₁ x.val = t j
        | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
        | _ => True
      change (∑ ω' ∈ E₁, ν ω') / Z_u q ≤ _
      rcases E₁.eq_empty_or_nonempty with he | ⟨ω₁, hω₁⟩
      · rw [he, Finset.sum_empty, zero_div]; positivity
      have hω₁_uq : ω₁ ∈ F_uq q := (Finset.mem_filter.mp hω₁).1
      obtain ⟨hω₁F, huω₁, hQω₁⟩ := hFuq_spec q ω₁ hω₁_uq
      have hsub_box : E₁ ⊆ fibreAt (fun t' => (u t', leafSub (S ∪ J₁) t')) ω₁ := by
        intro ω' hω'
        obtain ⟨_, hu', hQ'⟩ := hFuq_spec q ω' (Finset.mem_filter.mp hω').1
        rw [mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
        refine ⟨hu'.trans huω₁.symm, fun x hx => ?_⟩
        rcases Finset.mem_union.mp hx with hxS | hxUnion
        · exact (leafSub_eq_iff S ω' ω₁).mp (hQ'.trans hQω₁.symm) x hxS
        · obtain ⟨j, hj1, hxj⟩ := Finset.mem_biUnion.mp hxUnion
          have hjJ : j ∈ J := (Finset.mem_filter.mp hj1).1
          have hleft := (Finset.mem_filter.mp hω').2 ⟨j, hjJ⟩
          have hright := (Finset.mem_filter.mp hω₁).2 ⟨j, hjJ⟩
          cases hs : eSlot j with
          | inr _ => rw [hs] at hxj; exact absurd hxj (Finset.notMem_empty _)
          | inl s' => cases s' with
            | inr _ => rw [hs] at hxj; exact absurd hxj (Finset.notMem_empty _)
            | inl x' =>
              rw [hs] at hxj hleft hright; dsimp only at hxj hleft hright; rw
                [Finset.mem_singleton] at hxj
              rw [hxj, hleft, hright]
      have hnum_le : ∑ ω' ∈ E₁, ν ω' ≤
          fibreMass ν (fun t' => (u t', leafSub (S ∪ J₁) t')) ω₁ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ => hν_nn _
      obtain ⟨ω_q, _, huq, _, hQq, hZu_q, _⟩ := hZu_ge q hq
      have hvol_eq : fibreMass ν (fun t' => (u t', Q t')) ω_q =
          fibreMass ν (fun t' => (u t', leafSub S t')) ω₁ := by
        unfold fibreMass; congr 1; ext t'; dsimp only [Q, u, S]
        rw [mem_fibreAt, mem_fibreAt, Prod.mk.injEq, Prod.mk.injEq, huq, hQq, huω₁, hQω₁]
      have hdis_S : Disjoint S J₁ := disjoint_left.mpr fun x hxS hx1 => by
        obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx1
        cases hs : eSlot k with
        | inr _ => rw [hs] at hxk; exact absurd hxk (Finset.notMem_empty _)
        | inl s' => cases s' with
          | inr _ => rw [hs] at hxk; exact absurd hxk (Finset.notMem_empty _)
          | inl x' =>
            rw [hs] at hxk; dsimp only at hxk
            have hxk' : x = x'.val := Finset.mem_singleton.mp hxk
            exact hSu_not x'.val x'.prop (hxk' ▸ hxS)
      have hclip_eq : clippedMax T E_3 s lam δ m a ω₁ = S :=
          (Finset.mem_filter.mp hω₁F).2.2.2.1
      have happrox := (clippedMax_spec hne T hTeq E_3 (lam := lam) hs (by linarith [hlam9])
        hδ hcard' m a ω₁).2.1
      rw [hclip_eq] at happrox
      have hext := cond_prob_leaf_extend_le hne hs u S J₁ hdis_S ω₁ happrox
      rw [Fintype.card_coe] at hext
      have hv_pos : 0 < fibreMass ν (fun t' => (u t', leafSub S t')) ω₁ :=
        fibreMass_pos hν_pos _ _
      have hZu_ge' : c₁ * fibreMass ν (fun t' => (u t', leafSub S t')) ω₁ ≤ Z_u q := by
        rwa [← hvol_eq]
      exact (cancel_div_inv_le hc1_pos hv_pos (fibreMass_pos hν_pos _ _).le hnum_le hZu_ge').trans
        ((mul_le_mul_of_nonneg_left hext (inv_nonneg.mpr hc1_pos.le)).trans (by rw [mul_div_assoc]))
    · rw [← Finset.sum_div, div_le_one (hZu_pos q hq), hZu_def q]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hν_nn _
  rcases J₂_slot.eq_empty_or_nonempty with hJ2e | hJ2ne
  · have hJ1ne : J₁_slot.Nonempty := by
      have hJpos : 1 ≤ J.card := Finset.card_pos.mpr hJne
      rw [hJ2e, Finset.card_empty] at hJ_split; exact Finset.card_pos.mp (by omega)
    have hJ1eq : J₁.card = J.card := by
      rw [hJ1_card]; rw [hJ2e, Finset.card_empty] at hJ_split; omega
    have hterm (q : Leaf3 (m + 1) → Option ↥rest) (hq : q ∈ Q_supp) :
        p_q q * ((∑ ω₁ ∈ (F_uq q).filter (fun ω₁ => ∀ j : ↥J, match eSlot j.val with
          | .inl (.inl x) => leafAt ω₁ x.val = t j
          | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
          | _ => True), ν ω₁ / Z_u q) *
         (∑ ω₂ ∈ (F_vq q).filter (fun ω₂ => ∀ j : ↥J, match eSlot j.val with
          | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
          | .inr (.inl x) => leafAt ω₂ x.val = t j
          | _ => True), ν ω₂ / Z_v q)) ≤
        p_q q * (c₁⁻¹ * s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ (m + 1) * δ) /
          (rest.card : ℝ) ^ J.card) := by
      have hf2 : (∑ ω₂ ∈ (F_vq q).filter (fun ω₂ => ∀ j : ↥J, match eSlot j.val with
          | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
          | .inr (.inl x) => leafAt ω₂ x.val = t j
          | _ => True), ν ω₂ / Z_v q) ≤ 1 := by
        rw [← Finset.sum_div, div_le_one (hZv_pos q hq), hZv_def q]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hν_nn _
      have hf1 := hfac1 q hq
      rw [ite_eq_left hJ1ne, hJ1eq] at hf1
      have hf2_nn : (0 : ℝ) ≤ ∑ ω₂ ∈ (F_vq q).filter (fun ω₂ =>
          ∀ j : ↥J, match eSlot j.val with
          | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
          | .inr (.inl x) => leafAt ω₂ x.val = t j
          | _ => True), ν ω₂ / Z_v q :=
        Finset.sum_nonneg fun _ _ => div_nonneg (hν_nn _) (hZv_pos q hq).le
      calc _ ≤ p_q q * ((c₁⁻¹ * s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ (m + 1) * δ) /
                (rest.card : ℝ) ^ J.card) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hf1 hf2 hf2_nn (by positivity)) (hpq_nn q)
        _ = _ := by rw [mul_one]
    calc _ ≤
        ∑ q ∈
        Q_supp, p_q q * (c₁⁻¹ * s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ (m + 1) * δ) /
              (rest.card : ℝ) ^ J.card) := Finset.sum_le_sum hterm
      _ = (∑ q ∈ Q_supp, p_q q) *
          (c₁⁻¹ * s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ (m + 1) * δ) /
              (rest.card : ℝ) ^ J.card) := (Finset.sum_mul _ _ _).symm
      _ = c₁⁻¹ * s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ (m + 1) * δ) /
              (rest.card : ℝ) ^ J.card := by rw [hpq_sum, one_mul]
      _ ≤ C_const * (K : ℝ) ^ J.card / (rest.card : ℝ) ^ J.card := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hRpos.le _)
          have hpow_le : s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ (m + 1) * δ) ≤
              (K : ℝ) ^ J.card := by
            have hJge1 : 1 ≤ (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJne
            have h4nn1 : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) * δ :=
              mul_nonneg (pow_nonneg (by norm_num) _) hδ
            calc s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ (m + 1) * δ)
                ≤ s ^ ((lam + (4 : ℝ) ^ (m + 1) * δ) * (J.card : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hs.le (by nlinarith only [hJge1, h4nn1])
              _ = (s ^ (lam + (4 : ℝ) ^ (m + 1) * δ)) ^ (J.card : ℝ) :=
                  Real.rpow_mul (by linarith) _ _
              _ = (s ^ (lam + (4 : ℝ) ^ (m + 1) * δ)) ^ J.card := Real.rpow_natCast _ _
              _ ≤ (K : ℝ) ^ J.card := pow_le_pow_left₀ (by positivity) hK_leaf _
          rw [show c₁⁻¹ = 1 / c₁ from (one_div c₁).symm]
          have hC_nn : 0 ≤ C_const := le_trans (by positivity) hC_ge1
          exact mul_le_mul hC_ge1 hpow_le (by positivity) hC_nn
  · let B_fac : ℝ := if J₁_slot.Nonempty
      then c₁⁻¹ * s ^ (lam * (J₁.card : ℝ) + (4 : ℝ) ^ (m + 1) * δ) /
        (rest.card : ℝ) ^ J₁.card
      else 1
    have hB_nn : 0 ≤ B_fac := by dsimp only [B_fac]; split_ifs <;> positivity
    have hstep_q : ∀ q ∈ Q_supp,
        p_q q * (∑ ω₂ ∈ (F_vq q).filter (fun ω₂ => ∀ j : ↥J, match eSlot j.val with
          | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
          | .inr (.inl x) => leafAt ω₂ x.val = t j
          | _ => True), ν ω₂ / Z_v q) ≤
        c₁⁻¹ * c₁⁻¹ * s ^ δ * (rest.card : ℝ) *
          ∑ ω₂ ∈ (Finset.univ.filter fun ω₂ => v ω₂ = v₀ ∧ Q ω₂ = q ∧
            ∀ j : ↥J, match eSlot j.val with
              | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
              | _ => True), ν ω₂ := by
      intro q hq
      obtain ⟨ω_q, hω_qF, huq, hvq, hQq, _, hZv_q⟩ := hZu_ge q hq
      obtain ⟨hgood_q, hloss_q, hclip_q, hch_q, _⟩ := (Finset.mem_filter.mp hω_qF).2
      have hrat := (cancel_cond_ratios hne T hTeq E_3 hs hlam9 hδ hδ_small hcard'
        a b S_b ω_q hgood_q hloss_q hclip_q hch_q).1
      have hpq_le : p_q q ≤ c₁⁻¹ * (fibreMass ν (fun x => (Q x, u x, v x)) ω_q /
          fibreMass ν (fun x => (u x, v x)) ω_q) := by
        have hnum : ∑ x ∈ F_uvq q, ν x ≤ fibreMass ν (fun x => (Q x, u x, v x)) ω_q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => hν_nn _
          obtain ⟨hux, hvx, hQx⟩ := hFuvq_spec q x hx
          rw [mem_fibreAt]
          exact Prod.ext (hQx.trans hQq.symm) (Prod.ext (hux.trans huq.symm) (hvx.trans hvq.symm))
        have hden : c₁ * fibreMass ν (fun x => (u x, v x)) ω_q ≤ Z_uv := by
          have hbox : fibreMass ν (fun x => (u x, v x)) ω_q
              = fibreMass ν (fun x => (u x, v x)) ω₀ := by
            unfold fibreMass; congr 1; ext x; dsimp only [u, v]
            rw [mem_fibreAt, mem_fibreAt, Prod.mk.injEq, Prod.mk.injEq, huq, hvq, hu₀, hv₀]
          rw [hbox]; exact hZ_uv_ge
        rw [hpq_def q]
        exact cancel_div_inv_le hc1_pos (fibreMass_pos hν_pos _ _)
          (fibreMass_pos hν_pos _ _).le hnum hden
      have hQv_sym : fibreMass ν (fun x => (Q x, v x)) ω_q
          = fibreMass ν (fun x => (v x, Q x)) ω_q := by
        unfold fibreMass; congr 1; ext x; simp [mem_fibreAt, and_comm]
      have hv_vol : fibreMass ν v ω_q = (rest.card : ℝ)⁻¹ := by
        have hright := fibreMass_inAt_leafSub_child_eq hne T b ∅ ω_q
        have hbox1 : fibreAt (fun x => (inTriple T x b, leafSub (embedChildLeaves b ∅) x)) ω_q =
            fibreAt v ω_q := by
          ext x; rw [mem_fibreAt, mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
          have hempty : ∀ j ∈ embedChildLeaves b (∅ : Finset (Leaf3 m)), leafAt x j =
              leafAt ω_q j :=
            fun j hj => by
              obtain ⟨k, hk, _⟩ := Finset.mem_image.mp hj
              exact absurd hk (Finset.notMem_empty k)
          exact ⟨fun h => h.1, fun h => ⟨h, hempty⟩⟩
        have hbox2 : fibreAt (fun x =>
            (root3 T x, leafSub (∅ : Finset (Leaf3 m)) x)) (child3 ω_q b) =
            fibreAt (root3 T) (child3 ω_q b) := by
          ext x; rw [mem_fibreAt, mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
          simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
        unfold fibreMass at hright; rw [hbox1, hbox2] at hright
        change fibreMass ν v ω_q = fibreMass (unif3 ↥rest m) (root3 T) (child3 ω_q b) at hright
        rw [hright, fibreMass_unif3_root3 hne T m, Fintype.card_coe]
      have hfac_pq : p_q q / Z_v q ≤ c₁⁻¹ * c₁⁻¹ * s ^ δ * (rest.card : ℝ) := by
        have hleft : p_q q ≤
            c₁⁻¹ * (s ^ δ * (fibreMass ν (fun x => (v x, Q x)) ω_q *
              (rest.card : ℝ))) := by
          refine hpq_le.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc1_pos.le))
          rw [hQv_sym, hv_vol, div_inv_eq_mul] at hrat; exact hrat
        exact cancel_fac_pq_le hc1_pos (fibreMass_pos hν_pos _ _)
          (by positivity) hRpos.le hleft hZv_q
      rw [← Finset.sum_div, ← mul_div_assoc, mul_comm (p_q q), mul_div_assoc,
        mul_comm _ (p_q q / Z_v q)]
      have hsub : (F_vq q).filter (fun ω₂ => ∀ j : ↥J, match eSlot j.val with
          | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
          | .inr (.inl x) => leafAt ω₂ x.val = t j
          | _ => True) ⊆
        Finset.univ.filter fun ω₂ => v ω₂ = v₀ ∧ Q ω₂ = q ∧
          ∀ j : ↥J, match eSlot j.val with
            | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
            | _ => True := by
        intro ω₂ hω₂
        obtain ⟨hfv, hpred⟩ := Finset.mem_filter.mp hω₂
        obtain ⟨_, hv2, hQ2⟩ := hFvq_spec q ω₂ hfv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, hQ2, fun j => ?_⟩
        have hj := hpred j
        cases hs : eSlot j.val with
        | inr _ => trivial
        | inl s' => cases s' with | inl _ => trivial | inr n => rw [hs] at hj; exact hj
      exact mul_le_mul hfac_pq (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hν_nn _)
        (Finset.sum_nonneg fun _ _ => hν_nn _) (by positivity)
    have htot_neg : ∑ q ∈ Q_supp,
        ∑ ω₂ ∈ (Finset.univ.filter fun ω₂ => v ω₂ = v₀ ∧ Q ω₂ = q ∧
          ∀ j : ↥J, match eSlot j.val with
            | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
            | _ => True), ν ω₂ ≤ ((rest.card : ℝ)⁻¹) ^ (J₂.card + 1) := by
      let E_neg := Finset.univ.filter fun ω₂ : Tree3 ↥rest (m + 1) => v ω₂ = v₀ ∧
        ∀ j : ↥J, match eSlot j.val with
          | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
          | _ => True
      have hsum_le : (∑ q ∈ Q_supp,
          ∑ ω₂ ∈ (Finset.univ.filter fun ω₂ => v ω₂ = v₀ ∧ Q ω₂ = q ∧
            ∀ j : ↥J, match eSlot j.val with
              | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
              | _ => True), ν ω₂) ≤ ∑ ω₂ ∈ E_neg, ν ω₂ := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω₂ hω₂ => ?_) fun _ _ _ =>
            hν_nn _
          obtain ⟨q, _, hmem⟩ := Finset.mem_biUnion.mp hω₂
          obtain ⟨_, hv2, _, hp⟩ := Finset.mem_filter.mp hmem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, hp⟩
        · intro q₁ _ q₂ _ hne'
          exact disjoint_left.mpr fun ω₂ hleft hright =>
            hne' ((Finset.mem_filter.mp hleft).2.2.1.symm.trans (Finset.mem_filter.mp hright).2.2.1)
      refine hsum_le.trans ?_
      rcases E_neg.eq_empty_or_nonempty with he | ⟨ω₂, hω₂⟩
      · rw [he, Finset.sum_empty]; positivity
      have hsub_box : E_neg ⊆
          fibreAt (fun x => (inTriple T x b,
            fun j : ↥J₂ => neg3 T (child3 x b) j.val)) ω₂ := by
        intro ω' hω'
        rw [mem_fibreAt, Prod.mk.injEq]
        refine ⟨(Finset.mem_filter.mp hω').2.1.trans (Finset.mem_filter.mp hω₂).2.1.symm,
          funext fun ⟨n, hn⟩ => ?_⟩
        obtain ⟨j, hj2, hnj⟩ := Finset.mem_biUnion.mp hn
        have hjJ : j ∈ J := (Finset.mem_filter.mp hj2).1
        have hleft := (Finset.mem_filter.mp hω').2.2 ⟨j, hjJ⟩
        have hright := (Finset.mem_filter.mp hω₂).2.2 ⟨j, hjJ⟩
        cases hs : eSlot j with
        | inr _ => rw [hs] at hnj; exact absurd hnj (Finset.notMem_empty _)
        | inl s' => cases s' with
          | inl _ => rw [hs] at hnj; exact absurd hnj (Finset.notMem_empty _)
          | inr n' =>
            rw [hs] at hnj hleft hright; dsimp only at hnj hleft hright; rw
              [Finset.mem_singleton] at hnj
            subst hnj; exact hleft.trans hright.symm
      calc ∑ ω' ∈ E_neg, ν ω'
          ≤ fibreMass ν (fun x =>
            (inTriple T x b, fun j : ↥J₂ => neg3 T (child3 x b) j.val)) ω₂ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ => hν_nn _
        _ = ((rest.card : ℝ)⁻¹) ^ (J₂.card + 1) := by
            rw [fibreMass_child_root_neg_sub hne T b J₂, Fintype.card_coe]
    let P₁ (ω₁ : Tree3 ↥rest (m + 1)) : Prop := ∀ j : ↥J, match eSlot j.val with
      | .inl (.inl x) => leafAt ω₁ x.val = t j
      | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
      | _ => True
    let P₂ (ω₂ : Tree3 ↥rest (m + 1)) : Prop := ∀ j : ↥J, match eSlot j.val with
      | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
      | .inr (.inl x) => leafAt ω₂ x.val = t j
      | _ => True
    let P₃ (q : Leaf3 (m + 1) → Option ↥rest) (ω₂ : Tree3 ↥rest (m + 1)) : Prop :=
      v ω₂ = v₀ ∧ Q ω₂ = q ∧ ∀ j : ↥J, match eSlot j.val with
        | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
        | _ => True
    have hs0 : 0 < s := by linarith
    have hC_nn : 0 ≤ C_const :=
      le_trans (by positivity : (0 : ℝ) ≤ c₁⁻¹ * c₁⁻¹) hC_ge2
    have htot : ∑ q ∈ Q_supp, p_q q *
        ((∑ ω₁ ∈ (F_uq q).filter P₁, ν ω₁ / Z_u q) *
         (∑ ω₂ ∈ (F_vq q).filter P₂, ν ω₂ / Z_v q)) ≤
        B_fac * (c₁⁻¹ * c₁⁻¹ * s ^ δ * ((rest.card : ℝ)⁻¹) ^ J₂.card) := by
      calc _ ≤ ∑ q ∈ Q_supp, B_fac * (c₁⁻¹ * c₁⁻¹ * s ^ δ * (rest.card : ℝ) *
                ∑ ω₂ ∈ Finset.univ.filter (P₃ q), ν ω₂) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hleft := hfac1 q hq
            have hright := hstep_q q hq
            have hnn2 : (0 : ℝ) ≤
                p_q q * ∑ ω₂ ∈ (F_vq q).filter P₂, ν ω₂ / Z_v q :=
              mul_nonneg (hpq_nn q)
                (Finset.sum_nonneg fun _ _ => div_nonneg (hν_nn _) (hZv_pos q hq).le)
            calc p_q q * ((∑ ω₁ ∈ (F_uq q).filter P₁, ν ω₁ / Z_u q) *
                    (∑ ω₂ ∈ (F_vq q).filter P₂, ν ω₂ / Z_v q))
                = (∑ ω₁ ∈ (F_uq q).filter P₁, ν ω₁ / Z_u q) *
                    (p_q q * ∑ ω₂ ∈ (F_vq q).filter P₂, ν ω₂ / Z_v q) := by ring
              _ ≤ B_fac * (c₁⁻¹ * c₁⁻¹ * s ^ δ * (rest.card : ℝ) *
                    ∑ ω₂ ∈ Finset.univ.filter (P₃ q), ν ω₂) :=
                      mul_le_mul hleft hright hnn2 hB_nn
        _ = B_fac * (c₁⁻¹ * c₁⁻¹ * s ^ δ * (rest.card : ℝ) *
              ∑ q ∈ Q_supp, ∑ ω₂ ∈ Finset.univ.filter (P₃ q), ν ω₂) :=
                by simp_rw [← Finset.mul_sum]
        _ ≤ B_fac * (c₁⁻¹ * c₁⁻¹ * s ^ δ * (rest.card : ℝ) *
              ((rest.card : ℝ)⁻¹) ^ (J₂.card + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htot_neg (by positivity)) hB_nn
        _ = B_fac * (c₁⁻¹ * c₁⁻¹ * s ^ δ * ((rest.card : ℝ)⁻¹) ^ J₂.card) := by
            have hinv_c : (rest.card : ℝ) * ((rest.card : ℝ)⁻¹) ^ (J₂.card + 1) =
                ((rest.card : ℝ)⁻¹) ^ J₂.card := by
              rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul]
            rw [mul_assoc (c₁⁻¹ * c₁⁻¹ * s ^ δ), hinv_c]
    refine htot.trans ?_
    have hJ2ge1 : 1 ≤ J₂.card := by rw [hJ2_card]; exact Finset.card_pos.mpr hJ2ne
    have hJsum : J₁.card + J₂.card = J.card := by rw [hJ1_card, hJ2_card, hJ_split]
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hCrat_mul : s ^ ((4 : ℝ) ^ (m + 1) * δ) * s ^ δ ≤ (K : ℝ) ^ J₂.card := by
      calc s ^ ((4 : ℝ) ^ (m + 1) * δ) * s ^ δ
          = s ^ ((4 : ℝ) ^ (m + 1) * δ + δ) := (Real.rpow_add hs0 _ _).symm
        _ ≤ s ^ (1 / 10 + 4 * (4 : ℝ) ^ (m + 1) * δ + 3 * δ) :=
            Real.rpow_le_rpow_of_exponent_le hs.le (by
              have h4nn1 : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) * δ :=
                mul_nonneg (pow_nonneg (by norm_num) _) hδ
              nlinarith only [h4nn1, hδ])
        _ ≤ (K : ℝ) := hK_neg
        _ = (K : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (K : ℝ) ^ J₂.card := pow_le_pow_right₀ hK_ge1 hJ2ge1
    dsimp only [B_fac]
    split_ifs with hJ1ne
    · have hSlam : s ^ (lam * (J₁.card : ℝ)) ≤ (K : ℝ) ^ J₁.card := by
        rw [Real.rpow_mul hs0.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) hK_lam _
      have hpowR : (rest.card : ℝ) ^ J₁.card * (rest.card : ℝ) ^ J₂.card =
          (rest.card : ℝ) ^ J.card := by rw [← pow_add, hJsum]
      have hsplit_rpow : s ^ (lam * (J₁.card : ℝ) + (4 : ℝ) ^ (m + 1) * δ) =
          s ^ (lam * (J₁.card : ℝ)) * s ^ ((4 : ℝ) ^ (m + 1) * δ) := Real.rpow_add hs0 _ _
      have hrhs_eq : c₁⁻¹ * s ^ (lam * (J₁.card : ℝ) + (4 : ℝ) ^ (m + 1) * δ) /
          (rest.card : ℝ) ^ J₁.card *
          (c₁⁻¹ * c₁⁻¹ * s ^ δ * ((rest.card : ℝ)⁻¹) ^ J₂.card) =
          (c₁⁻¹ * c₁⁻¹ * c₁⁻¹) *
            (s ^ (lam * (J₁.card : ℝ)) * (s ^ ((4 : ℝ) ^ (m + 1) * δ) * s ^ δ)) /
            (rest.card : ℝ) ^ J.card := by
        rw [hsplit_rpow, inv_pow, ← hpowR]; field_simp
      rw [hrhs_eq]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hRpos.le _)
      rw [← hJsum, pow_add (K : ℝ)]
      exact mul_le_mul hC_ge3 (mul_le_mul hSlam hCrat_mul (by positivity) (by positivity))
        (by positivity) hC_nn
    · have hJ1z : J₁.card = 0 := by
        rw [hJ1_card]; exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hJ1ne)
      have hJ2eq : J₂.card = J.card := by omega
      have hCrat_le : s ^ δ ≤ (K : ℝ) ^ J.card := by
        rw [← hJ2eq]
        have hleft : (1 : ℝ) ≤ s ^ ((4 : ℝ) ^ (m + 1) * δ) :=
            Real.one_le_rpow hs.le (by positivity)
        calc s ^ δ = 1 * s ^ δ := (one_mul _).symm
          _ ≤ s ^ ((4 : ℝ) ^ (m + 1) * δ) * s ^ δ :=
              mul_le_mul_of_nonneg_right hleft (by positivity)
          _ ≤ (K : ℝ) ^ J₂.card := hCrat_mul
      rw [one_mul, hJ2eq, inv_pow, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hRpos.le _)
      exact mul_le_mul hC_ge2 hCrat_le (by positivity) hC_nn

/-- Resampling capture lemma for a cancellation event `F`: if `Pr(F) = ρ > 0`, extracts a small
mark set `B ⊆ rest - rest` covering every `(u₀, v₀)` in a set `P_good` whose first projections
cover at least `(5 / 8) * ρ * |rest|` elements of `rest`. -/
lemma cancel_resampling_capture
    {rest E : Finset G} (hRne : rest.Nonempty) (hEsym : -E = E)
    (T : Equiv.Perm (Fin 3 → ↥rest))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ↥rest), T (u ∘ σ) = (T u) ∘ σ)
    (hTerr : ∀ u : Fin 3 → ↥rest, (∑ i, (u i).val) - (∑ i, (T u i).val) ∈ E)
    (E_3 : Finset (Fin 3 → ↥rest))
    {m K : ℕ} (hK : 1 ≤ K) {s lam δ ρ : ℝ}
    (hs : 1 <
      s) (hlam9 : 9 / 10 < lam) (hδ : 0 ≤ δ) (hδ_small : 15 * (4 : ℝ) ^ m * δ < 1 / 10)
    (hcard : (rest.card : ℝ) ≤ s ^ 2)
    (hK_leaf : s ^ (lam + (4 : ℝ) ^ (m + 1) * δ) ≤ (K : ℝ))
    (hK_neg : s ^ (1 / 10 + 4 * (4 : ℝ) ^ (m + 1) * δ + 3 * δ) ≤ (K : ℝ))
    (hK_lam : s ^ lam ≤ (K : ℝ))
    (a b : Fin 3) (S_b : Finset (Leaf3 m))
    (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ ∑ ω ∈ cancelEvent T E_3 s lam δ m a b S_b, unif3 ↥rest (m + 1) ω) :
    let r_slot : ℕ := 4 * 3 ^ (m + 1)
    ∃ (B : Finset G) (U_hit : Finset G),
      U_hit ⊆ rest ∧
      (5 / 8) * ρ * (rest.card : ℝ) ≤ (U_hit.card : ℝ) ∧
      (∀ x ∈ U_hit, ∃ y ∈ rest, y ≠ x ∧
        x - y ∈ ballOn B B.card + ballOn (ballOn E (2 * 3 ^ (m + 1)))
          (2 * rest.card ^ 2)) ∧
      (B.card : ℝ) ≤ 64 * (3 : ℝ) ^ r_slot * max 1 (512 / ρ ^ 3) *
        (3 + 2 * (K : ℝ) * (r_slot : ℝ) * Real.log (2 * (rest.card : ℝ)) / Real.log 2) := by
  classical
  have hne : Nonempty ↥rest := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
  have hcard' : (Fintype.card ↥rest : ℝ) ≤ s ^ 2 := by simpa [Fintype.card_coe] using hcard
  let ν := unif3 ↥rest (m + 1)
  have hν_pos := unif3_pos hne (m + 1)
  have hν_nn : ∀ ω, 0 ≤ ν ω := fun ω => (hν_pos ω).le
  have hν_sum := unif3_sum hne (m + 1)
  let S := embedChildLeaves b S_b
  let Q := leafSub (α := ↥rest) S
  let u (t : Tree3 ↥rest (m + 1)) := outTriple T t a
  let v (t : Tree3 ↥rest (m + 1)) := inTriple T t b
  let F := cancelEvent T E_3 s lam δ m a b S_b
  let c₁ : ℝ := ρ / 8
  have hc1_pos : 0 < c₁ := by positivity
  -- Three heavy-fibre prunings via `heavy_fibre_prune`.
  let F' := F.filter fun ω =>
    c₁ * fibreMass ν (fun t => (u t, Q t)) ω ≤
      ∑ t ∈ F.filter (fun t => (u t, Q t) = (u ω, Q ω)), ν t ∧
    c₁ * fibreMass ν (fun t => (v t, Q t)) ω ≤
      ∑ t ∈ F.filter (fun t => (v t, Q t) = (v ω, Q ω)), ν t
  have hF'_mass : (3 / 4) * ρ ≤ ∑ ω ∈ F', ν ω := by
    let L₁ := F.filter fun ω =>
      ∑ t ∈ F.filter (fun t => (u t, Q t) = (u ω, Q ω)), ν t <
        c₁ * fibreMass ν (fun t => (u t, Q t)) ω
    let L₂ := F.filter fun ω =>
      ∑ t ∈ F.filter (fun t => (v t, Q t) = (v ω, Q ω)), ν t <
        c₁ * fibreMass ν (fun t => (v t, Q t)) ω
    have hL1 := heavy_fibre_prune ν hν_nn hν_sum F (fun t => (u t, Q t)) c₁ hc1_pos.le
    have hL2 := heavy_fibre_prune ν hν_nn hν_sum F (fun t => (v t, Q t)) c₁ hc1_pos.le
    have hcov : F ⊆ F' ∪ (L₁ ∪ L₂) := by
      intro ω hω
      by_cases hc₁_le : c₁ * fibreMass ν (fun t => (u t, Q t)) ω ≤
          ∑ t ∈ F.filter (fun t => (u t, Q t) = (u ω, Q ω)), ν t
      · by_cases hc₁_le' : c₁ * fibreMass ν (fun t => (v t, Q t)) ω ≤
            ∑ t ∈ F.filter (fun t => (v t, Q t) = (v ω, Q ω)), ν t
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hc₁_le, hc₁_le'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hω, not_le.mp hc₁_le'⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hω, not_le.mp hc₁_le⟩))
    have hsum1 : ∑ ω ∈ F, ν ω ≤
        (∑ ω ∈ F', ν ω) + ((∑ ω ∈ L₁, ν ω) + ∑ ω ∈ L₂, ν ω) := by
      calc ∑ ω ∈ F, ν ω ≤ ∑ ω ∈ F' ∪ (L₁ ∪ L₂), ν ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ => hν_nn ω
        _ ≤ (∑ ω ∈ F', ν ω) + ∑ ω ∈ L₁ ∪ L₂, ν ω :=
            sum_union_le_of_nonneg hν_nn
        _ ≤ (∑ ω ∈ F', ν ω) + ((∑ ω ∈ L₁, ν ω) + ∑ ω ∈ L₂, ν ω) :=
            add_le_add le_rfl (sum_union_le_of_nonneg hν_nn)
    dsimp only [c₁] at hL1 hL2
    linarith
  let F'' := F'.filter fun ω =>
    c₁ * fibreMass ν (fun t => (u t, v t)) ω ≤
      ∑ t ∈ F'.filter (fun t => (u t, v t) = (u ω, v ω)), ν t
  have hF''_mass : (5 / 8) * ρ ≤ ∑ ω ∈ F'', ν ω := by
    let L₃ := F'.filter fun ω =>
      ∑ t ∈ F'.filter (fun t => (u t, v t) = (u ω, v ω)), ν t <
        c₁ * fibreMass ν (fun t => (u t, v t)) ω
    have hL3 := heavy_fibre_prune ν hν_nn hν_sum F' (fun t => (u t, v t)) c₁ hc1_pos.le
    have hcov : F' ⊆ F'' ∪ L₃ := by
      intro ω hω
      by_cases hc₁_le'' : c₁ * fibreMass ν (fun t => (u t, v t)) ω ≤
          ∑ t ∈ F'.filter (fun t => (u t, v t) = (u ω, v ω)), ν t
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hc₁_le''⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω, not_le.mp hc₁_le''⟩)
    have hsum2 : ∑ ω ∈ F', ν ω ≤ (∑ ω ∈ F'', ν ω) + ∑ ω ∈ L₃, ν ω :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ => hν_nn ω).trans
        (sum_union_le_of_nonneg hν_nn)
    dsimp only [c₁] at hL3
    linarith
  -- Good pairs `P_good` and difference set `D`.
  let P_good : Finset (↥rest × ↥rest) := F''.image fun ω => (u ω, v ω)
  let D : Finset G := P_good.image fun p => p.1.val - p.2.val
  let U_hit : Finset G := P_good.image fun p => p.1.val
  have hU_sub : U_hit ⊆ rest := by
    intro x hx; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx; exact p.1.prop
  have hU_card : (5 / 8) * ρ * (rest.card : ℝ) ≤ (U_hit.card : ℝ) := by
    have hmaps : ∀ ω ∈ F'', u ω ∈ F''.image u :=
      fun ω hω => Finset.mem_image_of_mem u hω
    have hImg_eq : (F''.image u).card = U_hit.card := by
      have hsub : U_hit = (F''.image u).image Subtype.val := by
        ext x; simp [U_hit, P_good]
      rw [hsub, Finset.card_image_of_injective _ Subtype.val_injective]
    have hfib : ∀ y ∈ F''.image u,
        ∑ ω ∈ F''.filter (fun ω => u ω = y), ν ω ≤ (rest.card : ℝ)⁻¹ := by
      intro y hy
      obtain ⟨ω₀, _, rfl⟩ := Finset.mem_image.mp hy
      have hsub : F''.filter (fun ω => u ω = u ω₀) ⊆ fibreAt u ω₀ := by
        intro ω hω; exact (mem_fibreAt u ω₀ ω).mpr (Finset.mem_filter.mp hω).2
      calc ∑ ω ∈ F''.filter (fun ω => u ω = u ω₀), ν ω
          ≤ fibreMass ν u ω₀ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hν_nn t
        _ = (Fintype.card ↥rest : ℝ)⁻¹ := fibreMass_unif3_outAt hne T hTeq a ω₀
        _ = (rest.card : ℝ)⁻¹ := by rw [Fintype.card_coe]
    have hmass_le : ∑ ω ∈ F'', ν ω ≤ (U_hit.card : ℝ) * (rest.card : ℝ)⁻¹ := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← hImg_eq]
      calc ∑ y ∈ F''.image u, ∑ ω ∈ F''.filter (fun ω => u ω = y), ν ω
          ≤ ∑ _y ∈ F''.image u, (rest.card : ℝ)⁻¹ := Finset.sum_le_sum hfib
        _ = ((F''.image u).card : ℝ) * (rest.card : ℝ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
    have hρ_le' : (5 / 8) * ρ ≤ (U_hit.card : ℝ) / (rest.card : ℝ) := by
      rw [div_eq_mul_inv]; exact hF''_mass.trans hmass_le
    exact (le_div_iff₀ hRpos).mp hρ_le'
  -- Set up slot indexing for `insertion_capture`.
  let S_u : Finset (Leaf3 (m + 1)) := Finset.univ \ S
  let S_b_all : Finset (Leaf3 (m + 1)) := embedChildLeaves b Finset.univ
  let S_v : Finset (Leaf3 (m + 1)) := S_b_all \ S
  have hS_sub_Sb : S ⊆ S_b_all := by
    intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  let SlotType := (↥S_u ⊕ Neg3 m) ⊕ (↥S_v ⊕ Neg3 (m + 1))
  let r : ℕ := Fintype.card SlotType
  have hr_le : r ≤ 4 * 3 ^ (m + 1) := by
    dsimp only [r, SlotType]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_coe, card_neg3, card_neg3]
    have hcardS_le : S_u.card ≤ 3 ^ (m + 1) := by
      calc S_u.card ≤ (Finset.univ : Finset (Leaf3 (m + 1))).card := Finset.card_le_univ _
        _ = 3 ^ (m + 1) := by rw [Finset.card_univ, card_leaf3]
    have hcardS_le' : S_v.card ≤ 3 ^ (m + 1) := by
      calc S_v.card ≤ (Finset.univ : Finset (Leaf3 (m + 1))).card := Finset.card_le_univ _
        _ = 3 ^ (m + 1) := by rw [Finset.card_univ, card_leaf3]
    have hm_le : 3 ^ m ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
    omega
  let eSlot : Fin r ≃ SlotType := (Fintype.equivFin SlotType).symm
  let side : Fin r → Bool := fun j => match eSlot j with | .inl _ => true | .inr _ => false
  let P_err : Finset G := ballOn E (2 * 3 ^ (m + 1))
  have hPsym : -P_err = P_err := neg_ballOn E _
  -- Index `Tree3 ↥rest (m + 1)` into `Fin N` (in `Type 0`) so `W = Fin N × Fin N : Type`.
  let N := Fintype.card (Tree3 ↥rest (m + 1))
  let eTree : Fin N ≃ Tree3 ↥rest (m + 1) := (Fintype.equivFin (Tree3 ↥rest (m + 1))).symm
  let C_const : ℝ := max 1 (512 / ρ ^ 3)
  have hC1 : 1 ≤ C_const := le_max_left _ _
  -- map `(ω₁, ω₂)` to slot letters `(j : Fin r) → ↥rest`.
  let letterOf (ω₁ ω₂ : Tree3 ↥rest (m + 1)) (j : Fin r) : ↥rest :=
    match eSlot j with
    | .inl (.inl x) => leafAt ω₁ x.val
    | .inl (.inr n) => neg3 T (child3 ω₂ b) n
    | .inr (.inl x) => leafAt ω₂ x.val
    | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n
  -- Verify sum identity whenever `Q ω₁ = Q ω₂`.
  have hsum_id : ∀ ω₁ ω₂ : Tree3 ↥rest (m + 1), Q ω₁ = Q ω₂ →
      ((u ω₁).val - (v ω₂).val) -
        ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (letterOf ω₁ ω₂ j).val) -
         (∑ j ∈ Finset.univ.filter (fun j => side j = false), (letterOf ω₁ ω₂ j).val)) ∈
           P_err := by
    intro ω₁ ω₂ hQeq
    -- Split `true` and `false` sums along `eSlot`.
    have hsum_true : ∑ j ∈ Finset.univ.filter (fun j =>
        side j = true), (letterOf ω₁ ω₂ j).val =
        (∑ x ∈ S_u, (leafAt ω₁ x).val) + (∑ n : Neg3 m, (neg3 T (child3 ω₂ b) n).val) :=
          by
      rw [Finset.sum_filter, ← Equiv.sum_comp eSlot.symm]
      let gT : SlotType → G := fun s =>
        match s with
        | .inl (.inl x) => (leafAt ω₁ x.val).val
        | .inl (.inr n) => (neg3 T (child3 ω₂ b) n).val
        | .inr _ => 0
      have hcongr : ∀ s : SlotType,
          (if side (eSlot.symm s) = true then (letterOf ω₁ ω₂ (eSlot.symm s)).val else 0) =
            gT s := by
        intro s; dsimp only [side, letterOf, gT]
        have hsym : eSlot (eSlot.symm s) = s := Equiv.apply_symm_apply eSlot s
        simp only [hsym]
        rcases s with (x | n) | (x | n) <;> rfl
      simp_rw [hcongr]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      dsimp only [gT]
      rw [Finset.sum_const_zero, add_zero, Finset.sum_coe_sort S_u (fun x => (leafAt ω₁ x).val)]
    have hsum_false : ∑ j ∈ Finset.univ.filter (fun j =>
        side j = false), (letterOf ω₁ ω₂ j).val =
        (∑ x ∈ S_v, (leafAt ω₂ x).val) +
          (∑ n : Neg3 (m + 1), (neg3 T (permNode3 (shiftFin3 a) ω₁) n).val) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp eSlot.symm]
      let gF : SlotType → G := fun s =>
        match s with
        | .inl _ => 0
        | .inr (.inl x) => (leafAt ω₂ x.val).val
        | .inr (.inr n) => (neg3 T (permNode3 (shiftFin3 a) ω₁) n).val
      have hcongr : ∀ s : SlotType,
          (if side (eSlot.symm s) = false then (letterOf ω₁ ω₂ (eSlot.symm s)).val else 0) =
            gF s := by
        intro s; dsimp only [side, letterOf, gF]
        have hsym : eSlot (eSlot.symm s) = s := Equiv.apply_symm_apply eSlot s
        simp only [hsym]
        rcases s with (x | n) | (x | n) <;> rfl
      simp_rw [hcongr]
      rw [Fintype.sum_sum_type]
      dsimp only [gF]
      rw [Finset.sum_const_zero, zero_add, Fintype.sum_sum_type]
      dsimp only [gF]
      rw [Finset.sum_coe_sort S_v (fun x => (leafAt ω₂ x).val)]
    -- `∑_{x ∈ S} leafAt ω₁ x = ∑_{x ∈ S} leafAt ω₂ x` cancels.
    have hScancel : ∑ x ∈ S, (leafAt ω₁ x).val = ∑ x ∈ S, (leafAt ω₂ x).val :=
      Finset.sum_congr rfl fun x hx =>
        congrArg Subtype.val ((leafSub_eq_iff S ω₁ ω₂).mp hQeq x hx)
    have hleaf1 : ∑ x : Leaf3 (m + 1), (leafAt (permNode3 (shiftFin3 a) ω₁) x).val =
        (∑ x ∈ S, (leafAt ω₁ x).val) + (∑ x ∈ S_u, (leafAt ω₁ x).val) := by
      have hperm : ∑ x : Leaf3 (m + 1), (leafAt (permNode3 (shiftFin3 a) ω₁) x).val =
          ∑ x : Leaf3 (m + 1), (leafAt ω₁ x).val := by
        rw [← Equiv.sum_comp (permLeaf3 (l := m) (shiftFin3 a)) (fun x =>
          (leafAt (permNode3 (shiftFin3 a) ω₁) x).val)]
        refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => congrArg Subtype.val ?_
        change leafAt (permNode3 (shiftFin3 a) ω₁) (shiftFin3 a i, j) = leafAt ω₁ (i, j)
        rw [leafAt_permNode3, Equiv.symm_apply_apply]
      rw [hperm, ← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hleaf2 : ∑ j : Leaf3 m, (leafAt (child3 ω₂ b) j).val =
        (∑ x ∈ S, (leafAt ω₂ x).val) + (∑ x ∈ S_v, (leafAt ω₂ x).val) := by
      have hsub : ∑ j : Leaf3 m, (leafAt (child3 ω₂ b) j).val =
          ∑ x ∈ S_b_all, (leafAt ω₂ x).val := by
        dsimp only [S_b_all, embedChildLeaves]
        refine (Finset.sum_congr rfl fun j _ => ?_).trans
          (Finset.sum_image (f := fun x : Leaf3 (m + 1) => (leafAt ω₂ x).val)
            (g := fun j : Leaf3 m => ((b, j) : Leaf3 (m + 1)))
            (fun _ _ _ _ h => (Prod.mk.inj h).2)).symm
        rw [leafAt_node]
      rw [hsub, ← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hS_sub_Sb]
    have herr1 := root3_sum_error hEsym T hTerr (m + 1) (permNode3 (shiftFin3 a) ω₁)
    have hroot1 : root3 T (permNode3 (shiftFin3 a) ω₁) = u ω₁ := by
      rw [root3_eq_outTriple_zero, outTriple_permNode3 T hTeq, shiftFin3_symm_zero]
    rw [hroot1, hleaf1] at herr1
    have herr2 := root3_sum_error hEsym T hTerr m (child3 ω₂ b)
    change (v ω₂).val - _ ∈ ballOn E (3 ^ m) at herr2
    rw [hleaf2] at herr2
    have hsub_err := sub_mem_ballOn herr1 herr2
    have hdiff_eq : ((u ω₁).val - (v ω₂).val) -
        ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (letterOf ω₁ ω₂ j).val) -
         (∑ j ∈ Finset.univ.filter (fun j => side j = false), (letterOf ω₁ ω₂ j).val)) =
        ((u ω₁).val -
          (((∑ x ∈ S, (leafAt ω₁ x).val) + ∑ x ∈ S_u, (leafAt ω₁ x).val) -
          ∑ n : Neg3 (m + 1), (neg3 T (permNode3 (shiftFin3 a) ω₁) n).val)) -
        ((v ω₂).val -
          (((∑ x ∈ S, (leafAt ω₂ x).val) + ∑ x ∈ S_v, (leafAt ω₂ x).val) -
          ∑ n : Neg3 m, (neg3 T (child3 ω₂ b) n).val)) := by
      rw [hsum_true, hsum_false, hScancel]; abel
    rw [hdiff_eq]
    have hrad : 3 ^ (m + 1) + 3 ^ m ≤ 2 * 3 ^ (m + 1) := by
      have : 3 ^ m ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
      omega
    exact ballOn_mono Subset.rfl hrad hsub_err
  -- Witness for each `z ∈ D` via `insertion_capture`.
  have hwit : ∀ z ∈ D, ∃ (W : Type) (_ : Fintype W) (ν_w : W → ℝ)
      (a_w : W → (j : Fin r) → ↥rest),
      (∀ w, 0 ≤ ν_w w) ∧ (∑ w, ν_w w = 1) ∧
      (∀ w, 0 < ν_w w →
        z - ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a_w w j).val) -
          (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a_w w j).val)) ∈ P_err) ∧
      (∀ (sd : Bool) (J : Finset (Fin r)), J.Nonempty → (∀ j ∈ J, side j = sd) →
        ∀ t : (j : ↥J) → ↥rest,
          ∑ w ∈ Finset.univ.filter (fun w => ∀ j : ↥J, a_w w j.val = t j), ν_w w ≤
            C_const * (K : ℝ) ^ J.card / ∏ _j ∈ J, (rest.card : ℝ)) := by
    intro z hz
    obtain ⟨⟨u₀, v₀⟩, hp_mem, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ω₀, hω₀F'', hω₀uv⟩ := Finset.mem_image.mp hp_mem
    obtain ⟨hu₀, hv₀⟩ := Prod.mk.inj hω₀uv
    -- Fibre `F'_{u₀,v₀}` and mass `Z_uv ≥ c₁ * fibreMass(u, v) > 0`.
    let F_uv := F'.filter fun t => u t = u₀ ∧ v t = v₀
    let Z_uv : ℝ := ∑ t ∈ F_uv, ν t
    have hZ_uv_ge : c₁ * fibreMass ν (fun t => (u t, v t)) ω₀ ≤ Z_uv := by
      have hfilter := (Finset.mem_filter.mp hω₀F'').2
      have hfeq : F_uv = F'.filter (fun t => (u t, v t) = (u ω₀, v ω₀)) := by
        ext t; simp [F_uv, hu₀, hv₀]
      dsimp only [Z_uv]; rwa [hfeq]
    have hZ_uv_pos : 0 < Z_uv :=
      lt_of_lt_of_le (mul_pos hc1_pos (fibreMass_pos hν_pos _ _)) hZ_uv_ge
    -- Conditional masses `Z_u q` and `Z_v q` for `q ∈ Q_supp`.
    let Q_supp := F_uv.image Q
    let F_uq (q : Leaf3 (m + 1) → Option ↥rest) := F.filter fun t => u t = u₀ ∧ Q t = q
    let F_vq (q : Leaf3 (m + 1) → Option ↥rest) := F.filter fun t => v t = v₀ ∧ Q t = q
    let F_uvq (q : Leaf3 (m + 1) → Option ↥rest) := F_uv.filter fun t => Q t = q
    let Z_u (q : Leaf3 (m + 1) → Option ↥rest) : ℝ := ∑ t ∈ F_uq q, ν t
    let Z_v (q : Leaf3 (m + 1) → Option ↥rest) : ℝ := ∑ t ∈ F_vq q, ν t
    let p_q (q : Leaf3 (m + 1) → Option ↥rest) : ℝ := (∑ t ∈ F_uvq q, ν t) / Z_uv
    have hZu_ge : ∀ q ∈ Q_supp, ∃ ω_q ∈ F', u ω_q = u₀ ∧ v ω_q = v₀ ∧
        Q ω_q = q ∧
        c₁ * fibreMass ν (fun t => (u t, Q t)) ω_q ≤ Z_u q ∧
        c₁ * fibreMass ν (fun t => (v t, Q t)) ω_q ≤ Z_v q := by
      intro q hq
      obtain ⟨ω_q, hω_q, hQq⟩ := Finset.mem_image.mp hq
      obtain ⟨hω_qF', huq, hvq⟩ := Finset.mem_filter.mp hω_q
      obtain ⟨_, hc₁_le, hc₁_le'⟩ := Finset.mem_filter.mp hω_qF'
      have hfeq1 : F_uq q = F.filter (fun t => (u t, Q t) = (u ω_q, Q ω_q)) := by
        ext t; simp [F_uq, huq, hQq]
      have hfeq2 : F_vq q = F.filter (fun t => (v t, Q t) = (v ω_q, Q ω_q)) := by
        ext t; simp [F_vq, hvq, hQq]
      exact ⟨ω_q, hω_qF', huq, hvq, hQq,
        by dsimp only [Z_u]; rwa [hfeq1], by dsimp only [Z_v]; rwa [hfeq2]⟩
    have hZu_pos : ∀ q ∈ Q_supp, 0 < Z_u q := fun q hq => by
      obtain ⟨ω_q, _, _, _, _, hge, _⟩ := hZu_ge q hq
      exact lt_of_lt_of_le (mul_pos hc1_pos (fibreMass_pos hν_pos _ _)) hge
    have hZv_pos : ∀ q ∈ Q_supp, 0 < Z_v q := fun q hq => by
      obtain ⟨ω_q, _, _, _, _, _, hge⟩ := hZu_ge q hq
      exact lt_of_lt_of_le (mul_pos hc1_pos (fibreMass_pos hν_pos _ _)) hge
    -- Define the resampling law `ν_w` on `Fin N × Fin N`.
    let ν_w (w : Fin N × Fin N) : ℝ :=
      let ω₁ := eTree w.1; let ω₂ := eTree w.2
      if h : Q ω₁ ∈ Q_supp ∧ ω₁ ∈ F_uq (Q ω₁) ∧ ω₂ ∈ F_vq (Q ω₁)
      then p_q (Q ω₁) * (ν ω₁ / Z_u (Q ω₁)) * (ν ω₂ / Z_v (Q ω₁))
      else 0
    let a_w (w : Fin N × Fin N) : (j : Fin r) → ↥rest := letterOf (eTree w.1) (eTree w.2)
    refine ⟨Fin N × Fin N, inferInstance, ν_w, a_w, ?_, ?_, ?_, ?_⟩
    · -- Nonnegativity of `ν_w`.
      intro w; dsimp only [ν_w]
      split_ifs with h
      · have hpq : 0 ≤ p_q (Q (eTree w.1)) :=
          div_nonneg (Finset.sum_nonneg fun t _ => hν_nn t) hZ_uv_pos.le
        exact mul_nonneg (mul_nonneg hpq (div_nonneg (hν_nn _) (hZu_pos _ h.1).le))
          (div_nonneg (hν_nn _) (hZv_pos _ h.1).le)
      · exact le_rfl
    · -- `∑ w, ν_w w = 1`.
      let gTot (ω₁ ω₂ : Tree3 ↥rest (m + 1)) : ℝ :=
        if (True ∧ True) ∧ Q ω₁ ∈ Q_supp ∧ ω₁ ∈ F_uq (Q ω₁) ∧
          ω₂ ∈ F_vq (Q ω₁)
        then p_q (Q ω₁) * (ν ω₁ / Z_u (Q ω₁)) * (ν ω₂ / Z_v (Q ω₁)) else 0
      have hre : ∑ w : Fin N × Fin N, ν_w w =
          ∑ ω₁ : Tree3 ↥rest (m + 1), ∑ ω₂ : Tree3 ↥rest (m + 1),
            gTot ω₁ ω₂ := by
        rw [Fintype.sum_prod_type]
        have hpw : ∀ x y : Fin N, ν_w (x, y) = gTot (eTree x) (eTree y) := fun x y => by
          dsimp only [ν_w, gTot]
          by_cases h : Q (eTree x) ∈ Q_supp ∧ eTree x ∈ F_uq (Q (eTree x)) ∧
              eTree y ∈ F_vq (Q (eTree x))
          · simp [h]
          · simp [h]
        simp_rw [hpw]
        rw [Equiv.sum_comp eTree (fun ω₁ => ∑ y : Fin N, gTot ω₁ (eTree y))]
        exact Finset.sum_congr rfl fun ω₁ _ => Equiv.sum_comp eTree (gTot ω₁)
      rw [hre]
      have hsplit := sum_prod_resamp_filter Q_supp Q F_uq F_vq
        (fun q ω₁ hω₁ => (Finset.mem_filter.mp hω₁).2.2)
        (fun _ => True) (fun _ => True) p_q
        (fun q ω₁ => ν ω₁ / Z_u q) (fun q ω₂ => ν ω₂ / Z_v q)
      rw [show (∑ ω₁, ∑ ω₂, gTot ω₁ ω₂) = ∑ q ∈ Q_supp, p_q q *
          ((∑ ω₁ ∈ F_uq q, ν ω₁ / Z_u q) * (∑ ω₂ ∈ F_vq q, ν ω₂ / Z_v q)) by
        simpa only [gTot, Finset.filter_true] using hsplit]
      have hterm : ∀ q ∈ Q_supp,
          p_q q *
            ((∑ ω₁ ∈ F_uq q, ν ω₁ / Z_u q) * (∑ ω₂ ∈ F_vq q, ν ω₂ / Z_v q)) =
            p_q q := by
        intro q hq
        rw [← Finset.sum_div, ← Finset.sum_div,
          div_self (hZu_pos q hq).ne', div_self (hZv_pos q hq).ne', mul_one, mul_one]
      rw [Finset.sum_congr rfl hterm]
      dsimp only [p_q]
      rw [← Finset.sum_div]
      have hfib : ∑ q ∈ Q_supp, ∑ t ∈ F_uvq q, ν t = Z_uv :=
        Finset.sum_fiberwise_of_maps_to (fun t ht => Finset.mem_image_of_mem Q ht) ν
      rw [hfib, div_self hZ_uv_pos.ne']
    · -- Support error lies in `P_err`.
      intro w hw
      have hcond : Q (eTree w.1) ∈ Q_supp ∧ eTree w.1 ∈ F_uq (Q (eTree w.1)) ∧
          eTree w.2 ∈ F_vq (Q (eTree w.1)) := by
        by_contra hc; dsimp only [ν_w] at hw; rw [dite_eq_right hc] at hw; linarith
      have hu1 : u (eTree w.1) = u₀ := (Finset.mem_filter.mp hcond.2.1).2.1
      have hv2 : v (eTree w.2) = v₀ := (Finset.mem_filter.mp hcond.2.2).2.1
      have hQeq : Q (eTree w.1) = Q (eTree w.2) := (Finset.mem_filter.mp hcond.2.2).2.2.symm
      simpa only [a_w, hu1, hv2] using hsum_id (eTree w.1) (eTree w.2) hQeq
    · -- Prescription bound for both `sd = true` and `sd = false`.
      intro sd J hJne hJside t
      -- Factor the event `∀ j : ↥J, letterOf ω₁ ω₂ j.val = t j` into `ω₁`-constraint
      -- and `ω₂`-constraint.
      have hsum_q : ∑ w ∈ Finset.univ.filter (fun w =>
          ∀ j : ↥J, a_w w j.val = t j), ν_w w =
          ∑ q ∈ Q_supp, p_q q *
            ((∑ ω₁ ∈ (F_uq q).filter (fun ω₁ => ∀ j : ↥J, match eSlot j.val with
                | .inl (.inl x) => leafAt ω₁ x.val = t j
                | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
                | _ => True), ν ω₁ / Z_u q) *
             (∑ ω₂ ∈ (F_vq q).filter (fun ω₂ => ∀ j : ↥J, match eSlot j.val with
                | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
                | .inr (.inl x) => leafAt ω₂ x.val = t j
                | _ => True), ν ω₂ / Z_v q)) := by
        -- Reindex `Fin N × Fin N` to `Tree3 × Tree3` and partition by `q = Q ω₁ ∈ Q_supp`.
        let P₁ (ω₁ : Tree3 ↥rest (m + 1)) : Prop :=
          ∀ j : ↥J, match eSlot j.val with
            | .inl (.inl x) => leafAt ω₁ x.val = t j
            | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
            | _ => True
        let P₂ (ω₂ : Tree3 ↥rest (m + 1)) : Prop :=
          ∀ j : ↥J, match eSlot j.val with
            | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
            | .inr (.inl x) => leafAt ω₂ x.val = t j
            | _ => True
        have hsplit_pred (ω₁ ω₂ : Tree3 ↥rest (m + 1)) :
            (∀ j : ↥J, letterOf ω₁ ω₂ j.val = t j) ↔ P₁ ω₁ ∧ P₂ ω₂ := by
          constructor
          · intro h; refine ⟨fun j => ?_, fun j => ?_⟩
            · have hj := h j; dsimp only [letterOf] at hj
              cases hslot : eSlot j.val with
              | inl s =>
                cases s with
                | inl x => simpa only [hslot] using hj
                | inr n => trivial
              | inr s =>
                cases s with
                | inl x => trivial
                | inr n => simpa only [hslot] using hj
            · have hj := h j; dsimp only [letterOf] at hj
              cases hslot : eSlot j.val with
              | inl s =>
                cases s with
                | inl x => trivial
                | inr n => simpa only [hslot] using hj
              | inr s =>
                cases s with
                | inl x => simpa only [hslot] using hj
                | inr n => trivial
          · rintro ⟨hc₁_le, hc₁_le'⟩ j
            have hj1 := hc₁_le j; have hj2 := hc₁_le' j
            dsimp only [letterOf]
            cases hslot : eSlot j.val with
            | inl s =>
              cases s with
              | inl x => simpa only [hslot] using hj1
              | inr n => simpa only [hslot] using hj2
            | inr s =>
              cases s with
              | inl x => simpa only [hslot] using hj2
              | inr n => simpa only [hslot] using hj1
        let gFilt (ω₁ ω₂ : Tree3 ↥rest (m + 1)) : ℝ :=
          if (P₁ ω₁ ∧ P₂ ω₂) ∧ Q ω₁ ∈ Q_supp ∧ ω₁ ∈ F_uq (Q ω₁) ∧
            ω₂ ∈ F_vq (Q ω₁)
          then p_q (Q ω₁) * (ν ω₁ / Z_u (Q ω₁)) * (ν ω₂ / Z_v (Q ω₁)) else 0
        have hre : ∑ w ∈ Finset.univ.filter (fun w => ∀ j : ↥J, a_w w j.val = t j), ν_w w =
            ∑ ω₁ : Tree3 ↥rest (m + 1), ∑ ω₂ : Tree3 ↥rest (m + 1),
              gFilt ω₁ ω₂ := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          have hpw : ∀ x y : Fin N,
              (if ∀ j : ↥J, a_w (x, y) j.val = t j then ν_w (x, y) else 0) =
                gFilt (eTree x) (eTree y) := fun x y => by
            dsimp only [ν_w, a_w, gFilt]
            by_cases ha' : ∀ j : ↥J, letterOf (eTree x) (eTree y) j.val = t j
            · have ha'' : P₁ (eTree x) ∧ P₂ (eTree y) := (hsplit_pred _ _).mp ha'
              rw [ite_eq_left ha']
              by_cases hb' : Q (eTree x) ∈ Q_supp ∧ eTree x ∈ F_uq (Q (eTree x)) ∧
                  eTree y ∈ F_vq (Q (eTree x))
              · rw [dite_eq_left hb', ite_eq_left ⟨ha'', hb'⟩]
              · rw [dite_eq_right hb', ite_eq_right (fun h => hb' h.2)]
            · have ha'' : ¬ (P₁ (eTree x) ∧ P₂ (eTree y)) := mt (hsplit_pred _ _).mpr ha'
              rw [ite_eq_right ha', ite_eq_right (fun h => ha'' h.1)]
          simp_rw [hpw]
          rw [Equiv.sum_comp eTree (fun ω₁ => ∑ y : Fin N, gFilt ω₁ (eTree y))]
          exact Finset.sum_congr rfl fun ω₁ _ => Equiv.sum_comp eTree (gFilt ω₁)
        rw [hre]
        exact sum_prod_resamp_filter Q_supp Q F_uq F_vq
          (fun q ω₁ hω₁ => (Finset.mem_filter.mp hω₁).2.2) P₁ P₂ p_q
          (fun q ω₁ => ν ω₁ / Z_u q) (fun q ω₂ => ν ω₂ / Z_v q)
      rw [hsum_q]
      -- Simplify `∏ _j ∈ J, (rest.card : ℝ) = (rest.card : ℝ) ^ J.card`.
      rw [Finset.prod_const]
      have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
      have hc1_le1 : c₁ ≤ 1 := by
        have hFle : ∑ ω ∈ F, ν ω ≤ 1 := by
          rw [← hν_sum]; exact Finset.sum_le_univ_sum_of_nonneg hν_nn
        dsimp only [c₁]; linarith
      have hC_ge3 : c₁⁻¹ * c₁⁻¹ * c₁⁻¹ ≤ C_const := by
        dsimp only [C_const, c₁]
        have : (ρ / 8)⁻¹ * (ρ / 8)⁻¹ * (ρ / 8)⁻¹ = 512 / ρ ^ 3 := by field_simp; ring
        rw [this]; exact le_max_right _ _
      have hC_ge2 : c₁⁻¹ * c₁⁻¹ ≤ C_const := by
        have hc₁_one : 1 ≤ c₁⁻¹ := (one_le_inv₀ hc1_pos).mpr hc1_le1
        have hc₁_le' : c₁⁻¹ * c₁⁻¹ ≤ c₁⁻¹ * c₁⁻¹ * c₁⁻¹ := by
            nlinarith only [hc₁_one]
        exact hc₁_le'.trans hC_ge3
      have hC_ge1 : 1 / c₁ ≤ C_const := by
        rw [one_div]
        have hc₁_one : 1 ≤ c₁⁻¹ := (one_le_inv₀ hc1_pos).mpr hc1_le1
        have hc₁_le' : c₁⁻¹ ≤ c₁⁻¹ * c₁⁻¹ := by nlinarith only [hc₁_one]
        exact hc₁_le'.trans hC_ge2
      -- Condition on the side of the prescribed coordinate.
      have hpq_sum : ∑ q ∈ Q_supp, p_q q = 1 := by
        dsimp only [p_q]; rw [← Finset.sum_div,
          Finset.sum_fiberwise_of_maps_to (fun t ht => Finset.mem_image_of_mem Q ht) ν,
          div_self hZ_uv_pos.ne']
      have hZu_ge' : ∀ q ∈ Q_supp, ∃ ω_q ∈ cancelEvent T E_3 s lam δ m a b S_b,
          outTriple T ω_q a = u₀ ∧ inTriple T ω_q b = v₀ ∧
          leafSub (embedChildLeaves b S_b) ω_q = q ∧
          c₁ * fibreMass (unif3 ↥rest (m + 1))
            (fun t => (outTriple T t a, leafSub (embedChildLeaves b S_b) t)) ω_q ≤ Z_u q ∧
          c₁ * fibreMass (unif3 ↥rest (m + 1))
            (fun t => (inTriple T t b, leafSub (embedChildLeaves b S_b) t)) ω_q ≤ Z_v q := by
        intro q hq
        obtain ⟨ω_q, hω_qF', huq, hvq, hQq, hc₁_le, hc₁_le'⟩ := hZu_ge q hq
        exact ⟨ω_q, (Finset.mem_filter.mp hω_qF').1, huq, hvq, hQq, hc₁_le, hc₁_le'⟩
      cases sd
      · exact cancel_prescribed_false hRne T hTeq E_3 hK hs hlam9 hδ hδ_small hcard'
          hK_leaf hK_neg hK_lam hc1_pos hC_ge1 hC_ge2 hC_ge3 a b S_b u₀ v₀ ω₀ hu₀ hv₀
          Q_supp F_uq F_vq F_uvq Z_uv Z_u Z_v p_q hZ_uv_pos hZ_uv_ge (fun _ => rfl) hpq_sum
          (fun _ => rfl) (fun _ => rfl)
          (fun q ω hω => ⟨(Finset.mem_filter.mp hω).1, (Finset.mem_filter.mp hω).2.1,
            (Finset.mem_filter.mp hω).2.2⟩)
          (fun q ω hω => ⟨(Finset.mem_filter.mp hω).1, (Finset.mem_filter.mp hω).2.1,
            (Finset.mem_filter.mp hω).2.2⟩)
          (fun q ω hω =>
            let hfilter := Finset.mem_filter.mp hω
            let hfilter' := Finset.mem_filter.mp hfilter.1
            ⟨hfilter'.2.1, hfilter'.2.2, hfilter.2⟩)
          hZu_ge' S_u S_v (fun x hx => Finset.mem_sdiff.mp hx) eSlot J hJne
          (fun j hj => hJside j hj) t
      · exact cancel_prescribed_true hRne T hTeq E_3 hK hs hlam9 hδ hδ_small hcard'
          hK_leaf hK_neg hK_lam hc1_pos hC_ge1 hC_ge2 hC_ge3 a b S_b u₀ v₀ ω₀ hu₀ hv₀
          Q_supp F_uq F_vq F_uvq Z_uv Z_u Z_v p_q hZ_uv_pos hZ_uv_ge (fun _ => rfl) hpq_sum
          (fun _ => rfl) (fun _ => rfl)
          (fun q ω hω => ⟨(Finset.mem_filter.mp hω).1, (Finset.mem_filter.mp hω).2.1,
            (Finset.mem_filter.mp hω).2.2⟩)
          (fun q ω hω => ⟨(Finset.mem_filter.mp hω).1, (Finset.mem_filter.mp hω).2.1,
            (Finset.mem_filter.mp hω).2.2⟩)
          (fun q ω hω =>
            let hfilter := Finset.mem_filter.mp hω
            let hfilter' := Finset.mem_filter.mp hfilter.1
            ⟨hfilter'.2.1, hfilter'.2.2, hfilter.2⟩)
          hZu_ge' S_u S_v (fun x hx => (Finset.mem_sdiff.mp hx).2) eSlot J hJne
          (fun j hj => hJside j hj) t
  -- Invoke `insertion_capture` on `D`.
  obtain ⟨B, _, hBcard, hDcov⟩ :=
    insertion_capture (R := fun _ : Fin r => rest) hK (fun _ => hRne) side hPsym hC1 hwit
  have hD_card_le : D.card ≤ rest.card ^ 2 := by
    calc D.card ≤ P_good.card := Finset.card_image_le
      _ ≤ Fintype.card (↥rest × ↥rest) := Finset.card_le_univ _
      _ = rest.card ^ 2 := by rw [Fintype.card_prod, Fintype.card_coe, sq]
  refine ⟨B, U_hit, hU_sub, hU_card, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨u₀, v₀⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ω₀, hω₀F'', hω₀uv⟩ := Finset.mem_image.mp hp
    obtain ⟨hu₀, hv₀⟩ := Prod.mk.inj hω₀uv
    have hω₀F : ω₀ ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hω₀F'').1).1
    have hne_uv : u₀ ≠ v₀ := by
      rw [← hu₀, ← hv₀]; exact (Finset.mem_filter.mp hω₀F).2.2.2.2.2
    have hmemD : u₀.val - v₀.val ∈ D := Finset.mem_image.mpr ⟨(u₀, v₀), hp, rfl⟩
    have hmem := hDcov hmemD
    obtain ⟨b₁, hb₁, b₂, hb₂, heq⟩ := Finset.mem_add.mp hmem
    refine ⟨v₀.val, v₀.prop, fun h => hne_uv (Subtype.ext h.symm),
      Finset.mem_add.mpr ⟨b₁, hb₁, b₂,
        ballOn_mono Subset.rfl (Nat.mul_le_mul_left 2 hD_card_le) hb₂, heq⟩⟩
  · -- Monotonicity from `r ≤ 4 * 3 ^ (m + 1)`.
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogR_nn : 0 ≤ Real.log (2 * (rest.card : ℝ)) :=
      Real.log_nonneg (by have : 1 ≤ rest.card :=
        Finset.card_pos.mpr hRne; linarith [show (1 : ℝ) ≤ rest.card by exact_mod_cast this])
    have hsum_r : ∑ _j : Fin r, Real.log (2 * (rest.card : ℝ)) / Real.log 2 =
        (r : ℝ) * Real.log (2 * (rest.card : ℝ)) / Real.log 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
    rw [hsum_r] at hBcard
    have hr_leR : (r : ℝ) ≤ ((4 * 3 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hr_le
    have h3pow : (3 : ℝ) ^ r ≤ (3 : ℝ) ^ (4 * 3 ^ (m + 1)) :=
      pow_le_pow_right₀ (by norm_num) hr_le
    refine hBcard.trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3pow (by norm_num)) (by positivity)) ?_
      (by positivity) (by positivity)
    have hmul : 2 * (K : ℝ) * (r : ℝ) * Real.log (2 * (rest.card : ℝ)) / Real.log 2 ≤
        2 * (K : ℝ) * ((4 * 3 ^ (m + 1) : ℕ) : ℝ) * Real.log (2 * (rest.card : ℝ)) /
          Real.log 2 := by
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      have : 2 * (K : ℝ) * (r : ℝ) ≤ 2 * (K : ℝ) * ((4 * 3 ^ (m + 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hr_leR (by positivity)
      exact mul_le_mul_of_nonneg_right this hlogR_nn
    have hassoc : 2 * (K : ℝ) * ((r : ℝ) * Real.log (2 * (rest.card : ℝ)) / Real.log 2) =
        2 * (K : ℝ) * (r : ℝ) * Real.log (2 * (rest.card : ℝ)) / Real.log 2 := by ring
    linarith

/-- Finitary cancellation claim: under packing halt on `R_0 ⊇ rest`, no cancellation event
`cancelEvent ... m a b S_b` can have probability `≥ ρ_min`. -/
theorem cancellation_prob_lt
    {rest R_0 F_0 F_E : Finset G} {r_0 r_E M_mark M_rad : ℕ} {θ_stop : ℝ}
    (hRne : rest.Nonempty) (hRsub : rest ⊆ R_0)
    (hpack : PackingHalted R_0 F_0 r_0 M_mark M_rad θ_stop)
    (T : Equiv.Perm (Fin 3 → ↥rest))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ↥rest), T (u ∘ σ) = (T u) ∘ σ)
    (hTerr : ∀ u : Fin 3 → ↥rest,
      (∑ i, (u i).val) - (∑ i, (T u i).val) ∈ ballOn F_E r_E)
    (E_3 : Finset (Fin 3 → ↥rest))
    {m K : ℕ} (hK : 1 ≤ K) {s lam δ ρ_min : ℝ}
    (hs : 1 <
      s) (hlam9 : 9 / 10 < lam) (hδ : 0 ≤ δ) (hδ_small : 15 * (4 : ℝ) ^ m * δ < 1 / 10)
    (hcard : (rest.card : ℝ) ≤ s ^ 2)
    (hK_leaf : s ^ (lam + (4 : ℝ) ^ (m + 1) * δ) ≤ (K : ℝ))
    (hK_neg : s ^ (1 / 10 + 4 * (4 : ℝ) ^ (m + 1) * δ + 3 * δ) ≤ (K : ℝ))
    (hK_lam : s ^ lam ≤ (K : ℝ))
    (hρ_pos : 0 < ρ_min)
    (hmark_bud : let r_slot : ℕ := 4 * 3 ^ (m + 1)
      ((F_E \ F_0).card : ℝ) + 64 * (3 : ℝ) ^ r_slot * max 1 (512 / ρ_min ^ 3) *
        (3 + 2 * (K : ℝ) * (r_slot : ℝ) * Real.log (2 * (rest.card : ℝ)) / Real.log 2) ≤
        (M_mark : ℝ))
    (hrad_bud : let r_slot : ℕ := 4 * 3 ^ (m + 1)
      64 * (3 : ℝ) ^ r_slot * max 1 (512 / ρ_min ^ 3) *
        (3 + 2 * (K : ℝ) * (r_slot : ℝ) * Real.log (2 * (rest.card : ℝ)) / Real.log 2) +
        ((4 * 3 ^ (m + 1) * rest.card ^ 2 * r_E : ℕ) : ℝ) ≤ ((M_rad * r_0 : ℕ) : ℝ))
    (hdens : θ_stop * (R_0.card : ℝ) < (5 / 8) * ρ_min * (rest.card : ℝ))
    (a b : Fin 3) (S_b : Finset (Leaf3 m)) :
    ∑ ω ∈ cancelEvent T E_3 s lam δ m a b S_b, unif3 ↥rest (m + 1) ω < ρ_min := by
  by_contra hge
  push Not at hge
  obtain ⟨B, U_hit, hUsub, hUcard, hUpair, hBcard⟩ :=
    cancel_resampling_capture hRne (neg_ballOn F_E r_E)
      T hTeq hTerr E_3 hK hs hlam9 hδ hδ_small hcard hK_leaf hK_neg hK_lam
      a b S_b hρ_pos hge
  let F_new : Finset G := (F_E \ F_0) ∪ B
  have hFnew_card : F_new.card ≤ M_mark := by
    have hcardF_le : (F_new.card : ℝ) ≤ ((F_E \ F_0).card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast Finset.card_union_le (F_E \ F_0) B
    have hcardF_le' : (F_new.card : ℝ) ≤ (M_mark : ℝ) := hcardF_le.trans (by linarith)
    exact_mod_cast hcardF_le'
  have hrad_le : B.card + 4 * 3 ^ (m + 1) * rest.card ^ 2 * r_E ≤ M_rad * r_0 := by
    have hcardB_le : ((B.card + 4 * 3 ^ (m + 1) * rest.card ^ 2 * r_E : ℕ) : ℝ) ≤
        ((M_rad * r_0 : ℕ) : ℝ) := by
      dsimp only at hBcard hrad_bud
      push_cast at hBcard hrad_bud ⊢; linarith
    exact_mod_cast hcardB_le
  have hFE_sub : F_E ⊆ F_0 ∪ F_new := by
    intro x hx
    by_cases hx0 : x ∈ F_0
    · exact Finset.mem_union_left _ hx0
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx0⟩))
  have hB_sub : B ⊆ F_0 ∪ F_new := fun x hx =>
    Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have hU_in_filt : U_hit ⊆ R_0.filter fun x => ∃ y ∈ R_0, y ≠ x ∧
      x - y ∈ ballOn (F_0 ∪ F_new) (M_rad * r_0) := by
    intro x hx
    obtain ⟨y, hyR, hyne, hxy⟩ := hUpair x hx
    refine Finset.mem_filter.mpr ⟨hRsub (hUsub hx), y, hRsub hyR, hyne, ?_⟩
    obtain ⟨b₁, hb₁, b₂, hb₂, heq⟩ := Finset.mem_add.mp hxy
    have hb₁' : b₁ ∈ ballOn (F_0 ∪ F_new) B.card :=
      ballOn_mono hB_sub le_rfl hb₁
    have hb₂_1 : b₂ ∈
        ballOn (ballOn F_E r_E) (2 * rest.card ^ 2 * (2 * 3 ^ (m + 1))) :=
      ballOn_ballOn_subset (ballOn F_E r_E)
        (2 * rest.card ^ 2) (2 * 3 ^ (m + 1)) hb₂
    have hb₂_2 : b₂ ∈ ballOn F_E (2 * rest.card ^ 2 * (2 * 3 ^ (m + 1)) * r_E) :=
      ballOn_ballOn_subset F_E _ r_E hb₂_1
    have hb₂' : b₂ ∈ ballOn (F_0 ∪ F_new) (4 * 3 ^ (m + 1) * rest.card ^ 2 * r_E) := by
      have hmul : 2 * rest.card ^ 2 * (2 * 3 ^ (m + 1)) * r_E =
          4 * 3 ^ (m + 1) * rest.card ^ 2 * r_E := by ring
      rw [hmul] at hb₂_2
      exact ballOn_mono hFE_sub le_rfl hb₂_2
    rw [← heq]
    exact ballOn_mono Subset.rfl hrad_le (add_mem_ballOn hb₁' hb₂')
  have hpack_bound := hpack F_new hFnew_card
  have hcard_le : (U_hit.card : ℝ) ≤
      ((R_0.filter fun x => ∃ y ∈ R_0, y ≠ x ∧
        x - y ∈ ballOn (F_0 ∪ F_new) (M_rad * r_0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hU_in_filt
  linarith

end CancellationTheorem

end TripleSums
