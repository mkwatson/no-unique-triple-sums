/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.LossWindow

/-!
We estimate the probability of cancellation when some coordinates of the ternary tree have been
fixed. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Each child of a uniform ternary tree has the uniform law at the preceding height. -/
private lemma fibreMass_unif3_child_proj {β : Type*} [DecidableEq β]
    (hne : Nonempty α) {m : ℕ} (b : Fin 3) (g : Tree3 α m → β) (ω : Tree3 α (m + 1)) :
    fibreMass (unif3 α (m + 1)) (fun u => g (child3 u b)) ω =
      fibreMass (unif3 α m) g (child3 ω b) := by
  have hunit (t : Tree3 α m) : fibreMass (unif3 α m) (fun _ : Tree3 α m => ()) t = 1 := by
    unfold fibreMass fibreAt; simp [unif3_sum hne m]
  rcases b with ⟨_ | _ | _ | k, hk⟩
  · have hbox : fibreAt (fun u => g (child3 u ⟨0, hk⟩)) ω =
        fibreAt (fun u => (g (child3 u 0), (), ())) ω := by
      ext u; simp only [mem_fibreAt, Prod.mk.injEq, and_true]; rfl
    have heq : fibreMass (unif3 α (m + 1)) (fun u => g (child3 u ⟨0, hk⟩)) ω =
        fibreMass (unif3 α (m + 1)) (fun u => (g (child3 u 0), (), ())) ω := by
      unfold fibreMass; rw [hbox]
    rw [heq, fibreMass_unif3_children g (fun _ => ()) (fun _ => ()) ω,
      hunit, hunit, mul_one, mul_one]
    rfl
  · have hbox : fibreAt (fun u => g (child3 u ⟨1, hk⟩)) ω =
        fibreAt (fun u => ((), g (child3 u 1), ())) ω := by
      ext u; simp only [mem_fibreAt, Prod.mk.injEq, true_and, and_true]; rfl
    have heq : fibreMass (unif3 α (m + 1)) (fun u => g (child3 u ⟨1, hk⟩)) ω =
        fibreMass (unif3 α (m + 1)) (fun u => ((), g (child3 u 1), ())) ω := by
      unfold fibreMass; rw [hbox]
    rw [heq, fibreMass_unif3_children (fun _ => ()) g (fun _ => ()) ω,
      hunit, hunit, one_mul, mul_one]
    rfl
  · have hbox : fibreAt (fun u => g (child3 u ⟨2, hk⟩)) ω =
        fibreAt (fun u => ((), (), g (child3 u 2))) ω := by
      ext u; simp only [mem_fibreAt, Prod.mk.injEq, true_and]; rfl
    have heq : fibreMass (unif3 α (m + 1)) (fun u => g (child3 u ⟨2, hk⟩)) ω =
        fibreMass (unif3 α (m + 1)) (fun u => ((), (), g (child3 u 2))) ω := by
      unfold fibreMass; rw [hbox]
    rw [heq, fibreMass_unif3_children (fun _ => ()) (fun _ => ()) g ω,
      hunit, hunit, one_mul, one_mul]
    rfl
  · omega

/-- Exact independence ratio: if `S` lies inside child `b`, conditioning `leafSub S` on
`inTriple T` gives the exact same conditional probability as conditioning on `inTriple T · b`.
-/
lemma fibreMass_leafSub_M0_eq (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    {m : ℕ} (b : Fin 3) (S_b : Finset (Leaf3 m)) (ω : Tree3 α (m + 1)) :
    let S := embedChildLeaves b S_b
    fibreMass (unif3 α (m + 1)) (fun u => (leafSub S u, inTriple T u)) ω *
      (Fintype.card α : ℝ) ^ 2 =
    fibreMass (unif3 α (m + 1)) (fun u => (leafSub S u, inTriple T u b)) ω := by
  classical
  intro S
  have hS_res (c : Fin 3) :
      restrictChildLeaves c S = if c = b then S_b else ∅ := by
    ext j
    dsimp only [S]
    rw [mem_restrictChildLeaves]
    let x : Leaf3 (m + 1) := (c, j)
    change x ∈ embedChildLeaves b S_b ↔ _
    rw [mem_embedChildLeaves]
    dsimp only [x]
    split_ifs with hcb
    · subst hcb; simp
    · simp [hcb]
  have hM0_box : fibreAt (fun u => (leafSub S u, inTriple T u)) ω =
      fibreAt (fun u =>
        ((leafSub (restrictChildLeaves 0 S) (child3 u 0), root3 T (child3 u 0)),
         (leafSub (restrictChildLeaves 1 S) (child3 u 1), root3 T (child3 u 1)),
         (leafSub (restrictChildLeaves 2 S) (child3 u 2), root3 T (child3 u 2)))) ω := by
    ext u
    simp only [mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
    simp only [funext_iff]
    constructor
    · rintro ⟨hl, hr⟩
      refine ⟨⟨fun j hj => ?_, hr 0⟩, ⟨fun j hj => ?_, hr 1⟩, ⟨fun j hj =>
        ?_, hr 2⟩⟩
      · simpa [leafAt_node] using hl (0, j) ((mem_restrictChildLeaves 0 S j).mp hj)
      · simpa [leafAt_node] using hl (1, j) ((mem_restrictChildLeaves 1 S j).mp hj)
      · simpa [leafAt_node] using hl (2, j) ((mem_restrictChildLeaves 2 S j).mp hj)
    · rintro ⟨⟨hl0, hr0⟩, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩⟩
      refine ⟨fun x hx => ?_, fun i => by fin_cases i <;> assumption⟩
      rcases x with ⟨i, j⟩
      rw [leafAt_node, leafAt_node]
      fin_cases i
      · exact hl0 j ((mem_restrictChildLeaves 0 S j).mpr hx)
      · exact hl1 j ((mem_restrictChildLeaves 1 S j).mpr hx)
      · exact hl2 j ((mem_restrictChildLeaves 2 S j).mpr hx)
  have hvol_M0 : fibreMass (unif3 α (m + 1)) (fun u => (leafSub S u, inTriple T u)) ω =
      fibreMass (unif3 α m) (fun t => (leafSub (restrictChildLeaves 0 S) t, root3 T t))
        (child3 ω 0) *
      (fibreMass (unif3 α m) (fun t => (leafSub (restrictChildLeaves 1 S) t, root3 T t))
        (child3 ω 1) *
       fibreMass (unif3 α m) (fun t =>
         (leafSub (restrictChildLeaves 2 S) t, root3 T t)) (child3 ω 2)) := by
    let g0 (t : Tree3 α m) := (leafSub (restrictChildLeaves 0 S) t, root3 T t)
    let g1 (t : Tree3 α m) := (leafSub (restrictChildLeaves 1 S) t, root3 T t)
    let g2 (t : Tree3 α m) := (leafSub (restrictChildLeaves 2 S) t, root3 T t)
    have heq : fibreMass (unif3 α (m + 1)) (fun u => (leafSub S u, inTriple T u)) ω =
        fibreMass (unif3 α (m + 1))
          (fun u => (g0 (child3 u 0), g1 (child3 u 1), g2 (child3 u 2))) ω :=
          by
      unfold fibreMass; rw [hM0_box]
    rw [heq]
    exact fibreMass_unif3_children g0 g1 g2 ω
  have hvol_empty (t : Tree3 α m) :
      fibreMass (unif3 α m) (fun u => (leafSub (∅ : Finset (Leaf3 m)) u, root3 T u)) t =
        (Fintype.card α : ℝ)⁻¹ := by
    have hbox : fibreAt (fun u => (leafSub (∅ : Finset (Leaf3 m)) u, root3 T u)) t =
        fibreAt (root3 T) t := by
      ext u; simp [mem_fibreAt, leafSub_eq_iff]
    unfold fibreMass; rw [hbox]; exact fibreMass_unif3_root3 hne T m t
  have hvol_b : fibreMass (unif3 α (m + 1)) (fun u => (leafSub S u, inTriple T u b)) ω =
      fibreMass (unif3 α m) (fun t => (leafSub S_b t, root3 T t)) (child3 ω b) := by
    have hbox : fibreAt (fun u => (leafSub S u, inTriple T u b)) ω =
        fibreAt (fun u => (leafSub S_b (child3 u b), root3 T (child3 u b))) ω := by
      ext u
      simp only [mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
      constructor
      · rintro ⟨hl, hr⟩
        refine ⟨fun j hj => ?_, hr⟩
        simpa [leafAt_node] using hl (b, j) ((mem_embedChildLeaves b S_b (b, j)).mpr ⟨rfl, hj⟩)
      · rintro ⟨hl, hr⟩
        refine ⟨fun x hx => ?_, hr⟩
        rcases x with ⟨i, j⟩
        obtain ⟨rfl, hj⟩ := (mem_embedChildLeaves b S_b (i, j)).mp hx
        simpa [leafAt_node] using hl j hj
    have heq : fibreMass (unif3 α (m + 1)) (fun u => (leafSub S u, inTriple T u b)) ω =
        fibreMass (unif3 α (m + 1))
          (fun u => (leafSub S_b (child3 u b), root3 T (child3 u b))) ω := by
      unfold fibreMass; rw [hbox]
    rw [heq]
    exact fibreMass_unif3_child_proj hne b (fun t => (leafSub S_b t, root3 T t)) ω
  have hpos : (Fintype.card α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne'
  rw [hvol_M0, hvol_b]
  rcases b with ⟨_ | _ | _ | k, hk⟩
  · have hb : (⟨0, hk⟩ : Fin 3) = 0 := rfl
    rw [hS_res 0, hS_res 1, hS_res 2, hb]
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      hvol_empty]
    field_simp
  · have hb : (⟨1, hk⟩ : Fin 3) = 1 := rfl
    rw [hS_res 0, hS_res 1, hS_res 2, hb]
    simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
      hvol_empty]
    field_simp
  · have hb : (⟨2, hk⟩ : Fin 3) = 2 := rfl
    rw [hS_res 0, hS_res 1, hS_res 2, hb]
    simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      hvol_empty]
    field_simp
  · omega

/-- Exact child-projection identity for `fibreMass` of the root and selected leaves. -/
lemma fibreMass_inAt_leafSub_child_eq (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    {m : ℕ} (b : Fin 3) (K : Finset (Leaf3 m)) (ω : Tree3 α (m + 1)) :
    fibreMass (unif3 α (m + 1)) (fun u => (inTriple T u b, leafSub (embedChildLeaves b K) u)) ω =
      fibreMass (unif3 α m) (fun t => (root3 T t, leafSub K t)) (child3 ω b) := by
  classical
  have hbox : fibreAt (fun u => (inTriple T u b, leafSub (embedChildLeaves b K) u)) ω =
      fibreAt (fun u => (root3 T (child3 u b), leafSub K (child3 u b))) ω := by
    ext u
    simp only [mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
    constructor
    · rintro ⟨hr, hl⟩
      refine ⟨hr, fun j hj => ?_⟩
      simpa [leafAt_node] using hl (b, j) ((mem_embedChildLeaves b K (b, j)).mpr ⟨rfl, hj⟩)
    · rintro ⟨hr, hl⟩
      refine ⟨hr, fun x hx => ?_⟩
      rcases x with ⟨i, j⟩
      obtain ⟨rfl, hj⟩ := (mem_embedChildLeaves b K (i, j)).mp hx
      simpa [leafAt_node] using hl j hj
  have heq : fibreMass (unif3 α (m + 1)) (fun u =>
      (inTriple T u b, leafSub (embedChildLeaves b K) u)) ω =
      fibreMass (unif3 α (m + 1))
        (fun u => (root3 T (child3 u b), leafSub K (child3 u b))) ω := by
    unfold fibreMass; rw [hbox]
  rw [heq]
  exact fibreMass_unif3_child_proj hne b (fun t => (root3 T t, leafSub K t)) ω

/-- Approximate maximality of `S` for `u` gives the exact conditional leaf-extension bound
`fibreMass(u, S ∪ J₁) / fibreMass(u, S) ≤ s ^ (lam * |J₁| +
  ε) / |α| ^ |J₁|` for `J₁` disjoint from `S`.
-/
lemma cond_prob_leaf_extend_le (hne : Nonempty α) {l : ℕ} {s lam ε : ℝ} (hs : 1 < s)
    (u : Tree3 α l → α) (S J₁ : Finset (Leaf3 l)) (hdis : Disjoint S J₁) (ω : Tree3 α l)
    (happrox : pMaxAt s lam u ω - ε ≤ scoreAt s lam u S ω) :
    fibreMass (unif3 α l) (fun t => (u t, leafSub (S ∪ J₁) t)) ω /
      fibreMass (unif3 α l) (fun t => (u t, leafSub S t)) ω ≤
      s ^ (lam * (J₁.card : ℝ) + ε) / (Fintype.card α : ℝ) ^ J₁.card := by
  have hlog : 0 < Real.log s := Real.log_pos hs
  have hs0 : 0 < s := by linarith
  have hαpos : (0 : ℝ) < (Fintype.card α : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  have hscoreAt_le : scoreAt s lam u (S ∪ J₁) ω ≤ scoreAt s lam u S ω + ε :=
    (scoreAt_le_pMaxAt s lam u (S ∪ J₁) ω).trans (by linarith)
  have hcard : ((S ∪ J₁).card : ℝ) = (S.card : ℝ) + (J₁.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdis
  have hH_leaf (K : Finset (Leaf3 l)) :
      hN s (unif3 α l) (leafSub K) ω =
        (K.card : ℝ) * (Real.log (Fintype.card α : ℝ) / Real.log s) := by
    unfold hN surprisal; rw [fibreMass_unif3_leafSub hne K ω, Real.log_pow, Real.log_inv]; ring
  unfold scoreAt at hscoreAt_le
  rw [iN_eq_hN, iN_eq_hN, hH_leaf (S ∪ J₁), hH_leaf S, hcard] at hscoreAt_le
  have hlog_le : Real.log (fibreMass (unif3 α l) (fun t => (u t, leafSub (S ∪ J₁) t)) ω /
      fibreMass (unif3 α l) (fun t => (u t, leafSub S t)) ω) ≤
      (lam * (J₁.card : ℝ) + ε) * Real.log s -
        (J₁.card : ℝ) * Real.log (Fintype.card α : ℝ) := by
    have hv1 : 0 < fibreMass (unif3 α l) (fun t => (u t, leafSub (S ∪ J₁) t)) ω :=
      fibreMass_pos (unif3_pos hne l) _ _
    have hv2 : 0 < fibreMass (unif3 α l) (fun t => (u t, leafSub S t)) ω :=
      fibreMass_pos (unif3_pos hne l) _ _
    rw [Real.log_div hv1.ne' hv2.ne']
    have hmul := mul_le_mul_of_nonneg_right hscoreAt_le hlog.le
    unfold hN surprisal at hmul
    have hsimp : ∀ x : ℝ, x / Real.log s * Real.log s = x :=
        fun x => div_mul_cancel₀ x hlog.ne'
    have hright : (J₁.card : ℝ) * Real.log (Fintype.card α : ℝ) -
        (-Real.log (fibreMass (unif3 α l) (fun t => (u t, leafSub (S ∪ J₁) t)) ω)) +
        (-Real.log (fibreMass (unif3 α l) (fun t => (u t, leafSub S t)) ω)) ≤
        (lam * (J₁.card : ℝ) + ε) * Real.log s := by
      have := hmul
      field_simp [hlog.ne'] at this
      linarith
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  have hv1 : 0 < fibreMass (unif3 α l) (fun t => (u t, leafSub (S ∪ J₁) t)) ω :=
    fibreMass_pos (unif3_pos hne l) _ _
  have hv2 : 0 < fibreMass (unif3 α l) (fun t => (u t, leafSub S t)) ω :=
    fibreMass_pos (unif3_pos hne l) _ _
  rw [Real.exp_log (div_pos hv1 hv2), Real.exp_sub,
    mul_comm (lam * (J₁.card : ℝ) + ε) (Real.log s),
    mul_comm (J₁.card : ℝ) (Real.log (Fintype.card α : ℝ)),
    ← Real.rpow_def_of_pos hs0, ← Real.rpow_def_of_pos hαpos, Real.rpow_natCast] at hexp
  exact hexp

/-- Exact uniform marginal of `(root3 T, neg3 T|_J₂)` on `Tree3 α l`: `|α| ^ (-(|J₂| +
  1))`. -/
lemma fibreMass_root_neg_sub (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    {l : ℕ} (J₂ : Finset (Neg3 l)) (ω : Tree3 α l) :
    fibreMass (unif3 α l) (fun t => (root3 T t, fun j : ↥J₂ => neg3 T t j.val)) ω =
      ((Fintype.card α : ℝ)⁻¹) ^ (J₂.card + 1) := by
  let e := (rootNegEquiv T l).symm
  have hν : ∀ p : α × (Neg3 l → α),
      unif3 α l (e p) = unifOn α p.1 * unifOn (Neg3 l → α) p.2 := by
    intro p; unfold unif3 unifOn
    rw [card_tree3, Fintype.card_fun, card_neg3, ← mul_inv, ← Nat.cast_mul, ← pow_succ']
    have hl_one : 1 ≤ 3 ^ l := Nat.one_le_pow l 3 (by decide)
    rw [show 3 ^ l - 1 + 1 = 3 ^ l by omega]
  have hl_one := fibreMass_equiv e (fun p => unifOn α p.1 * unifOn (Neg3 l → α) p.2)
    (unif3 α l) hν (fun t => (root3 T t, fun j : ↥J₂ => neg3 T t j.val)) (rootNegEquiv T l ω)
  have heω : e (rootNegEquiv T l ω) = ω := (rootNegEquiv T l).symm_apply_apply ω
  have hcomp : (fun t => (root3 T t, fun j : ↥J₂ => neg3 T t j.val)) ∘ e =
      fun p : α × (Neg3 l → α) => (id p.1, fun j : ↥J₂ => p.2 j.val) := by
    funext p
    have hp := (rootNegEquiv T l).apply_symm_apply p
    have hroot3_eq : root3 T (e p) = p.1 := congrArg Prod.fst hp
    have hneg3_eq : neg3 T (e p) = p.2 := congrArg Prod.snd hp
    exact Prod.ext hroot3_eq (funext fun j => congrFun hneg3_eq j.val)
  rw [heω, hcomp] at hl_one
  rw [hl_one]
  change fibreMass (fun p : α × (Neg3 l → α) => unifOn α p.1 * unifOn (Neg3 l → α) p.2)
    (fun p => (id p.1, fun j : ↥J₂ => p.2 j.val))
    ((rootNegEquiv T l ω).1, (rootNegEquiv T l ω).2) = _
  rw [fibreMass_prod (unifOn α) (unifOn (Neg3 l → α)) id (fun f : Neg3 l → α =>
    fun j : ↥J₂ =>
    f j.val),
    fibreMass_unifOn_id]
  -- Count `{f : Neg3 l → α | ∀ j ∈ J₂, f j = g j}` = `|α| ^ (|Neg3 l| - |J₂|)`.
  let g := (rootNegEquiv T l ω).2
  unfold fibreMass fibreAt unifOn
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun]
  have hcard : (Finset.univ.filter fun f : Neg3 l → α =>
      (fun j : ↥J₂ => f j.val) = (fun j : ↥J₂ => g j.val)).card =
      (Fintype.card α) ^ (Fintype.card (Neg3 l) - J₂.card) := by
    let F := Finset.univ.filter fun f : Neg3 l → α =>
      (fun j : ↥J₂ => f j.val) = (fun j : ↥J₂ => g j.val)
    let ec : ↥F ≃ ({j : Neg3 l // j ∉ J₂} → α) :=
      { toFun := fun f j => f.val j.val
        invFun := fun h =>
          ⟨fun j => if hj : j ∈ J₂ then g j else h ⟨j, hj⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j => by simp [j.prop]⟩⟩
        left_inv := fun f => by
          apply Subtype.ext; funext j
          by_cases hj : j ∈ J₂
          · simp only [hj, ↓reduceDIte]
            exact (congrFun (Finset.mem_filter.mp f.prop).2 ⟨j, hj⟩).symm
          · simp [hj]
        right_inv := fun h => by funext ⟨j, hj⟩; simp [hj] }
    rw [← Fintype.card_coe, Fintype.card_congr ec, Fintype.card_fun,
      Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hcard, Nat.cast_pow, Nat.cast_pow]
  have hα0 : (Fintype.card α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne'
  have hJle : J₂.card ≤ Fintype.card (Neg3 l) := by
    calc J₂.card ≤ (Finset.univ : Finset (Neg3 l)).card := Finset.card_le_univ _
      _ = Fintype.card (Neg3 l) := Finset.card_univ
  have hpow : (Fintype.card α : ℝ) ^ (Fintype.card (Neg3 l) - J₂.card) *
      ((Fintype.card α : ℝ) ^ Fintype.card (Neg3 l))⁻¹ =
      ((Fintype.card α : ℝ)⁻¹) ^ J₂.card := by
    rw [inv_pow]
    field_simp [hα0]
    rw [← pow_add, Nat.sub_add_cancel hJle]
  rw [hpow, pow_succ']

/-- Exact uniform marginal of `(inTriple T · b, neg3 T (child3 · b)|_{J₂})` on `Tree3 α (m +
1)`. -/
lemma fibreMass_child_root_neg_sub (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    {m : ℕ} (b : Fin 3) (J₂ : Finset (Neg3 m)) (ω : Tree3 α (m + 1)) :
    fibreMass (unif3 α (m + 1)) (fun t =>
      (inTriple T t b, fun j : ↥J₂ => neg3 T (child3 t b) j.val)) ω =
      ((Fintype.card α : ℝ)⁻¹) ^ (J₂.card + 1) := by
  classical
  change fibreMass (unif3 α (m + 1))
      (fun t => (root3 T (child3 t b), fun j : ↥J₂ => neg3 T (child3 t b) j.val)) ω = _
  rw [fibreMass_unif3_child_proj hne b (fun u => (root3 T u, fun j : ↥J₂ => neg3 T u j.val)) ω]
  exact fibreMass_root_neg_sub hne T J₂ (child3 ω b)

/-- On `goodEvent3Sym` with `loss3 < 1 / 10` and `clippedMax a = S = embedChildLeaves b S_b`
where `S_b = chosenMax b`, the two conditional ratios `Pr(Q | u, v) / Pr(Q | v)` and `Pr(Q | u,
v) / Pr(Q | u)` are bounded by `s ^ δ` and `s ^ (1/10 + 3 * 4^(m+1) * δ + 3 * δ)`. -/
lemma cancel_cond_ratios (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → α)) {m : ℕ} {s lam δ : ℝ}
    (hs : 1 <
      s) (hlam9 : 9 / 10 < lam) (hδ : 0 ≤ δ) (hδ_small : 15 * (4 : ℝ) ^ m * δ < 1 / 10)
    (hcard : (Fintype.card α : ℝ) ≤ s ^ 2)
    (a b : Fin 3) (S_b : Finset (Leaf3 m)) (ω : Tree3 α (m + 1))
    (hgood : ω ∈ goodEvent3Sym T E_3 m s δ) (hloss : loss3 T s lam ω < 1 / 10)
    (hclip : clippedMax T E_3 s lam δ m a ω = embedChildLeaves b S_b)
    (hch : chosenMax T E_3 s lam δ m (child3 ω b) = S_b) :
    let ν := unif3 α (m + 1)
    let Q := leafSub (embedChildLeaves b S_b)
    let u (t : Tree3 α (m + 1)) := outTriple T t a
    let v (t : Tree3 α (m + 1)) := inTriple T t b
    fibreMass ν (fun t => (Q t, u t, v t)) ω / fibreMass ν (fun t => (u t, v t)) ω ≤
      s ^ δ * (fibreMass ν (fun t => (Q t, v t)) ω / fibreMass ν v ω) ∧
    fibreMass ν (fun t => (Q t, u t, v t)) ω / fibreMass ν (fun t => (u t, v t)) ω ≤
      s ^ (1 / 10 + 3 * (4 : ℝ) ^ (m + 1) * δ + 3 * δ) *
        (fibreMass ν (fun t => (Q t, u t)) ω / fibreMass ν u ω) := by
  classical
  intro ν Q u v
  have hlog : 0 < Real.log s := Real.log_pos hs
  have hs0 : 0 < s := by linarith
  have hlam3 : 2 < 3 * lam := by linarith
  have hgood0 := goodEvent3Sym_subset T E_3 m s δ hgood
  have hS_card : (embedChildLeaves b S_b).card ≤ 2 := by
    rw [← hclip]
    exact (clippedMax_spec hne T hTeq E_3 hs hlam3 hδ hcard m a ω).1
  -- Bound `hN(Q | v) - hN(Q | u, v) ≤ δ` from `B₅` in `goodEvent3`.
  have hB5 := (Finset.mem_filter.mp hgood0).2.2.2.2.2.2.1 a b (embedChildLeaves b S_b)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card⟩)
  have hH_QM0 : hN s ν (fun t => (Q t, inTriple T t)) ω - hN s ν (inTriple T) ω =
      hN s ν (fun t => (Q t, v t)) ω - hN s ν v ω := by
    have hrat : fibreMass ν (fun t => (Q t, inTriple T t)) ω / fibreMass ν (inTriple T) ω =
        fibreMass ν (fun t => (Q t, v t)) ω / fibreMass ν v ω := by
      have hM0_vol : fibreMass ν (inTriple T) ω = ((Fintype.card α : ℝ)⁻¹) ^ 3 := by
        have hbox : fibreAt (inTriple T) ω = fibreAt (outTriple T) ω := by
          ext t; simp [fibreAt, outTriple]
        unfold fibreMass; rw [hbox]; exact fibreMass_unif3_outTriple hne T ω
      have hv_vol : fibreMass ν v ω = (Fintype.card α : ℝ)⁻¹ := by
        have hneSpec := fibreMass_inAt_leafSub_child_eq hne T b ∅ ω
        have hemp_emb : embedChildLeaves b (∅ : Finset (Leaf3 m)) = ∅ := by
          ext x; simp [mem_embedChildLeaves]
        have hbox1 : fibreAt (fun t => (inTriple T t b, leafSub (embedChildLeaves b ∅) t)) ω =
            fibreAt v ω := by
          ext t; rw [hemp_emb]; simp [mem_fibreAt, leafSub_eq_iff, v]
        have hbox2 : fibreAt (fun t => (root3 T t, leafSub (∅ : Finset (Leaf3 m)) t))
            (child3 ω b) =
            fibreAt (root3 T) (child3 ω b) := by ext t; simp [mem_fibreAt, leafSub_eq_iff]
        unfold fibreMass at hneSpec; rw [hbox1, hbox2] at hneSpec
        change fibreMass ν v ω = fibreMass (unif3 α m) (root3 T) (child3 ω b) at hneSpec
        rw [hneSpec, fibreMass_unif3_root3 hne T m]
      have hQM := fibreMass_leafSub_M0_eq hne T b S_b ω
      have hα0 : (Fintype.card α : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne'
      rw [hM0_vol, hv_vol]
      dsimp only [ν, Q, v]
      dsimp only at hQM
      rw [← hQM]
      field_simp
    have hwVol_pos' : 0 < fibreMass ν (fun t => (Q t, inTriple T t)) ω :=
      fibreMass_pos (unif3_pos hne _) _ _
    have hwVol_posBound : 0 < fibreMass ν (inTriple T) ω := fibreMass_pos (unif3_pos hne _) _ _
    have hwVol_pos'' : 0 < fibreMass ν (fun t => (Q t, v t)) ω :=
        fibreMass_pos (unif3_pos hne _) _ _
    have hwVol_pos : 0 < fibreMass ν v ω := fibreMass_pos (unif3_pos hne _) _ _
    unfold hN surprisal
    rw [← sub_div, ← sub_div]
    congr 1
    have := congrArg Real.log hrat
    rw [Real.log_div hwVol_pos'.ne' hwVol_posBound.ne', Real.log_div hwVol_pos''.ne'
      hwVol_pos.ne'] at this
    linarith
  have hcond_v : hN s ν (fun t => (Q t, v t)) ω - hN s ν v ω ≤
      hN s ν (fun t => (Q t, u t, v t)) ω - hN s ν (fun t => (u t, v t)) ω + δ := by
    linarith [hB5, hH_QM0]
  -- Convert `hcond_v` to ratio inequality.
  have hratio_v : fibreMass ν (fun t => (Q t, u t, v t)) ω /
      fibreMass ν (fun t => (u t, v t)) ω ≤
      s ^ δ * (fibreMass ν (fun t => (Q t, v t)) ω / fibreMass ν v ω) := by
    have hp1 : 0 < fibreMass ν (fun t => (Q t, u t, v t)) ω := fibreMass_pos (unif3_pos hne _) _ _
    have hp2 : 0 < fibreMass ν (fun t => (u t, v t)) ω := fibreMass_pos (unif3_pos hne _) _ _
    have hp3 : 0 < fibreMass ν (fun t => (Q t, v t)) ω := fibreMass_pos (unif3_pos hne _) _ _
    have hp4 : 0 < fibreMass ν v ω := fibreMass_pos (unif3_pos hne _) _ _
    have hlog_ineq : Real.log (fibreMass ν (fun t => (Q t, u t, v t)) ω /
        fibreMass ν (fun t => (u t, v t)) ω) ≤
        δ * Real.log s + Real.log (fibreMass ν (fun t => (Q t, v t)) ω / fibreMass ν v ω) := by
      rw [Real.log_div hp1.ne' hp2.ne', Real.log_div hp3.ne' hp4.ne']
      have hmul := mul_le_mul_of_nonneg_right hcond_v hlog.le
      unfold hN surprisal at hmul
      field_simp [hlog.ne'] at hmul
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    rw [Real.exp_log (div_pos hp1 hp2), Real.exp_add, mul_comm δ (Real.log s),
      ← Real.rpow_def_of_pos hs0, Real.exp_log (div_pos hp3 hp4)] at hexp
    exact hexp
  -- Bound `hN(Q | u) - hN(Q | v) = iN(v; Q) - iN(u; Q)`.
  -- Pick the other two output indices `a₁ ≠ a₂` (both `≠ a`) and other two input indices
  -- `b₁ ≠ b₂`.
  have hother (c : Fin 3) : ∃ c₁ c₂ : Fin 3, c₁ ≠ c ∧ c₂ ≠ c ∧ c₁ ≠ c₂ ∧
      ∀ f : Fin 3 → ℝ, ∑ i : Fin 3, f i = f c + f c₁ + f c₂ := by
    rcases c with ⟨_ | _ | _ | k, hk⟩
    · exact ⟨1, 2, (fun h => by cases h), (fun h => by cases h), by decide,
        fun f => by rw [Fin.sum_univ_three]; rfl⟩
    · exact ⟨0, 2, (fun h => by cases h), (fun h => by cases h), by decide,
        fun f => by rw [Fin.sum_univ_three]; change f 0 + f 1 + f 2 = f 1 + f 0 + f 2; ring⟩
    · exact ⟨0, 1, (fun h => by cases h), (fun h => by cases h), by decide,
        fun f => by rw [Fin.sum_univ_three]; change f 0 + f 1 + f 2 = f 2 + f 0 + f 1; ring⟩
    · omega
  obtain ⟨a₁, a₂, ha1, ha2, ha12, hsum_a⟩ := hother a
  obtain ⟨b₁, b₂, hb1, hb2, hb12, hsum_b⟩ := hother b
  have hdisj := (loss3_and_disjoint_on_good hne T hTeq E_3 hs hlam9 hδ hδ_small hcard ω
    hgood).2 hloss
  have hsp (c : Fin 3) := clippedMax_spec hne T hTeq E_3 hs hlam3 hδ hcard m c ω
  let A' (c : Fin 3) := clippedMax T E_3 s lam δ m c ω
  have hdis_pair : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → Disjoint (A' c₁) (A' c₂) := by
    intro c₁ c₂ hne'
    rcases c₁ with ⟨_ | _ | _ | k₁, hk₁⟩ <;> rcases c₂ with ⟨_ | _ | _ | k₂,
      hk₂⟩
    · exact absurd rfl hne'
    · exact hdisj.2.2.1
    · exact hdisj.2.2.2.1
    · omega
    · exact hdisj.2.2.1.symm
    · exact absurd rfl hne'
    · exact hdisj.2.2.2.2
    · omega
    · exact hdisj.2.2.2.1.symm
    · exact hdisj.2.2.2.2.symm
    · exact absurd rfl hne'
    · omega
    · omega
    · omega
    · omega
    · omega
  -- `A' a₁ ∪ A' a₂` is disjoint from `embedChildLeaves b S_b` and inside `childrenUnion`,
  -- hence has empty restriction to child `b`.
  have hres_b_empty : restrictChildLeaves b (A' a₁ ∪ A' a₂) = ∅ := by
    ext j
    rw [mem_restrictChildLeaves]
    let x : Leaf3 (m + 1) := (b, j)
    change x ∈ A' a₁ ∪ A' a₂ ↔ j ∈ (∅ : Finset (Leaf3 m))
    rw [Finset.mem_union]
    simp only [Finset.notMem_empty, iff_false, not_or]
    have hmem_not (c : Fin 3) (hc : c ≠ a) : x ∉ A' c := by
      intro hmem
      have hsub := (hsp c).2.2 ⟨hgood, hloss⟩ hmem
      have hjS : j ∈ S_b := by
        rw [← hch]
        unfold childrenUnion at hsub
        have hunion := (Finset.mem_union.trans (or_congr Finset.mem_union Iff.rfl)).mp hsub
        rw [mem_embedChildLeaves, mem_embedChildLeaves, mem_embedChildLeaves] at hunion
        rcases hunion with (⟨hb, hj⟩ | ⟨hb, hj⟩) | ⟨hb, hj⟩
        · dsimp only [x] at hb; exact hb ▸ hj
        · dsimp only [x] at hb; exact hb ▸ hj
        · dsimp only [x] at hb; exact hb ▸ hj
      have hmem_a : x ∈ A' a := by
        dsimp only [A']; rw [hclip]
        exact (mem_embedChildLeaves b S_b x).mpr ⟨rfl, hjS⟩
      exact disjoint_left.mp (hdis_pair c a hc) hmem hmem_a
    exact ⟨hmem_not a₁ ha1, hmem_not a₂ ha2⟩
  -- Apply `pair_subadd_on_good` to `(a₁, a₂)`.
  have hpair := pair_subadd_on_good hne T hTeq E_3 ω hgood0 ha12 (A' a₁) (A' a₂)
    (hsp a₁).1 (hsp a₂).1
  have hdis12 : Disjoint (A' a₁) (A' a₂) := hdis_pair a₁ a₂ ha12
  have hcard12 : ((A' a₁ ∪ A' a₂).card : ℝ) =
      ((A' a₁).card : ℝ) + ((A' a₂).card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdis12
  have hM0_pair : iN s ν (inTriple T) (leafSub (A' a₁ ∪ A' a₂)) ω -
      lam * ((A' a₁ ∪ A' a₂).card : ℝ) ≤
      pMaxAt s lam (root3 T) (child3 ω b₁) + pMaxAt s lam (root3 T) (child3 ω b₂) := by
    rw [iN_inTriple_leafSub hne T s (A' a₁ ∪ A' a₂) ω,
      hsum_b (fun c => iN s (unif3 α m) (root3 T)
        (leafSub (restrictChildLeaves c (A' a₁ ∪ A' a₂))) (child3 ω c))]
    have hzero : iN s (unif3 α m) (root3 T)
        (leafSub (restrictChildLeaves b (A' a₁ ∪ A' a₂))) (child3 ω b) = 0 := by
      rw [hres_b_empty]
      have hsc := scoreAt_empty hne s lam (root3 T) (child3 ω b)
      unfold scoreAt at hsc; simpa using hsc
    have hcsum : ((restrictChildLeaves b₁ (A' a₁ ∪ A' a₂)).card : ℝ) +
        ((restrictChildLeaves b₂ (A' a₁ ∪ A' a₂)).card : ℝ) =
        ((A' a₁ ∪ A' a₂).card : ℝ) := by
      have hcard' := card_restrictChildLeaves_sum (A' a₁ ∪ A' a₂)
      have h3R : ∑ c : Fin 3, ((restrictChildLeaves c (A' a₁ ∪ A' a₂)).card : ℝ) =
          ((A' a₁ ∪ A' a₂).card : ℝ) := by rw [Fin.sum_univ_three]; exact_mod_cast hcard'
      rw [hsum_b] at h3R
      simp only [hres_b_empty, Finset.card_empty, Nat.cast_zero, zero_add] at h3R
      exact h3R
    have hb1_le :=
        scoreAt_le_pMaxAt s lam (root3 T) (restrictChildLeaves b₁ (A' a₁ ∪ A' a₂))
      (child3 ω b₁)
    have hb2_le :=
        scoreAt_le_pMaxAt s lam (root3 T) (restrictChildLeaves b₂ (A' a₁ ∪ A' a₂))
      (child3 ω b₂)
    unfold scoreAt at hb1_le hb2_le
    have hlam_sum : lam * ((A' a₁ ∪ A' a₂).card : ℝ) =
        lam * ((restrictChildLeaves b₁ (A' a₁ ∪ A' a₂)).card : ℝ) +
        lam * ((restrictChildLeaves b₂ (A' a₁ ∪ A' a₂)).card : ℝ) := by
          rw [← hcsum]; ring
    linarith [hzero, hlam_sum, hb1_le, hb2_le]
  have hp_other : pMaxAt s lam (fun t => outTriple T t a₁) ω +
      pMaxAt s lam (fun t => outTriple T t a₂) ω ≤
      pMaxAt s lam (root3 T) (child3 ω b₁) + pMaxAt s lam (root3 T) (child3 ω b₂) +
        2 * (4 : ℝ) ^ (m + 1) * δ + 2 * δ := by
    have hwVol_pos' := (hsp a₁).2.1
    have hneSpec := (hsp a₂).2.1
    unfold scoreAt at hwVol_pos' hneSpec
    have hlam12 : lam * ((A' a₁ ∪ A' a₂).card : ℝ) =
        lam * ((A' a₁).card : ℝ) + lam * ((A' a₂).card : ℝ) := by rw [hcard12]; ring
    dsimp only [A', ν] at hpair hlam12 hM0_pair
    linarith [hwVol_pos', hneSpec, hpair, hlam12, hM0_pair]
  -- Combine with `loss3 < 1 / 10`.
  have hp_diff : pMaxAt s lam (root3 T) (child3 ω b) - pMaxAt s lam u ω ≤
      1 / 10 + 2 * (4 : ℝ) ^ (m + 1) * δ + 2 * δ := by
    have hloss_eq : loss3 T s lam ω =
        (pMaxAt s lam (root3 T) (child3 ω b) + pMaxAt s lam (root3 T) (child3 ω b₁) +
          pMaxAt s lam (root3 T) (child3 ω b₂)) -
        (pMaxAt s lam u ω + pMaxAt s lam (fun t => outTriple T t a₁) ω +
          pMaxAt s lam (fun t => outTriple T t a₂) ω) := by
      unfold loss3
      rw [hsum_b (fun c => pMaxAt s lam (root3 T) (child3 ω c)),
        hsum_a (fun c => pMaxAt s lam (fun t => outTriple T t c) ω)]
    linarith [hloss_eq, hloss, hp_other]
  -- Relate `hN(Q | u) - hN(Q | v)` to `iN(v; Q) - iN(u; Q)`.
  have hi_v_eq : iN s ν v Q ω = iN s (unif3 α m) (root3 T) (leafSub S_b) (child3 ω b) := by
    have hv_vol : fibreMass ν v ω = (Fintype.card α : ℝ)⁻¹ := by
      have hneSpec := fibreMass_inAt_leafSub_child_eq hne T b ∅ ω
      have hemp_emb : embedChildLeaves b (∅ : Finset (Leaf3 m)) = ∅ := by
        ext x; simp [mem_embedChildLeaves]
      have hbox1 : fibreAt (fun t => (inTriple T t b, leafSub (embedChildLeaves b ∅) t)) ω =
          fibreAt v ω := by ext t; rw [hemp_emb]; simp [mem_fibreAt, leafSub_eq_iff, v]
      have hbox2 : fibreAt (fun t => (root3 T t, leafSub (∅ : Finset (Leaf3 m)) t))
          (child3 ω b) =
          fibreAt (root3 T) (child3 ω b) := by ext t; simp [mem_fibreAt, leafSub_eq_iff]
      unfold fibreMass at hneSpec; rw [hbox1, hbox2] at hneSpec
      change fibreMass ν v ω = fibreMass (unif3 α m) (root3 T) (child3 ω b) at hneSpec
      rw [hneSpec, fibreMass_unif3_root3 hne T m]
    have hcard_eq : (embedChildLeaves b S_b).card = S_b.card :=
      Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    unfold iN pointwiseInfo surprisal
    rw [hv_vol, fibreMass_unif3_root3 hne T m]
    dsimp only [ν, v, Q]
    rw [fibreMass_unif3_leafSub hne, fibreMass_unif3_leafSub hne,
      hcard_eq, fibreMass_inAt_leafSub_child_eq hne T b S_b ω]
  have hQ_u_sym : fibreMass ν (fun t => (Q t, u t)) ω =
      fibreMass ν (fun t => (u t, Q t)) ω := by
    unfold fibreMass; congr 1; ext t; simp [mem_fibreAt, and_comm]
  have hQ_v_sym : fibreMass ν (fun t => (Q t, v t)) ω =
      fibreMass ν (fun t => (v t, Q t)) ω := by
    unfold fibreMass; congr 1; ext t; simp [mem_fibreAt, and_comm]
  have hcond_u_v : (hN s ν (fun t => (Q t, u t)) ω - hN s ν u ω) -
      (hN s ν (fun t => (Q t, v t)) ω - hN s ν v ω) =
      iN s ν v Q ω - iN s ν u Q ω := by
    rw [iN_eq_hN, iN_eq_hN]
    have hhN_eq : hN s ν (fun t => (Q t, u t)) ω = hN s ν (fun t => (u t, Q t)) ω := by
      unfold hN surprisal; rw [hQ_u_sym]
    have hhN_eq' : hN s ν (fun t => (Q t, v t)) ω = hN s ν (fun t => (v t, Q t)) ω := by
      unfold hN surprisal; rw [hQ_v_sym]
    rw [hhN_eq, hhN_eq']; ring
  have hi_diff : iN s ν v Q ω - iN s ν u Q ω ≤
      pMaxAt s lam (root3 T) (child3 ω b) - pMaxAt s lam u ω + (4 : ℝ) ^ (m + 1) * δ := by
    have hcard_eq : (embedChildLeaves b S_b).card = S_b.card :=
      Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    have hwVol_pos' := scoreAt_le_pMaxAt s lam (root3 T) S_b (child3 ω b)
    have hneSpec := (hsp a).2.1
    rw [hclip] at hneSpec
    unfold scoreAt at hwVol_pos' hneSpec
    rw [hi_v_eq, hcard_eq] at *
    linarith
  have hcond_u : hN s ν (fun t => (Q t, u t)) ω - hN s ν u ω ≤
      hN s ν (fun t => (Q t, u t, v t)) ω - hN s ν (fun t => (u t, v t)) ω +
        (1 / 10 + 3 * (4 : ℝ) ^ (m + 1) * δ + 3 * δ) := by
    linarith [hcond_v, hcond_u_v, hi_diff, hp_diff]
  refine ⟨hratio_v, ?_⟩
  have hp1 : 0 < fibreMass ν (fun t => (Q t, u t, v t)) ω := fibreMass_pos (unif3_pos hne _) _ _
  have hp2 : 0 < fibreMass ν (fun t => (u t, v t)) ω := fibreMass_pos (unif3_pos hne _) _ _
  have hp3 : 0 < fibreMass ν (fun t => (Q t, u t)) ω := fibreMass_pos (unif3_pos hne _) _ _
  have hp4 : 0 < fibreMass ν u ω := fibreMass_pos (unif3_pos hne _) _ _
  have hlog_ineq : Real.log (fibreMass ν (fun t => (Q t, u t, v t)) ω /
      fibreMass ν (fun t => (u t, v t)) ω) ≤
      (1 / 10 + 3 * (4 : ℝ) ^ (m + 1) * δ + 3 * δ) * Real.log s +
        Real.log (fibreMass ν (fun t => (Q t, u t)) ω / fibreMass ν u ω) := by
    rw [Real.log_div hp1.ne' hp2.ne', Real.log_div hp3.ne' hp4.ne']
    have hmul := mul_le_mul_of_nonneg_right hcond_u hlog.le
    unfold hN surprisal at hmul
    field_simp [hlog.ne'] at hmul
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_log (div_pos hp1 hp2), Real.exp_add, mul_comm _ (Real.log s),
    ← Real.rpow_def_of_pos hs0, Real.exp_log (div_pos hp3 hp4)] at hexp
  exact hexp

end

section CancellationTheorem

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Event where output `a` and input `b` share the exact clipped maximizer `embedChildLeaves b
S_b` on `goodEvent3Sym` with `loss3 < 1 / 10` and `outTriple · a ≠ inTriple · b`. -/
noncomputable def cancelEvent {α : Type*} [Fintype α] [DecidableEq α]
    (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (m : ℕ) (a b : Fin 3) (S_b : Finset (Leaf3 m)) :
    Finset (Tree3 α (m + 1)) :=
  open scoped Classical in
  Finset.univ.filter fun ω =>
    ω ∈ goodEvent3Sym T E_3 m s δ ∧
    loss3 T s lam ω < 1 / 10 ∧
    clippedMax T E_3 s lam δ m a ω = embedChildLeaves b S_b ∧
    chosenMax T E_3 s lam δ m (child3 ω b) = S_b ∧
    outTriple T ω a ≠ inTriple T ω b

lemma sum_prod_resamp_filter {Ω₁ Ω₂ β : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq Ω₁] [DecidableEq Ω₂] [DecidableEq β]
    (Q_supp : Finset β) (Q : Ω₁ → β) (F_uq : β → Finset Ω₁) (F_vq : β →
      Finset Ω₂)
    (hQ_mem : ∀ q ω₁, ω₁ ∈ F_uq q → Q ω₁ = q)
    (P₁ : Ω₁ → Prop) (P₂ : Ω₂ → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (p_q : β → ℝ) (f₁ : β → Ω₁ → ℝ) (f₂ : β → Ω₂ → ℝ) :
    (∑ ω₁ : Ω₁, ∑ ω₂ : Ω₂,
      if (P₁ ω₁ ∧ P₂ ω₂) ∧ Q ω₁ ∈ Q_supp ∧ ω₁ ∈ F_uq (Q ω₁) ∧
        ω₂ ∈ F_vq (Q ω₁)
      then p_q (Q ω₁) * f₁ (Q ω₁) ω₁ * f₂ (Q ω₁) ω₂ else 0) =
    ∑ q ∈ Q_supp, p_q q *
      ((∑ ω₁ ∈
        (F_uq q).filter P₁, f₁ q ω₁) * (∑ ω₂ ∈ (F_vq q).filter P₂, f₂ q ω₂)) :=
        by
  have hbi : (Finset.univ.filter fun ω₁ =>
      P₁ ω₁ ∧ Q ω₁ ∈ Q_supp ∧ ω₁ ∈ F_uq (Q ω₁)) =
      Q_supp.biUnion fun q => (F_uq q).filter P₁ := by
    ext ω₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hp1, hq, hfu⟩; exact ⟨Q ω₁, hq, hfu, hp1⟩
    · rintro ⟨q, hq, hfu, hp1⟩
      have hQq : Q ω₁ = q := hQ_mem q ω₁ hfu
      rw [hQq]; exact ⟨hp1, hq, hQq ▸ hfu⟩
  have hinner (ω₁ : Ω₁) :
      (∑ ω₂ : Ω₂,
        if (P₁ ω₁ ∧ P₂ ω₂) ∧ Q ω₁ ∈ Q_supp ∧ ω₁ ∈ F_uq (Q ω₁) ∧
          ω₂ ∈ F_vq (Q ω₁)
        then p_q (Q ω₁) * f₁ (Q ω₁) ω₁ * f₂ (Q ω₁) ω₂ else 0) =
      if P₁ ω₁ ∧ Q ω₁ ∈ Q_supp ∧ ω₁ ∈ F_uq (Q ω₁)
      then ∑ ω₂ ∈ (F_vq (Q ω₁)).filter P₂,
        p_q (Q ω₁) * f₁ (Q ω₁) ω₁ * f₂ (Q ω₁) ω₂
      else 0 := by
    by_cases hleft : P₁ ω₁ ∧ Q ω₁ ∈ Q_supp ∧ ω₁ ∈ F_uq (Q ω₁)
    · rw [ite_eq_left hleft, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [ite_eq_right hleft]
      exact Finset.sum_eq_zero fun ω₂ _ => ite_eq_right fun h => hleft ⟨h.1.1,
        h.2.1, h.2.2.1⟩
  simp_rw [hinner]
  rw [← Finset.sum_filter, hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hqeq : ∑ ω₁ ∈ (F_uq q).filter P₁, ∑ ω₂ ∈ (F_vq (Q ω₁)).filter P₂,
        p_q (Q ω₁) * f₁ (Q ω₁) ω₁ * f₂ (Q ω₁) ω₂ =
        ∑ ω₁ ∈ (F_uq q).filter P₁, ∑ ω₂ ∈ (F_vq q).filter P₂,
          p_q q * f₁ q ω₁ * f₂ q ω₂ :=
      Finset.sum_congr rfl fun ω₁ hω₁ => by
        rw [hQ_mem q ω₁ (Finset.mem_filter.mp hω₁).1]
    rw [hqeq]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  · intro q₁ _ q₂ _ hne'
    exact disjoint_left.mpr fun ω₁ hleft hright =>
      hne' ((hQ_mem q₁ ω₁ (Finset.mem_filter.mp hleft).1).symm.trans
        (hQ_mem q₂ ω₁ (Finset.mem_filter.mp hright).1))

lemma cancel_div_inv_le {a b c₁ v w : ℝ}
    (hc1 : 0 < c₁) (hv : 0 < v) (hw : 0 ≤ w) (ha : a ≤ w) (hb : c₁ * v ≤ b) :
    a / b ≤ c₁⁻¹ * (w / v) := by
  calc a / b ≤ w / (c₁ * v) := div_le_div₀ hw ha (mul_pos hc1 hv) hb
    _ = c₁⁻¹ * (w / v) := by field_simp

lemma cancel_fac_pq_le {p z c₁ C_rat v r : ℝ}
    (hc1 : 0 < c₁) (hv : 0 < v) (hC : 0 ≤ C_rat) (hr : 0 ≤ r)
    (hp : p ≤ c₁⁻¹ * (C_rat * (v * r))) (hz : c₁ * v ≤ z) :
    p / z ≤ c₁⁻¹ * c₁⁻¹ * C_rat * r := by
  calc p / z ≤ (c₁⁻¹ * (C_rat * (v * r))) / (c₁ * v) :=
        div_le_div₀ (by positivity) hp (mul_pos hc1 hv) hz
    _ = c₁⁻¹ * c₁⁻¹ * C_rat * r := by field_simp

omit [AddCommGroup G] in
/-- Bound the mass of prescribed slots after cancellation when the side flag is false. -/
lemma cancel_prescribed_false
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
    (hSv_spec : ∀ x ∈ S_v, x ∈ embedChildLeaves b Finset.univ ∧
      x ∉ embedChildLeaves b S_b)
    (eSlot : Fin r ≃ (↥S_u ⊕ Neg3 m) ⊕ (↥S_v ⊕ Neg3 (m + 1)))
    (J : Finset (Fin r)) (hJne : J.Nonempty)
    (hJside : ∀ j ∈ J, (match eSlot j with | .inl _ => true | .inr _ => false) = false)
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
  let S_b_all := embedChildLeaves b (Finset.univ : Finset (Leaf3 m))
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
  let J₁_slot := J.filter fun j => match eSlot j with | .inr (.inl _) => true | _ => false
  let J₂_slot := J.filter fun j => match eSlot j with | .inr (.inr _) => true | _ => false
  have hJ_split : J₁_slot.card + J₂_slot.card = J.card := by
    have hdis : Disjoint J₁_slot J₂_slot := disjoint_left.mpr fun j hleft hright => by
      have hleft' := (Finset.mem_filter.mp hleft).2
      have hright' := (Finset.mem_filter.mp hright).2
      cases h : eSlot j with
      | inl _ => rw [h] at hleft'; cases hleft'
      | inr s => cases s with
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
      | inl _ => rw [h] at hsd; cases hsd
      | inr s => cases s <;> simp [hj]
  let J₁ : Finset (Leaf3 (m + 1)) := J₁_slot.biUnion fun j =>
    match eSlot j with | .inr (.inl x) => {x.val} | _ => ∅
  let J₂ : Finset (Neg3 (m + 1)) := J₂_slot.biUnion fun j =>
    match eSlot j with | .inr (.inr n) => {n} | _ => ∅
  have hJ1_card : J₁.card = J₁_slot.card := by
    have hdis : (J₁_slot : Set (Fin r)).PairwiseDisjoint (fun j =>
        match eSlot j with | .inr (.inl x) => ({x.val} : Finset (Leaf3 (m + 1))) | _ => ∅) := by
      intro j₁ hj₁ j₂ hj₂ hne'
      have hleft := (Finset.mem_filter.mp hj₁).2
      have hright := (Finset.mem_filter.mp hj₂).2
      cases hs1 : eSlot j₁ with
      | inl _ => rw [hs1] at hleft; cases hleft
      | inr s1 => cases s1 with
        | inr _ => rw [hs1] at hleft; cases hleft
        | inl x1 => cases hs2 : eSlot j₂ with
          | inl _ => rw [hs2] at hright; cases hright
          | inr s2 => cases s2 with
            | inr _ => rw [hs2] at hright; cases hright
            | inl x2 =>
              change Disjoint
                (match eSlot j₁ with
                  | .inr (.inl x) => ({x.val} : Finset (Leaf3 (m + 1)))
                  | _ => ∅)
                (match eSlot j₂ with
                  | .inr (.inl x) => ({x.val} : Finset (Leaf3 (m + 1)))
                  | _ => ∅)
              rw [hs1, hs2]; simp only [Finset.disjoint_singleton]
              intro heq; apply hne'
              exact eSlot.injective (by rw [hs1, hs2, show x1 = x2 from Subtype.ext heq])
    rw [Finset.card_biUnion hdis]
    calc ∑ j ∈ J₁_slot, (match eSlot j with
          | .inr (.inl x) => ({x.val} : Finset (Leaf3 (m + 1))) | _ => ∅).card
        = ∑ _j ∈ J₁_slot, 1 := Finset.sum_congr rfl fun j hj => by
            have hleft := (Finset.mem_filter.mp hj).2
            cases hs : eSlot j with
            | inl _ => rw [hs] at hleft; cases hleft
            | inr s => cases s with | inl _ => rfl | inr _ => rw [hs] at hleft; cases hleft
      _ = J₁_slot.card := by simp
  have hJ2_card : J₂.card = J₂_slot.card := by
    have hdis : (J₂_slot : Set (Fin r)).PairwiseDisjoint (fun j =>
        match eSlot j with | .inr (.inr n) => ({n} : Finset (Neg3 (m + 1))) | _ => ∅) := by
      intro j₁ hj₁ j₂ hj₂ hne'
      have hleft := (Finset.mem_filter.mp hj₁).2
      have hright := (Finset.mem_filter.mp hj₂).2
      cases hs1 : eSlot j₁ with
      | inl _ => rw [hs1] at hleft; cases hleft
      | inr s1 => cases s1 with
        | inl _ => rw [hs1] at hleft; cases hleft
        | inr n1 => cases hs2 : eSlot j₂ with
          | inl _ => rw [hs2] at hright; cases hright
          | inr s2 => cases s2 with
            | inl _ => rw [hs2] at hright; cases hright
            | inr n2 =>
              change Disjoint
                (match eSlot j₁ with | .inr (.inr n) => ({n} : Finset (Neg3 (m + 1))) | _ => ∅)
                (match eSlot j₂ with | .inr (.inr n) => ({n} : Finset (Neg3 (m + 1))) | _ => ∅)
              rw [hs1, hs2]; simp only [Finset.disjoint_singleton]
              intro heq; apply hne'
              exact eSlot.injective (by rw [hs1, hs2, heq])
    rw [Finset.card_biUnion hdis]
    calc ∑ j ∈ J₂_slot, (match eSlot j with
          | .inr (.inr n) => ({n} : Finset (Neg3 (m + 1))) | _ => ∅).card
        = ∑ _j ∈ J₂_slot, 1 := Finset.sum_congr rfl fun j hj => by
            have hleft := (Finset.mem_filter.mp hj).2
            cases hs : eSlot j with
            | inl _ => rw [hs] at hleft; cases hleft
            | inr s => cases s with | inl _ => rw [hs] at hleft; cases hleft | inr _ => rfl
      _ = J₂_slot.card := by simp
  have hfac2 : ∀ q ∈ Q_supp,
      (∑ ω₂ ∈ (F_vq q).filter (fun ω₂ => ∀ j : ↥J, match eSlot j.val with
        | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
        | .inr (.inl x) => leafAt ω₂ x.val = t j
        | _ => True), ν ω₂ / Z_v q) ≤
      (if J₁_slot.Nonempty then c₁⁻¹ * s ^ (lam * (J₁.card : ℝ) + (4 : ℝ) ^ m * δ) /
        (rest.card : ℝ) ^ J₁.card else 1) := by
    intro q hq
    split_ifs with hJ1ne
    · rw [← Finset.sum_div]
      let E₂ := (F_vq q).filter fun ω₂ => ∀ j : ↥J, match eSlot j.val with
        | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
        | .inr (.inl x) => leafAt ω₂ x.val = t j
        | _ => True
      change (∑ ω' ∈ E₂, ν ω') / Z_v q ≤ _
      rcases E₂.eq_empty_or_nonempty with he | ⟨ω₂, hω₂⟩
      · rw [he, Finset.sum_empty, zero_div]; positivity
      have hω₂_vq : ω₂ ∈ F_vq q := (Finset.mem_filter.mp hω₂).1
      obtain ⟨hω₂F, hvω₂, hQω₂⟩ := hFvq_spec q ω₂ hω₂_vq
      have hsub_box : E₂ ⊆ fibreAt (fun t' => (v t', leafSub (S ∪ J₁) t')) ω₂ := by
        intro ω' hω'
        obtain ⟨_, hv', hQ'⟩ := hFvq_spec q ω' (Finset.mem_filter.mp hω').1
        rw [mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
        refine ⟨hv'.trans hvω₂.symm, fun x hx => ?_⟩
        rcases Finset.mem_union.mp hx with hxS | hxUnion
        · exact (leafSub_eq_iff S ω' ω₂).mp (hQ'.trans hQω₂.symm) x hxS
        · obtain ⟨j, hj1, hxj⟩ := Finset.mem_biUnion.mp hxUnion
          have hjJ : j ∈ J := (Finset.mem_filter.mp hj1).1
          have hleft := (Finset.mem_filter.mp hω').2 ⟨j, hjJ⟩
          have hright := (Finset.mem_filter.mp hω₂).2 ⟨j, hjJ⟩
          cases hs : eSlot j with
          | inl _ => rw [hs] at hxj; exact absurd hxj (Finset.notMem_empty _)
          | inr s' => cases s' with
            | inr _ => rw [hs] at hxj; exact absurd hxj (Finset.notMem_empty _)
            | inl x' =>
              rw [hs] at hxj hleft hright; dsimp only at hxj hleft hright
              rw [Finset.mem_singleton] at hxj
              rw [hxj, hleft, hright]
      have hnum_le : ∑ ω' ∈ E₂, ν ω' ≤
          fibreMass ν (fun t' => (v t', leafSub (S ∪ J₁) t')) ω₂ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ => hν_nn _
      obtain ⟨ω_q, _, _, hvq, hQq, _, hZv_ge⟩ := hZu_ge q hq
      have hvol_eq : fibreMass ν (fun t' => (v t', Q t')) ω_q =
          fibreMass ν (fun t' => (v t', leafSub S t')) ω₂ := by
        unfold fibreMass; congr 1; ext t'
        dsimp only [Q, v, S]
        rw [mem_fibreAt, mem_fibreAt, Prod.mk.injEq, Prod.mk.injEq, hvq, hQq, hvω₂, hQω₂]
      let J₁_b := restrictChildLeaves b J₁
      have hJ1_sub_Sb : J₁ ⊆ S_b_all := by
        intro x hx; obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
        cases hs : eSlot j with
        | inl _ => rw [hs] at hxj; exact absurd hxj (Finset.notMem_empty _)
        | inr s' => cases s' with
          | inr _ => rw [hs] at hxj; exact absurd hxj (Finset.notMem_empty _)
          | inl x' =>
            rw [hs] at hxj; dsimp only at hxj; rw [Finset.mem_singleton] at hxj
            rw [hxj]; exact (hSv_spec x'.val x'.prop).1
      have hJ1_eq_emb : J₁ = embedChildLeaves b J₁_b := by
        ext x; rw [mem_embedChildLeaves]; rcases x with ⟨i, j⟩; constructor
        · intro hij
          have hmb := (mem_embedChildLeaves b Finset.univ (i, j)).mp (hJ1_sub_Sb hij)
          refine ⟨hmb.1, ?_⟩
          have hi : i = b := hmb.1
          rw [hi] at hij; exact (mem_restrictChildLeaves b J₁ j).mpr hij
        · rintro ⟨hi, hj'⟩
          change i = b at hi; rw [hi]; exact (mem_restrictChildLeaves b J₁ j).mp hj'
      have hJ1b_card : J₁_b.card = J₁.card := by
        rw [hJ1_eq_emb]
        exact (Finset.card_image_of_injective J₁_b
          (f := fun j : Leaf3 m => ((b, j) : Leaf3 (m + 1))) (fun _ _ h => (Prod.mk.inj h).2)).symm
      have hdis_S : Disjoint S_b J₁_b := disjoint_left.mpr fun j hjS hj1 => by
        have hleft : ((b, j) : Leaf3 (m + 1)) ∈ J₁ := (mem_restrictChildLeaves b J₁ j).mp hj1
        obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hleft
        cases hs : eSlot k with
        | inl _ => rw [hs] at hxk; exact absurd hxk (Finset.notMem_empty _)
        | inr s' => cases s' with
          | inr _ => rw [hs] at hxk; exact absurd hxk (Finset.notMem_empty _)
          | inl x' =>
            rw [hs] at hxk; dsimp only at hxk
            have hxk' : ((b, j) : Leaf3 (m + 1)) = x'.val := Finset.mem_singleton.mp hxk
            have hbj : ((b, j) : Leaf3 (m + 1)) ∈ S :=
              (mem_embedChildLeaves b S_b (b, j)).mpr ⟨rfl, hjS⟩
            exact (hSv_spec x'.val x'.prop).2 (hxk' ▸ hbj)
      have hS_union : S ∪ J₁ = embedChildLeaves b (S_b ∪ J₁_b) := by
        rw [hJ1_eq_emb]; ext x
        rw [Finset.mem_union, mem_embedChildLeaves, mem_embedChildLeaves, mem_embedChildLeaves,
          Finset.mem_union, and_or_left]
      have hch_eq : chosenMax T E_3 s lam δ m (child3 ω₂ b) = S_b :=
        (Finset.mem_filter.mp hω₂F).2.2.2.2.1
      have happrox :=
        (chosenMax_spec hne T E_3 (lam :=
          lam) hs (by linarith [hlam9]) hδ hcard' m (child3 ω₂ b)).2
      rw [hch_eq] at happrox
      have hext :=
          cond_prob_leaf_extend_le hne hs (root3 T) S_b J₁_b hdis_S (child3 ω₂ b) happrox
      rw [← fibreMass_inAt_leafSub_child_eq hne T b (S_b ∪ J₁_b) ω₂,
        ← fibreMass_inAt_leafSub_child_eq hne T b S_b ω₂, ← hS_union, hJ1b_card,
        Fintype.card_coe] at hext
      have hv_pos : 0 < fibreMass ν (fun t' => (v t', leafSub S t')) ω₂ :=
        fibreMass_pos hν_pos _ _
      have hZv_ge' : c₁ * fibreMass ν (fun t' => (v t', leafSub S t')) ω₂ ≤ Z_v q := by
        rwa [← hvol_eq]
      exact (cancel_div_inv_le hc1_pos hv_pos (fibreMass_pos hν_pos _ _).le hnum_le hZv_ge').trans
        ((mul_le_mul_of_nonneg_left hext (inv_nonneg.mpr hc1_pos.le)).trans (by rw [mul_div_assoc]))
    · rw [← Finset.sum_div, div_le_one (hZv_pos q hq), hZv_def q]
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
        p_q q * (c₁⁻¹ * s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ m * δ) /
          (rest.card : ℝ) ^ J.card) := by
      have hf1 : (∑ ω₁ ∈ (F_uq q).filter (fun ω₁ => ∀ j : ↥J, match eSlot j.val with
          | .inl (.inl x) => leafAt ω₁ x.val = t j
          | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
          | _ => True), ν ω₁ / Z_u q) ≤ 1 := by
        rw [← Finset.sum_div, div_le_one (hZu_pos q hq), hZu_def q]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hν_nn _
      have hf2 := hfac2 q hq
      rw [ite_eq_left hJ1ne, hJ1eq] at hf2
      have hf2_nn : (0 : ℝ) ≤ ∑ ω₂ ∈ (F_vq q).filter (fun ω₂ =>
          ∀ j : ↥J, match eSlot j.val with
          | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
          | .inr (.inl x) => leafAt ω₂ x.val = t j
          | _ => True), ν ω₂ / Z_v q :=
        Finset.sum_nonneg fun _ _ => div_nonneg (hν_nn _) (hZv_pos q hq).le
      calc _ ≤ p_q q * (1 * (c₁⁻¹ * s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ m * δ) /
                (rest.card : ℝ) ^ J.card)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hf1 hf2 hf2_nn zero_le_one) (hpq_nn q)
        _ = _ := by rw [one_mul]
    calc _ ≤
        ∑ q ∈ Q_supp, p_q q * (c₁⁻¹ * s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ m * δ) /
              (rest.card : ℝ) ^ J.card) := Finset.sum_le_sum hterm
      _ = (∑ q ∈ Q_supp, p_q q) * (c₁⁻¹ * s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ m * δ) /
              (rest.card : ℝ) ^ J.card) := (Finset.sum_mul _ _ _).symm
      _ = c₁⁻¹ * s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ m * δ) /
              (rest.card : ℝ) ^ J.card := by rw [hpq_sum, one_mul]
      _ ≤ C_const * (K : ℝ) ^ J.card / (rest.card : ℝ) ^ J.card := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hRpos.le _)
          have hpow_le : s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ m * δ) ≤ (K : ℝ) ^ J.card :=
              by
            have hJge1 : 1 ≤ (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJne
            have hexp_le : lam * (J.card : ℝ) + (4 : ℝ) ^ m * δ ≤
                (lam + (4 : ℝ) ^ (m + 1) * δ) * (J.card : ℝ) := by
              have h4le : (4 : ℝ) ^ m * δ ≤ (4 : ℝ) ^ (m + 1) * δ := by
                have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ m := pow_nonneg (by norm_num) m
                rw [pow_succ']; nlinarith only [h4nn, hδ]
              have h4nn1 : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) * δ :=
                mul_nonneg (pow_nonneg (by norm_num) _) hδ
              nlinarith only [hJge1, h4le, h4nn1]
            calc s ^ (lam * (J.card : ℝ) + (4 : ℝ) ^ m * δ)
                ≤ s ^ ((lam + (4 : ℝ) ^ (m + 1) * δ) * (J.card : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hs.le hexp_le
              _ = (s ^ (lam + (4 : ℝ) ^ (m + 1) * δ)) ^ (J.card : ℝ) :=
                  Real.rpow_mul (by linarith) _ _
              _ = (s ^ (lam + (4 : ℝ) ^ (m + 1) * δ)) ^ J.card := Real.rpow_natCast _ _
              _ ≤ (K : ℝ) ^ J.card := pow_le_pow_left₀ (by positivity) hK_leaf _
          rw [show c₁⁻¹ = 1 / c₁ from (one_div c₁).symm]
          have hC_nn : 0 ≤ C_const := le_trans (by positivity) hC_ge1
          exact mul_le_mul hC_ge1 hpow_le (by positivity) hC_nn
  · let B_fac : ℝ := if J₁_slot.Nonempty
      then c₁⁻¹ * s ^ (lam * (J₁.card : ℝ) + (4 : ℝ) ^ m * δ) /
        (rest.card : ℝ) ^ J₁.card else 1
    have hB_nn : 0 ≤ B_fac := by dsimp only [B_fac]; split_ifs <;> positivity
    let C_rat : ℝ := s ^ (1 / 10 + 3 * (4 : ℝ) ^ (m + 1) * δ + 3 * δ)
    have hstep_q : ∀ q ∈ Q_supp,
        p_q q * (∑ ω₁ ∈ (F_uq q).filter (fun ω₁ => ∀ j : ↥J, match eSlot j.val with
          | .inl (.inl x) => leafAt ω₁ x.val = t j
          | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
          | _ => True), ν ω₁ / Z_u q) ≤
        c₁⁻¹ * c₁⁻¹ * C_rat * (rest.card : ℝ) *
          ∑ ω₁ ∈ (Finset.univ.filter fun ω₁ => u ω₁ = u₀ ∧ Q ω₁ = q ∧
            ∀ j : ↥J, match eSlot j.val with
              | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
              | _ => True), ν ω₁ := by
      intro q hq
      obtain ⟨ω_q, hω_qF, huq, hvq, hQq, hZu_q, _⟩ := hZu_ge q hq
      obtain ⟨hgood_q, hloss_q, hclip_q, hch_q, _⟩ := (Finset.mem_filter.mp hω_qF).2
      have hrat := (cancel_cond_ratios hne T hTeq E_3 hs hlam9 hδ hδ_small hcard'
        a b S_b ω_q hgood_q hloss_q hclip_q hch_q).2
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
      have hQu_sym : fibreMass ν (fun x => (Q x, u x)) ω_q
          = fibreMass ν (fun x => (u x, Q x)) ω_q := by
        unfold fibreMass; congr 1; ext x; simp [mem_fibreAt, and_comm]
      have hu_vol : fibreMass ν u ω_q = (rest.card : ℝ)⁻¹ := by
        rw [fibreMass_unif3_outAt hne T hTeq a ω_q, Fintype.card_coe]
      have hfac_pq : p_q q / Z_u q ≤ c₁⁻¹ * c₁⁻¹ * C_rat * (rest.card : ℝ) := by
        have hleft : p_q q ≤
            c₁⁻¹ * (C_rat * (fibreMass ν (fun x => (u x, Q x)) ω_q *
              (rest.card : ℝ))) := by
          refine hpq_le.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc1_pos.le))
          rw [hQu_sym, hu_vol, div_inv_eq_mul] at hrat; exact hrat
        exact cancel_fac_pq_le hc1_pos (fibreMass_pos hν_pos _ _)
          (by positivity) hRpos.le hleft hZu_q
      rw [← Finset.sum_div, ← mul_div_assoc, mul_comm (p_q q), mul_div_assoc,
        mul_comm _ (p_q q / Z_u q)]
      have hsub : (F_uq q).filter (fun ω₁ => ∀ j : ↥J, match eSlot j.val with
          | .inl (.inl x) => leafAt ω₁ x.val = t j
          | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
          | _ => True) ⊆
        Finset.univ.filter fun ω₁ => u ω₁ = u₀ ∧ Q ω₁ = q ∧
          ∀ j : ↥J, match eSlot j.val with
            | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
            | _ => True := by
        intro ω₁ hω₁
        obtain ⟨hfu, hpred⟩ := Finset.mem_filter.mp hω₁
        obtain ⟨_, hu1, hQ1⟩ := hFuq_spec q ω₁ hfu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, hQ1, fun j => ?_⟩
        have hj := hpred j
        cases hs : eSlot j.val with
        | inl _ => trivial
        | inr s' => cases s' with | inl _ => trivial | inr n => rw [hs] at hj; exact hj
      exact mul_le_mul hfac_pq (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hν_nn _)
        (Finset.sum_nonneg fun _ _ => hν_nn _) (by positivity)
    have htot_neg : ∑ q ∈ Q_supp,
        ∑ ω₁ ∈ (Finset.univ.filter fun ω₁ => u ω₁ = u₀ ∧ Q ω₁ = q ∧
          ∀ j : ↥J, match eSlot j.val with
            | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
            | _ => True), ν ω₁ ≤ ((rest.card : ℝ)⁻¹) ^ (J₂.card + 1) := by
      let E_neg := Finset.univ.filter fun ω₁ : Tree3 ↥rest (m + 1) => u ω₁ = u₀ ∧
        ∀ j : ↥J, match eSlot j.val with
          | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
          | _ => True
      have hsum_le : (∑ q ∈ Q_supp,
          ∑ ω₁ ∈ (Finset.univ.filter fun ω₁ => u ω₁ = u₀ ∧ Q ω₁ = q ∧
            ∀ j : ↥J, match eSlot j.val with
              | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
              | _ => True), ν ω₁) ≤ ∑ ω₁ ∈ E_neg, ν ω₁ := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω₁ hω₁ => ?_) fun _ _ _ =>
            hν_nn _
          obtain ⟨q, _, hmem⟩ := Finset.mem_biUnion.mp hω₁
          obtain ⟨_, hu1, _, hp⟩ := Finset.mem_filter.mp hmem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, hp⟩
        · intro q₁ _ q₂ _ hne'
          exact disjoint_left.mpr fun ω₁ hleft hright =>
            hne' ((Finset.mem_filter.mp hleft).2.2.1.symm.trans (Finset.mem_filter.mp hright).2.2.1)
      refine hsum_le.trans ?_
      rcases E_neg.eq_empty_or_nonempty with he | ⟨ω₁, hω₁⟩
      · rw [he, Finset.sum_empty]; positivity
      let σ := shiftFin3 a
      have hsub_box : E_neg ⊆ (fibreAt (fun x => (root3 T x, fun j : ↥J₂ => neg3 T x j.val))
          (permNode3 σ ω₁)).map (permNode3 σ).symm.toEmbedding := by
        intro ω' hω'
        refine Finset.mem_map.mpr ⟨permNode3 σ ω', ?_, (permNode3 σ).symm_apply_apply ω'⟩
        rw [mem_fibreAt, Prod.mk.injEq]
        refine ⟨?_, funext fun ⟨n, hn⟩ => ?_⟩
        · simp only [root3_eq_outTriple_zero, outTriple_permNode3 T hTeq, σ, shiftFin3_symm_zero]
          exact (Finset.mem_filter.mp hω').2.1.trans (Finset.mem_filter.mp hω₁).2.1.symm
        · obtain ⟨j, hj2, hnj⟩ := Finset.mem_biUnion.mp hn
          have hjJ : j ∈ J := (Finset.mem_filter.mp hj2).1
          have hleft := (Finset.mem_filter.mp hω').2.2 ⟨j, hjJ⟩
          have hright := (Finset.mem_filter.mp hω₁).2.2 ⟨j, hjJ⟩
          cases hs : eSlot j with
          | inl _ => rw [hs] at hnj; exact absurd hnj (Finset.notMem_empty _)
          | inr s' => cases s' with
            | inl _ => rw [hs] at hnj; exact absurd hnj (Finset.notMem_empty _)
            | inr n' =>
              rw [hs] at hnj hleft hright; dsimp only at hnj hleft hright; rw
                [Finset.mem_singleton] at hnj
              subst hnj; exact hleft.trans hright.symm
      calc ∑ ω' ∈ E_neg, ν ω'
          ≤ ∑ ω' ∈ (fibreAt (fun x => (root3 T x, fun j : ↥J₂ => neg3 T x j.val))
              (permNode3 σ ω₁)).map (permNode3 σ).symm.toEmbedding, ν ω' :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ => hν_nn _
        _ = fibreMass ν (fun x =>
            (root3 T x, fun j : ↥J₂ => neg3 T x j.val)) (permNode3 σ ω₁) := by
            rw [Finset.sum_map]; rfl
        _ = ((rest.card : ℝ)⁻¹) ^ (J₂.card + 1) := by
            rw [fibreMass_root_neg_sub hne T J₂, Fintype.card_coe]
    let P₁ (ω₁ : Tree3 ↥rest (m + 1)) : Prop := ∀ j : ↥J, match eSlot j.val with
      | .inl (.inl x) => leafAt ω₁ x.val = t j
      | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
      | _ => True
    let P₂ (ω₂ : Tree3 ↥rest (m + 1)) : Prop := ∀ j : ↥J, match eSlot j.val with
      | .inl (.inr n) => neg3 T (child3 ω₂ b) n = t j
      | .inr (.inl x) => leafAt ω₂ x.val = t j
      | _ => True
    let P₃ (q : Leaf3 (m + 1) → Option ↥rest) (ω₁ : Tree3 ↥rest (m + 1)) : Prop :=
      u ω₁ = u₀ ∧ Q ω₁ = q ∧ ∀ j : ↥J, match eSlot j.val with
        | .inr (.inr n) => neg3 T (permNode3 (shiftFin3 a) ω₁) n = t j
        | _ => True
    have hs0 : 0 < s := by linarith
    have hCrat_nn : 0 ≤ C_rat := Real.rpow_nonneg hs0.le _
    have htot : ∑ q ∈ Q_supp, p_q q *
        ((∑ ω₁ ∈ (F_uq q).filter P₁, ν ω₁ / Z_u q) *
         (∑ ω₂ ∈ (F_vq q).filter P₂, ν ω₂ / Z_v q)) ≤
        B_fac * (c₁⁻¹ * c₁⁻¹ * C_rat * ((rest.card : ℝ)⁻¹) ^ J₂.card) := by
      calc _ ≤ ∑ q ∈ Q_supp, B_fac * (c₁⁻¹ * c₁⁻¹ * C_rat * (rest.card : ℝ) *
                ∑ ω₁ ∈ Finset.univ.filter (P₃ q), ν ω₁) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hleft := hstep_q q hq
            have hright := hfac2 q hq
            have hnn2 : (0 : ℝ) ≤ ∑ ω₂ ∈ (F_vq q).filter P₂, ν ω₂ / Z_v q :=
              Finset.sum_nonneg fun _ _ => div_nonneg (hν_nn _) (hZv_pos q hq).le
            calc p_q q * ((∑ ω₁ ∈ (F_uq q).filter P₁, ν ω₁ / Z_u q) *
                    (∑ ω₂ ∈ (F_vq q).filter P₂, ν ω₂ / Z_v q))
                = (p_q q * ∑ ω₁ ∈ (F_uq q).filter P₁, ν ω₁ / Z_u q) *
                    (∑ ω₂ ∈ (F_vq q).filter P₂, ν ω₂ / Z_v q) := by ring
              _ ≤ (c₁⁻¹ * c₁⁻¹ * C_rat * (rest.card : ℝ) *
                    ∑ ω₁ ∈ Finset.univ.filter (P₃ q), ν ω₁) * B_fac :=
                  mul_le_mul hleft hright hnn2
                    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hν_nn _))
              _ = _ := by ring
        _ = B_fac * (c₁⁻¹ * c₁⁻¹ * C_rat * (rest.card : ℝ) *
              ∑ q ∈ Q_supp, ∑ ω₁ ∈ Finset.univ.filter (P₃ q), ν ω₁) := by
            simp_rw [← Finset.mul_sum]
        _ ≤ B_fac * (c₁⁻¹ * c₁⁻¹ * C_rat * (rest.card : ℝ) *
              ((rest.card : ℝ)⁻¹) ^ (J₂.card + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htot_neg (by positivity)) hB_nn
        _ = B_fac * (c₁⁻¹ * c₁⁻¹ * C_rat * ((rest.card : ℝ)⁻¹) ^ J₂.card) := by
            have hinv_c : (rest.card : ℝ) * ((rest.card : ℝ)⁻¹) ^ (J₂.card + 1) =
                ((rest.card : ℝ)⁻¹) ^ J₂.card := by
              rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul]
            rw [mul_assoc (c₁⁻¹ * c₁⁻¹ * C_rat), hinv_c]
    refine htot.trans ?_
    have hJ2ge1 : 1 ≤ J₂.card := by rw [hJ2_card]; exact Finset.card_pos.mpr hJ2ne
    have hJsum : J₁.card + J₂.card = J.card := by rw [hJ1_card, hJ2_card, hJ_split]
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hC_nn : 0 ≤ C_const :=
      le_trans (by positivity : (0 : ℝ) ≤ c₁⁻¹ * c₁⁻¹) hC_ge2
    have hCrat_mul : s ^ ((4 : ℝ) ^ m * δ) * C_rat ≤ (K : ℝ) ^ J₂.card := by
      have h4le : (4 : ℝ) ^ m * δ ≤ (4 : ℝ) ^ (m + 1) * δ := by
        have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ m := pow_nonneg (by norm_num) m
        rw [pow_succ']; nlinarith only [h4nn, hδ]
      calc s ^ ((4 : ℝ) ^ m * δ) * C_rat
          = s ^ ((4 : ℝ) ^ m * δ + (1 / 10 + 3 * (4 : ℝ) ^ (m + 1) * δ + 3 * δ)) :=
            (Real.rpow_add hs0 _ _).symm
        _ ≤ s ^ (1 / 10 + 4 * (4 : ℝ) ^ (m + 1) * δ + 3 * δ) :=
            Real.rpow_le_rpow_of_exponent_le hs.le (by linarith)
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
      have hsplit_rpow : s ^ (lam * (J₁.card : ℝ) + (4 : ℝ) ^ m * δ) =
          s ^ (lam * (J₁.card : ℝ)) * s ^ ((4 : ℝ) ^ m * δ) := Real.rpow_add hs0 _ _
      have hrhs_eq : c₁⁻¹ * s ^ (lam * (J₁.card : ℝ) + (4 : ℝ) ^ m * δ) /
          (rest.card : ℝ) ^ J₁.card *
          (c₁⁻¹ * c₁⁻¹ * C_rat * ((rest.card : ℝ)⁻¹) ^ J₂.card) =
          (c₁⁻¹ * c₁⁻¹ * c₁⁻¹) *
            (s ^ (lam * (J₁.card : ℝ)) * (s ^ ((4 : ℝ) ^ m * δ) * C_rat)) /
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
      have hCrat_le : C_rat ≤ (K : ℝ) ^ J.card := by
        rw [← hJ2eq]
        have hleft : (1 : ℝ) ≤ s ^ ((4 : ℝ) ^ m * δ) :=
          Real.one_le_rpow hs.le (by positivity)
        calc C_rat = 1 * C_rat := (one_mul _).symm
          _ ≤ s ^ ((4 : ℝ) ^ m * δ) * C_rat := mul_le_mul_of_nonneg_right hleft hCrat_nn
          _ ≤ (K : ℝ) ^ J₂.card := hCrat_mul
      rw [one_mul, hJ2eq, inv_pow, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hRpos.le _)
      exact mul_le_mul hC_ge2 hCrat_le hCrat_nn hC_nn

end CancellationTheorem

end TripleSums
