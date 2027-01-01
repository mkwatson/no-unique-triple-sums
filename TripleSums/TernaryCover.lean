/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.TernarySplit

/-!
Splitting a ternary tree gives two alphabets whose sums, up to a small error, cover a positive
fraction of the remainder. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section ConditionalSurprisalAndCover

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exact conditional independence: whenever `J ⊆ Leaf3 (l + 1)` avoids child `b`, `outTriple ·
a` is conditionally independent of `leafSub J` given `otherIn b`. -/
lemma cond_indep_otherIn (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    {l : ℕ} (a b : Fin 3) (J : Finset (Leaf3 (l + 1))) (hJb : ∀ x ∈ J, x.1 ≠ b)
    (ω : Tree3 α (l + 1)) :
    let ν := unif3 α (l + 1)
    let otherIn (u : Tree3 α (l + 1)) : {i : Fin 3 // i ≠ b} → α :=
        fun i => inTriple T u i.val
    fibreMass ν (fun u => (outTriple T u a, otherIn u, leafSub J u)) ω * fibreMass ν otherIn ω =
      fibreMass ν (fun u => (outTriple T u a, otherIn u)) ω *
        fibreMass ν (fun u => (otherIn u, leafSub J u)) ω := by
  intro ν otherIn
  -- Express `Tree3 α (l + 1)` as `Tree3 α l` (child `b`) × `(other children)`.
  have hother : ∃ b₁ b₂ : Fin 3, b₁ ≠ b ∧ b₂ ≠ b ∧ b₁ ≠ b₂ ∧
      ∀ c : Fin 3, c = b ∨ c = b₁ ∨ c = b₂ := by
    fin_cases b
    · exact ⟨1, 2, by decide, by decide, by decide, fun c => by fin_cases c <;> simp⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun c => by fin_cases c <;> simp⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun c => by fin_cases c <;> simp⟩
  obtain ⟨b₁, b₂, hb1, hb2, hb12, hcov3⟩ := hother
  let e : Tree3 α l × (Tree3 α l × Tree3 α l) ≃ Tree3 α (l + 1) :=
    { toFun := fun p => (nodeEquiv l).symm fun c =>
        if c = b then p.1 else if c = b₁ then p.2.1 else p.2.2
      invFun := fun t => (child3 t b, (child3 t b₁, child3 t b₂))
      left_inv := fun ⟨tb, tb1, tb2⟩ => by
        simp only [Prod.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · simpa [nodeEquiv] using congrFun ((nodeEquiv l).apply_symm_apply
            (fun c => if c = b then tb else if c = b₁ then tb1 else tb2)) b
        · simpa [nodeEquiv, hb1] using congrFun ((nodeEquiv l).apply_symm_apply
            (fun c => if c = b then tb else if c = b₁ then tb1 else tb2)) b₁
        · simpa [nodeEquiv, hb2, hb12.symm] using congrFun ((nodeEquiv l).apply_symm_apply
            (fun c => if c = b then tb else if c = b₁ then tb1 else tb2)) b₂
      right_inv := fun t => by
        apply (nodeEquiv l).injective
        rw [(nodeEquiv l).apply_symm_apply]
        funext c
        rcases hcov3 c with rfl | rfl | rfl <;> simp [nodeEquiv, hb1, hb2, hb12.symm] }
  have hν_e : ∀ p, ν (e p) = unif3 α l p.1 * (unif3 α l p.2.1 * unif3 α l p.2.2) := by
    intro p; unfold ν unif3
    rw [card_tree3, card_tree3, pow_succ', ← mul_inv, ← mul_inv, ← Nat.cast_mul,
      ← Nat.cast_mul, ← pow_add, ← pow_add]; ring_nf
  have hchild_e (p : Tree3 α l × (Tree3 α l × Tree3 α l)) :
      child3 (e p) b = p.1 ∧ child3 (e p) b₁ = p.2.1 ∧ child3 (e p) b₂ = p.2.2 := by
    have h := e.left_inv p
    exact ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h,
      congrArg (Prod.snd ∘ Prod.snd) h⟩
  let ν₁ := unif3 α l
  let ν₂ (q : Tree3 α l × Tree3 α l) : ℝ := unif3 α l q.1 * unif3 α l q.2
  have hν₂_sum : ∑ q : Tree3 α l × Tree3 α l, ν₂ q = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [ν₂, ← Finset.mul_sum, unif3_sum hne l, mul_one]
    exact unif3_sum hne l
  have hν₁_sum : ∑ t : Tree3 α l, ν₁ t = 1 := unif3_sum hne l
  -- Under `e`, `otherIn (e (t, q))` depends ONLY on `q` (`(root3 T q.1, root3 T q.2)`),
  -- `leafSub J (e (t, q))` depends ONLY on `q`,
  -- and `outTriple T (e (t, q)) a` depends ONLY on `(root3 T t, otherIn (e (t, q)))`.
  let y_ω := otherIn ω
  let u_ω := outTriple T ω a
  let P_root (t : Tree3 α l) : Prop :=
    T (fun c =>
      if c = b then root3 T t else if c =
      b₁ then y_ω ⟨b₁, hb1⟩ else y_ω ⟨b₂, hb2⟩) a = u_ω
  let P_other (q : Tree3 α l × Tree3 α l) : Prop :=
    root3 T q.1 = y_ω ⟨b₁, hb1⟩ ∧ root3 T q.2 = y_ω ⟨b₂, hb2⟩
  let P_leaf (q : Tree3 α l × Tree3 α l) : Prop :=
    (∀ j ∈ restrictChildLeaves b₁ J, leafAt q.1 j = leafAt (child3 ω b₁) j) ∧
    (∀ j ∈ restrictChildLeaves b₂ J, leafAt q.2 j = leafAt (child3 ω b₂) j)
  have hiff_other (p : Tree3 α l × (Tree3 α l × Tree3 α l)) :
      otherIn (e p) = y_ω ↔ P_other p.2 := by
    obtain ⟨_, hleft, hright⟩ := hchild_e p
    simp only [P_other, funext_iff, otherIn, inTriple, y_ω]
    constructor
    · intro h; exact ⟨by simpa [hleft] using h ⟨b₁, hb1⟩,
        by simpa [hright] using h ⟨b₂, hb2⟩⟩
    · rintro ⟨hleft', hright'⟩ ⟨c, hc⟩
      rcases hcov3 c with rfl | rfl | rfl
      · exact absurd rfl hc
      · simpa [hleft] using hleft'
      · simpa [hright] using hright'
  have hiff_leaf (p : Tree3 α l × (Tree3 α l × Tree3 α l)) :
      leafSub J (e p) = leafSub J ω ↔ P_leaf p.2 := by
    obtain ⟨_, hleft, hright⟩ := hchild_e p
    rw [leafSub_eq_iff]
    simp only [P_leaf, restrictChildLeaves, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · simpa [leafAt_node, hleft] using h (b₁, j) hj
      · simpa [leafAt_node, hright] using h (b₂, j) hj
    · rintro ⟨hleft', hright'⟩ ⟨c, j⟩ hcj
      rcases hcov3 c with rfl | rfl | rfl
      · exact absurd rfl (hJb (c, j) hcj)
      · simpa [leafAt_node, hleft] using hleft' j hcj
      · simpa [leafAt_node, hright] using hright' j hcj
  have hiff_u (p : Tree3 α l × (Tree3 α l × Tree3 α l)) (ho : P_other p.2) :
      outTriple T (e p) a = u_ω ↔ P_root p.1 := by
    obtain ⟨hzero, hleft, hright⟩ := hchild_e p
    have hin : inTriple T (e p) =
        fun c =>
          if c = b then root3 T p.1 else if c =
          b₁ then y_ω ⟨b₁, hb1⟩ else y_ω ⟨b₂, hb2⟩ := by
      funext c; rcases hcov3 c with rfl | rfl | rfl
      · simp [inTriple, hzero]
      · simp [inTriple, hleft, hb1, ho.1]
      · simp [inTriple, hright, hb2, hb12.symm, ho.2]
    change T (inTriple T (e p)) a = u_ω ↔ _
    rw [hin]
  classical
  let mR : ℝ := ∑ t ∈ Finset.univ.filter P_root, ν₁ t
  let mO : ℝ := ∑ q ∈ Finset.univ.filter P_other, ν₂ q
  let mOL : ℝ := ∑ q ∈ Finset.univ.filter (fun q => P_other q ∧ P_leaf q), ν₂ q
  -- Compute all 4 `fibreMass` values directly via `e`.
  have hwO : fibreMass ν otherIn ω = mO := by
    unfold fibreMass fibreAt
    rw [Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hpt (t : Tree3 α l) (q : Tree3 α l × Tree3 α l) :
        (if otherIn (e (t, q)) = otherIn ω then ν (e (t, q)) else 0) =
        if P_other q then ν₁ t * ν₂ q else 0 := by
      rw [hν_e]; by_cases ho : P_other q
      · rw [ite_eq_left ((hiff_other (t, q)).mpr ho), ite_eq_left ho]
      · rw [ite_eq_right (fun h => ho ((hiff_other (t, q)).mp h)), ite_eq_right ho]
    simp_rw [hpt]
    calc ∑ t : Tree3 α l, ∑ q : Tree3 α l × Tree3 α l,
          (if P_other q then ν₁ t * ν₂ q else 0)
        = (∑ t : Tree3 α l, ν₁ t) * ∑ q ∈ Finset.univ.filter P_other, ν₂ q := by
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      _ = mO := by rw [hν₁_sum, one_mul]
  have hwOL : fibreMass ν (fun u => (otherIn u, leafSub J u)) ω = mOL := by
    unfold fibreMass fibreAt
    rw [Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hpt (t : Tree3 α l) (q : Tree3 α l × Tree3 α l) :
        (if (otherIn (e (t, q)), leafSub J (e (t, q))) = (otherIn ω, leafSub J ω)
          then ν (e (t, q)) else 0) =
        if P_other q ∧ P_leaf q then ν₁ t * ν₂ q else 0 := by
      rw [hν_e]; by_cases h : P_other q ∧ P_leaf q
      · rw [ite_eq_left (Prod.ext ((hiff_other (t, q)).mpr h.1) ((hiff_leaf (t, q)).mpr h.2)),
          ite_eq_left h]
      · rw [ite_eq_right (fun heq => h ⟨(hiff_other (t, q)).mp (Prod.mk.inj heq).1,
          (hiff_leaf (t, q)).mp (Prod.mk.inj heq).2⟩), ite_eq_right h]
    simp_rw [hpt]
    calc ∑ t : Tree3 α l, ∑ q : Tree3 α l × Tree3 α l,
          (if P_other q ∧ P_leaf q then ν₁ t * ν₂ q else 0)
        = (∑ t : Tree3 α l, ν₁ t) *
            ∑ q ∈ Finset.univ.filter (fun q => P_other q ∧ P_leaf q), ν₂ q := by
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      _ = mOL := by rw [hν₁_sum, one_mul]
  have hwUO : fibreMass ν (fun u => (outTriple T u a, otherIn u)) ω = mR * mO := by
    unfold fibreMass fibreAt
    rw [Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hpt (t : Tree3 α l) (q : Tree3 α l × Tree3 α l) :
        (if (outTriple T (e (t, q)) a, otherIn (e (t, q))) = (outTriple T ω a, otherIn ω)
          then ν (e (t, q)) else 0) =
        (if P_root t then ν₁ t else 0) * (if P_other q then ν₂ q else 0) := by
      rw [hν_e]
      by_cases ho : P_other q
      · by_cases hr : P_root t
        · rw [ite_eq_left (Prod.ext ((hiff_u (t, q) ho).mpr hr) ((hiff_other (t, q)).mpr ho)),
            ite_eq_left hr, ite_eq_left ho]
        · rw [ite_eq_right (fun h => hr ((hiff_u (t, q) ho).mp (Prod.mk.inj h).1)),
            ite_eq_right hr, zero_mul]
      · rw [ite_eq_right (fun h => ho ((hiff_other (t, q)).mp (Prod.mk.inj h).2)),
          ite_eq_right ho, mul_zero]
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hwUOL : fibreMass ν (fun u => (outTriple T u a, otherIn u, leafSub J u)) ω = mR * mOL := by
    unfold fibreMass fibreAt
    rw [Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hpt (t : Tree3 α l) (q : Tree3 α l × Tree3 α l) :
        (if (outTriple T (e (t, q)) a, otherIn (e (t, q)), leafSub J (e (t, q))) =
            (outTriple T ω a, otherIn ω, leafSub J ω)
          then ν (e (t, q)) else 0) =
        (if P_root t then ν₁ t else 0) * (if P_other q ∧ P_leaf q then ν₂ q else 0) := by
      rw [hν_e]
      by_cases ho : P_other q
      · by_cases hr : P_root t
        · by_cases hl : P_leaf q
          · rw [ite_eq_left (Prod.ext ((hiff_u (t, q) ho).mpr hr)
                (Prod.ext ((hiff_other (t, q)).mpr ho) ((hiff_leaf (t, q)).mpr hl))),
              ite_eq_left hr, ite_eq_left ⟨ho, hl⟩]
          · rw [ite_eq_right (fun h =>
              hl ((hiff_leaf (t, q)).mp (Prod.mk.inj (Prod.mk.inj h).2).2))]
            simp only [hr, ho, hl, and_false, ↓reduceIte, mul_zero]
        · rw [ite_eq_right (fun h => hr ((hiff_u (t, q) ho).mp (Prod.mk.inj h).1))]
          simp only [hr, ↓reduceIte, zero_mul]
      · rw [ite_eq_right (fun h => ho ((hiff_other (t, q)).mp (Prod.mk.inj (Prod.mk.inj h).2).1))]
        simp only [ho, false_and, ↓reduceIte, mul_zero]
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
  rw [hwUOL, hwO, hwUO, hwOL]; ring

/-- On any `ω` realizing the fixed split configuration on `goodEvent3Sym`, derives the three
conditional probability lower bounds `fibreMass(u_{aᵢ}, otherIn b) ≥ exp(-Bᵢ) *
  fibreMass(otherIn b)`. -/
lemma split_cond_vol_bounds (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → α)) {l : ℕ} {s lam δ : ℝ}
    (hs : 1 < s) (hlam9 : 9 / 10 < lam) (hδ : 0 ≤ δ) (hcard : (Fintype.card α : ℝ) ≤ s ^ 2)
    (b a₁ a₂ a₃ : Fin 3) (j₁ j₂ : Leaf3 l) (f₁ f₂ : Leaf3 (l + 1))
    (A₃ : Finset (Leaf3 (l + 1)))
    (hj12 : j₁ ≠ j₂) (hf1b : f₁.1 ≠ b) (hf2b : f₂.1 ≠ b)
    (hA3c : A₃.card = 2) (hA3b : ∀ x ∈ A₃, x.1 ≠ b)
    (ω : Tree3 α (l + 1))
    (hgood : ω ∈ goodEvent3Sym T E_3 l s δ)
    (hch : chosenMax T E_3 s lam δ l (child3 ω b) = {j₁, j₂})
    (hcl1 : clippedMax T E_3 s lam δ l a₁ ω = {(b, j₁), f₁})
    (hcl2 : clippedMax T E_3 s lam δ l a₂ ω = {(b, j₂), f₂})
    (hcl3 : clippedMax T E_3 s lam δ l a₃ ω = A₃) :
    let ν := unif3 α (l + 1)
    let otherIn (u : Tree3 α (l + 1)) : {i : Fin 3 // i ≠ b} → α :=
        fun i => inTriple T u i.val
    let B₁ := (1 + 3 * (1 - lam) + (5 * (4 : ℝ) ^ l + 2) * δ) * Real.log s
    let B₃ := (2 * (1 - lam) + ((4 : ℝ) ^ (l + 1) + 1) * δ) * Real.log s
    Real.exp (-B₁) * fibreMass ν otherIn ω ≤
      fibreMass ν (fun u => (outTriple T u a₁, otherIn u)) ω ∧
    Real.exp (-B₁) * fibreMass ν otherIn ω ≤
      fibreMass ν (fun u => (outTriple T u a₂, otherIn u)) ω ∧
    Real.exp (-B₃) * fibreMass ν otherIn ω ≤
      fibreMass ν (fun u => (outTriple T u a₃, otherIn u)) ω := by
  intro ν otherIn B₁ B₃
  have hlog : 0 < Real.log s := Real.log_pos hs
  have hs0 : 0 < s := by linarith
  have hlam3 : 2 < 3 * lam := by linarith
  have hH_u (c : Fin 3) : hN s ν (fun u => outTriple T u c) ω ≤ 2 := by
    unfold hN surprisal
    rw [fibreMass_unif3_outAt hne T hTeq c ω, Real.log_inv, neg_neg, div_le_iff₀ hlog]
    have hlog' := Real.log_le_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)) hcard
    rw [Real.log_pow] at hlog'; push_cast at hlog'; linarith
  -- from `B₇` + `cond_indep_otherIn`, `hN(u_a, otherIn) - hN(otherIn) ≤ hN(u_a) -
  -- iN(u_a; J) + δ`.
  have hcond_from_iN : ∀ (a : Fin 3) (J : Finset (Leaf3 (l + 1))),
      J.card ≤ 2 → (∀ x ∈ J, x.1 ≠ b) →
      hN s ν (fun u => (outTriple T u a, otherIn u)) ω - hN s ν otherIn ω ≤
        2 - iN s ν (fun u => outTriple T u a) (leafSub J) ω + δ := by
    intro a J hJc hJb
    have hB7 := goodEvent3Sym_input_loss T E_3 l s δ hgood a b J hJc
    have hind := cond_indep_otherIn hne T a b J hJb ω
    have hp1 : 0 < fibreMass ν (fun u => (outTriple T u a, otherIn u, leafSub J u)) ω :=
      fibreMass_pos (unif3_pos hne _) _ _
    have hp2 : 0 < fibreMass ν otherIn ω := fibreMass_pos (unif3_pos hne _) _ _
    have hp3 : 0 < fibreMass ν (fun u => (outTriple T u a, otherIn u)) ω :=
      fibreMass_pos (unif3_pos hne _) _ _
    have hp4 : 0 < fibreMass ν (fun u => (otherIn u, leafSub J u)) ω :=
      fibreMass_pos (unif3_pos hne _) _ _
    have hH_ind : hN s ν (fun u => (outTriple T u a, otherIn u, leafSub J u)) ω -
        hN s ν (fun u => (otherIn u, leafSub J u)) ω =
        hN s ν (fun u => (outTriple T u a, otherIn u)) ω - hN s ν otherIn ω := by
      unfold hN surprisal
      rw [← sub_div, ← sub_div]; congr 1
      have hlog_eq := congrArg Real.log hind
      rw [Real.log_mul hp1.ne' hp2.ne', Real.log_mul hp3.ne' hp4.ne'] at hlog_eq
      linarith
    rw [iN_eq_hN]
    linarith [hB7, hH_ind, hH_u a]
  -- convert `hN(u_a, otherIn) - hN(otherIn) ≤ B / log s` into `exp(-B) * fibreMass(otherIn)
  -- ≤ fibreMass(u_a, otherIn)`.
  have hvol_of_hN : ∀ (a : Fin 3) (C : ℝ),
      hN s ν (fun u => (outTriple T u a, otherIn u)) ω - hN s ν otherIn ω ≤ C →
      Real.exp (-(C * Real.log s)) * fibreMass ν otherIn ω ≤
        fibreMass ν (fun u => (outTriple T u a, otherIn u)) ω := by
    intro a C hC
    have hp1 : 0 < fibreMass ν (fun u => (outTriple T u a, otherIn u)) ω :=
      fibreMass_pos (unif3_pos hne _) _ _
    have hp2 : 0 < fibreMass ν otherIn ω := fibreMass_pos (unif3_pos hne _) _ _
    have hmul := mul_le_mul_of_nonneg_right hC hlog.le
    unfold hN surprisal at hmul
    field_simp [hlog.ne'] at hmul
    have hlog_le : -(C * Real.log s) + Real.log (fibreMass ν otherIn ω) ≤
        Real.log (fibreMass ν (fun u => (outTriple T u a, otherIn u)) ω) := by linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_add, Real.exp_log hp2, Real.exp_log hp1] at hexp
    exact hexp
  -- Helper for `a₁` and `a₂`: split leaf `{ (b, j), f }` gives `iN(u_a; {f}) ≥ 3*lam - 2 -
  -- (5*4^l + 1)*δ`.
  have hsplit_half : ∀ (a : Fin 3) (j : Leaf3 l) (f : Leaf3 (l + 1)),
      f.1 ≠ b → clippedMax T E_3 s lam δ l a ω = {(b, j), f} →
      Real.exp (-B₁) * fibreMass ν otherIn ω ≤
        fibreMass ν (fun u => (outTriple T u a, otherIn u)) ω := by
    intro a j f hfb hcl
    have hne_ef : ((b, j) : Leaf3 (l + 1)) ≠ f := fun h => hfb (congrArg Prod.fst h).symm
    have hsp := clippedMax_spec hne T hTeq E_3 hs hlam3 hδ hcard l a ω
    have hp0 : 0 ≤ pMaxAt s lam (fun u => outTriple T u a) ω := pMaxAt_nonneg hne s lam _ ω
    have hi_pair : 2 * lam - (4 : ℝ) ^ (l + 1) * δ ≤
        iN s ν (fun u => outTriple T u a) (leafSub {(b, j), f}) ω := by
      have hcast := hsp.2.1; rw [hcl] at hcast
      unfold scoreAt at hcast
      have hpc : ({((b, j) : Leaf3 (l + 1)), f} : Finset (Leaf3 (l + 1))).card = 2 :=
        card_pair_leaf3 hne_ef
      change pMaxAt s lam (fun u => outTriple T u a) ω - (4 : ℝ) ^ (l + 1) * δ ≤
        iN s ν (fun u => outTriple T u a) (leafSub {((b, j) : Leaf3 (l + 1)), f}) ω -
          lam * (({((b, j) : Leaf3 (l + 1)), f} : Finset (Leaf3 (l + 1))).card : ℝ) at hcast
      rw [hpc] at hcast; push_cast at hcast; linarith only [hcast, hp0]
    -- `B₆` gives `hN(M0, e, f) + hN(u_a, f) ≤ hN(u_a, e, f) + hN(M0, f) + δ`.
    have hB6 := goodEvent3Sym_leaf_loss T E_3 l s δ hgood a (b, j) f
    -- Convert `leafAt e, leafAt f` into `leafSub {(b,j), f}` and `leafAt f` into `leafSub {f}`.
    have hH_uf : hN s ν (fun u => (outTriple T u a, leafAt u f)) ω =
        hN s ν (fun u => (outTriple T u a, leafSub {f} u)) ω := by
      have hbox : fibreAt (fun u => (outTriple T u a, leafAt u f)) ω =
          fibreAt (fun u => (outTriple T u a, leafSub {f} u)) ω := by
        ext u; simp [mem_fibreAt, leafSub_eq_iff]
      unfold hN surprisal fibreMass; rw [hbox]
    have hH_uef : hN s ν (fun u => (outTriple T u a, leafAt u (b, j), leafAt u f)) ω =
        hN s ν (fun u => (outTriple T u a, leafSub {(b, j), f} u)) ω := by
      have hbox : fibreAt (fun u => (outTriple T u a, leafAt u (b, j), leafAt u f)) ω =
          fibreAt (fun u => (outTriple T u a, leafSub {(b, j), f} u)) ω := by
        ext u
        simp only [mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
        constructor
        · rintro ⟨hlog', heq_right, hle_third⟩; refine ⟨hlog', fun x hx => ?_⟩
          rcases (mem_pair_leaf3 ((b, j) : Leaf3 (l + 1)) f x).mp hx with rfl | rfl <;> assumption
        · rintro ⟨hlog', heq_right⟩
          exact ⟨hlog', heq_right (b, j) ((mem_pair_leaf3 _ _ _).mpr (Or.inl rfl)),
            heq_right f ((mem_pair_leaf3 _ _ _).mpr (Or.inr rfl))⟩
      unfold hN surprisal fibreMass; rw [hbox]
    have hH_Mf : hN s ν (fun u => (inTriple T u, leafAt u f)) ω =
        hN s ν (fun u => (inTriple T u, leafSub {f} u)) ω := by
      have hbox : fibreAt (fun u => (inTriple T u, leafAt u f)) ω =
          fibreAt (fun u => (inTriple T u, leafSub {f} u)) ω := by
        ext u; simp [mem_fibreAt, leafSub_eq_iff]
      unfold hN surprisal fibreMass; rw [hbox]
    have hH_Mef : hN s ν (fun u => (inTriple T u, leafAt u (b, j), leafAt u f)) ω =
        hN s ν (fun u => (inTriple T u, leafSub {(b, j), f} u)) ω := by
      have hbox : fibreAt (fun u => (inTriple T u, leafAt u (b, j), leafAt u f)) ω =
          fibreAt (fun u => (inTriple T u, leafSub {(b, j), f} u)) ω := by
        ext u
        simp only [mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
        constructor
        · rintro ⟨hlog', heq_right, hle_third⟩; refine ⟨hlog', fun x hx => ?_⟩
          rcases (mem_pair_leaf3 ((b, j) : Leaf3 (l + 1)) f x).mp hx with rfl | rfl <;> assumption
        · rintro ⟨hlog', heq_right⟩
          exact ⟨hlog', heq_right (b, j) ((mem_pair_leaf3 _ _ _).mpr (Or.inl rfl)),
            heq_right f ((mem_pair_leaf3 _ _ _).mpr (Or.inr rfl))⟩
      unfold hN surprisal fibreMass; rw [hbox]
    rw [hH_uf, hH_uef, hH_Mf, hH_Mef] at hB6
    have hH_leaf (K : Finset (Leaf3 (l + 1))) :
        hN s ν (leafSub K) ω = (K.card : ℝ) * (Real.log (Fintype.card α : ℝ) / Real.log s) :=
          by
      unfold hN surprisal; rw [fibreMass_unif3_leafSub hne K ω, Real.log_pow, Real.log_inv]; ring
    -- `iN(u_a; {(b,j), f}) - iN(u_a; {f}) ≤ iN(M0; {(b,j), f}) - iN(M0; {f}) + δ`.
    have hi_sub : iN s ν (fun u => outTriple T u a) (leafSub {(b, j), f}) ω -
        iN s ν (fun u => outTriple T u a) (leafSub {f}) ω ≤
        iN s ν (inTriple T) (leafSub {(b, j), f}) ω -
        iN s ν (inTriple T) (leafSub {f}) ω + δ := by
      rw [iN_eq_hN, iN_eq_hN, iN_eq_hN, iN_eq_hN, hH_leaf {(b, j), f}, hH_leaf {f}]
      linarith
    -- `iN(M0; {(b,j), f}) - iN(M0; {f}) = iN(x_b; {j})` by `iN_inTriple_leafSub`.
    have hM0_eq : iN s ν (inTriple T) (leafSub {(b, j), f}) ω -
        iN s ν (inTriple T) (leafSub {f}) ω =
        iN s (unif3 α l) (root3 T) (leafSub {j}) (child3 ω b) := by
      rw [iN_inTriple_leafSub hne T s {(b, j), f} ω, iN_inTriple_leafSub hne T s {f} ω,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ c : Fin 3,
          iN s (unif3 α l) (root3 T) (leafSub (restrictChildLeaves c {(b, j), f})) (child3 ω c) -
          iN s (unif3 α l) (root3 T) (leafSub (restrictChildLeaves c {f})) (child3 ω c) =
          if c = b then iN s (unif3 α l) (root3 T) (leafSub {j}) (child3 ω b) else 0 := by
        intro c
        by_cases hcb : c = b
        · subst hcb
          have hrestrictCh_eq : restrictChildLeaves c {(c, j), f} = {j} := by
            ext k
            simp only [restrictChildLeaves, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            have hm := mem_pair_leaf3 ((c, j) : Leaf3 (l + 1)) f ((c, k) : Leaf3 (l + 1))
            constructor
            · intro h
              rcases hm.mp h with hpair | heq_right
              · exact (Prod.mk.inj hpair).2
              · exact absurd (congrArg Prod.fst heq_right).symm hfb
            · rintro rfl; exact hm.mpr (Or.inl rfl)
          have hrestrictCh_eq' : restrictChildLeaves c {f} = ∅ := by
            ext k; simp only [restrictChildLeaves, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            intro h
            have h' : ((c, k) : Leaf3 (l + 1)) = f :=
              (Finset.mem_singleton (a := f) (b := ((c, k) : Leaf3 (l + 1)))).mp h
            exact hfb (congrArg Prod.fst h').symm
          have hz : iN s (unif3 α l) (root3 T) (leafSub (∅ : Finset (Leaf3 l))) (child3 ω c) =
              0 := by
            have hsc := scoreAt_empty hne s lam (root3 T) (child3 ω c)
            unfold scoreAt at hsc; simpa using hsc
          rw [hrestrictCh_eq, hrestrictCh_eq', hz, sub_zero, ite_eq_left rfl]
        · have heq : restrictChildLeaves c {(b, j), f} = restrictChildLeaves c {f} := by
            ext k
            simp only [restrictChildLeaves, Finset.mem_filter, Finset.mem_univ, true_and]
            have hm := mem_pair_leaf3 ((b, j) : Leaf3 (l + 1)) f ((c, k) : Leaf3 (l + 1))
            have hs' := Finset.mem_singleton (a := f) (b := ((c, k) : Leaf3 (l + 1)))
            constructor
            · intro h
              rcases hm.mp h with hpair | heq_right
              · exact absurd (Prod.mk.inj hpair).1 hcb
              · exact hs'.mpr heq_right
            · intro h; exact hm.mpr (Or.inr (hs'.mp h))
          rw [heq, sub_self, ite_eq_right hcb]
      simp_rw [hterm]; simp
    -- `iN(x_b; {j}) ≤ 2 - lam + 4^l * δ` because `|chosenMax b| = 2`.
    have hi_xb : iN s (unif3 α l) (root3 T) (leafSub {j}) (child3 ω b) ≤
        2 - lam + (4 : ℝ) ^ l * δ := by
      have hlog' := scoreAt_le_pMaxAt s lam (root3 T) {j} (child3 ω b)
      have hcard' := (chosenMax_spec hne T E_3 hs hlam3 hδ hcard l (child3 ω b)).2
      rw [hch] at hcard'
      have hiN_le : iN s (unif3 α l) (root3 T) (leafSub {j₁, j₂}) (child3 ω b) ≤ 2 := by
        have hle := iN_le_hN_fst s hs (unif3 α l) (unif3_pos hne l) (root3 T)
          (leafSub {j₁, j₂}) (child3 ω b)
        have hH : hN s (unif3 α l) (root3 T) (child3 ω b) ≤ 2 := by
          unfold hN surprisal
          rw [fibreMass_unif3_root3 hne T l, Real.log_inv, neg_neg, div_le_iff₀ hlog]
          have hlg := Real.log_le_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)) hcard
          rw [Real.log_pow] at hlg; push_cast at hlg; linarith
        exact hle.trans hH
      unfold scoreAt at hlog' hcard'
      rw [Finset.card_singleton] at hlog'
      rw [Finset.card_pair hj12] at hcard'
      push_cast at hlog' hcard'
      linarith
    have hi_f : 3 * lam - 2 - (5 * (4 : ℝ) ^ l + 1) * δ ≤
        iN s ν (fun u => outTriple T u a) (leafSub {f}) ω := by
      rw [pow_succ'] at hi_pair
      linarith [hi_pair, hi_sub, hM0_eq, hi_xb]
    have hcond :=
        hcond_from_iN a {f} (by simp) (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hfb)
    exact hvol_of_hN a (1 + 3 * (1 - lam) + (5 * (4 : ℝ) ^ l + 2) * δ) (by linarith)
  refine ⟨hsplit_half a₁ j₁ f₁ hf1b hcl1, hsplit_half a₂ j₂ f₂ hf2b hcl2, ?_⟩
  -- For `a₃`, `iN(u_{a₃}; A₃) ≥ 2 * lam - 4^(l+1) * δ`.
  have hsp3 := clippedMax_spec hne T hTeq E_3 hs hlam3 hδ hcard l a₃ ω
  have hp0 : 0 ≤ pMaxAt s lam (fun u => outTriple T u a₃) ω := pMaxAt_nonneg hne s lam _ ω
  have hi3 : 2 * lam - (4 : ℝ) ^ (l + 1) * δ ≤
      iN s ν (fun u => outTriple T u a₃) (leafSub A₃) ω := by
    have hcast := hsp3.2.1; rw [hcl3] at hcast
    unfold scoreAt at hcast; rw [hA3c] at hcast; push_cast at hcast; linarith
  have hcond3 := hcond_from_iN a₃ A₃ (by omega) hA3b
  exact hvol_of_hN a₃ (2 * (1 - lam) + ((4 : ℝ) ^ (l + 1) + 1) * δ) (by linarith)

private lemma sum_fin3_perm {G : Type*} [AddCommGroup G]
    {a₁ a₂ a₃ : Fin 3} (ha₁_ne : a₁ ≠ a₂) (ha₁_ne' : a₁ ≠ a₃) (hlastPair :
      a₂ ≠
      a₃) (f : Fin 3 → G) :
    ∑ i : Fin 3, f i = f a₁ + f a₂ + f a₃ := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;> simp_all [Fin.sum_univ_three] <;> abel

/-- Given a fixed split configuration event `E_cfg` of probability `≥ c₀`, averages over
`otherIn b`
and invokes `fibre_card_bound` three times to build `U₁, U₂` covering `≥ c₀ *
|rest|`. -/
lemma split_event_to_cover {G : Type*} [AddCommGroup G] [DecidableEq G]
    {rest E : Finset G} (hRne : rest.Nonempty)
    (T : Equiv.Perm (Fin 3 → ↥rest))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ↥rest), T (u ∘ σ) = (T u) ∘ σ)
    (hTerr : ∀ u : Fin 3 → ↥rest, (∑ i, (u i).val) - (∑ i, (T u i).val) ∈ E)
    (E_3 : Finset (Fin 3 → ↥rest)) {l : ℕ} {s lam δ c₀ γ₀ : ℝ}
    (hs : 1 < s) (hlam9 : 9 / 10 < lam) (hlam1 : lam ≤ 1) (hδ : 0 ≤ δ) (hc₀ : 0 < c₀)
    (hcard : (rest.card : ℝ) ≤ s ^ 2)
    (hγ_bound : 5 * (1 - lam) + (9 * (4 : ℝ) ^ l + 3) * δ ≤ γ₀)
    (b a₁ a₂ a₃ : Fin 3) (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (j₁ j₂ : Leaf3 l) (f₁ f₂ : Leaf3 (l + 1)) (A₃ : Finset (Leaf3 (l + 1)))
    (hj12 : j₁ ≠ j₂) (hf1b : f₁.1 ≠ b) (hf2b : f₂.1 ≠ b)
    (hA3c : A₃.card = 2) (hA3b : ∀ x ∈ A₃, x.1 ≠ b)
    (hmass : c₀ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Tree3 ↥rest (l + 1) =>
        ω ∈ goodEvent3Sym T E_3 l s δ ∧
        loss3 T s lam ω < 1 / 10 ∧
        chosenMax T E_3 s lam δ l (child3 ω b) = {j₁, j₂} ∧
        clippedMax T E_3 s lam δ l a₁ ω = {(b, j₁), f₁} ∧
        clippedMax T E_3 s lam δ l a₂ ω = {(b, j₂), f₂} ∧
        clippedMax T E_3 s lam δ l a₃ ω = A₃), unif3 ↥rest (l + 1) ω) :
    ∃ U₁ U₂ : Finset G,
      (U₁.card : ℝ) ≤ s ^ (1 + γ₀) ∧
      (U₂.card : ℝ) ≤ s ^ (1 + γ₀) ∧
      c₀ * (rest.card : ℝ) ≤ ((rest ∩ (U₁ + U₂ + E)).card : ℝ) := by
  classical
  have hne : Nonempty ↥rest := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
  have hcard' : (Fintype.card ↥rest : ℝ) ≤ s ^ 2 := by simpa [Fintype.card_coe] using hcard
  have hlog : 0 < Real.log s := Real.log_pos hs
  have hs0 : 0 < s := by linarith
  let ν := unif3 ↥rest (l + 1)
  have hν_pos := unif3_pos hne (l + 1)
  have hν_nn : ∀ ω, 0 ≤ ν ω := fun ω => (hν_pos ω).le
  let otherIn (u : Tree3 ↥rest (l + 1)) : {i : Fin 3 // i ≠ b} → ↥rest :=
    fun i => inTriple T u i.val
  let E_cfg := Finset.univ.filter fun ω : Tree3 ↥rest (l + 1) =>
    ω ∈ goodEvent3Sym T E_3 l s δ ∧
    loss3 T s lam ω < 1 / 10 ∧
    chosenMax T E_3 s lam δ l (child3 ω b) = {j₁, j₂} ∧
    clippedMax T E_3 s lam δ l a₁ ω = {(b, j₁), f₁} ∧
    clippedMax T E_3 s lam δ l a₂ ω = {(b, j₂), f₂} ∧
    clippedMax T E_3 s lam δ l a₃ ω = A₃
  -- Average over `y : {i : Fin 3 // i ≠ b} → ↥rest` to pick `y*` with `Pr(E_cfg | otherIn =
  -- y*) ≥ c₀`.
  have hex_y : ∃ y₀ : {i : Fin 3 // i ≠ b} → ↥rest,
      c₀ * (∑ ω ∈ Finset.univ.filter (fun u => otherIn u = y₀), ν ω) ≤
        ∑ ω ∈ E_cfg.filter (fun u => otherIn u = y₀), ν ω := by
    by_contra hall; push Not at hall
    have hlt : ∑ y : {i : Fin 3 // i ≠ b} → ↥rest,
          ∑ ω ∈ E_cfg.filter (fun u => otherIn u = y), ν ω <
        ∑ y : {i : Fin 3 // i ≠ b} → ↥rest,
          c₀ * ∑ ω ∈ Finset.univ.filter (fun u => otherIn u = y), ν ω := by
      have hne_y : (Finset.univ : Finset ({i : Fin 3 // i ≠ b} → ↥rest)).Nonempty :=
        ⟨fun _ => ⟨hRne.choose, hRne.choose_spec⟩, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum_of_nonempty hne_y fun y _ => hall y
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _),
      ← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _),
      unif3_sum hne (l + 1), mul_one] at hlt
    linarith
  obtain ⟨y₀, hy₀⟩ := hex_y
  -- `otherIn` has exact uniform marginal `|rest| ^ (-2) > 0`.
  have hother : ∃ b₁ b₂ : Fin 3, b₁ ≠ b ∧ b₂ ≠ b ∧ b₁ ≠ b₂ ∧
      ∀ c : Fin 3, c = b ∨ c = b₁ ∨ c = b₂ := by
    fin_cases b
    · exact ⟨1, 2, by decide, by decide, by decide, fun c => by fin_cases c <;> simp⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun c => by fin_cases c <;> simp⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun c => by fin_cases c <;> simp⟩
  obtain ⟨b₁, b₂, hb1, hb2, hb12, hcov3⟩ := hother
  have hy₀_pos : 0 < ∑ ω ∈ Finset.univ.filter (fun u => otherIn u = y₀), ν ω := by
    let t0 : Tree3 ↥rest l :=
        (rootNegEquiv T l).symm (y₀ ⟨b₁, hb1⟩, fun _ => y₀ ⟨b₁, hb1⟩)
    let t1 : Tree3 ↥rest l :=
        (rootNegEquiv T l).symm (y₀ ⟨b₁, hb1⟩, fun _ => y₀ ⟨b₁, hb1⟩)
    let t2 : Tree3 ↥rest l :=
        (rootNegEquiv T l).symm (y₀ ⟨b₂, hb2⟩, fun _ => y₀ ⟨b₂, hb2⟩)
    let ω₀ : Tree3 ↥rest (l + 1) := (nodeEquiv l).symm fun c =>
      if c = b then t0 else if c = b₁ then t1 else t2
    have hω₀ : otherIn ω₀ = y₀ := by
      funext ⟨c, hc⟩
      have hch : child3 ω₀ c = if c = b then t0 else if c = b₁ then t1 else t2 :=
        congrFun ((nodeEquiv l).apply_symm_apply
          (fun c => if c = b then t0 else if c = b₁ then t1 else t2)) c
      change root3 T (child3 ω₀ c) = y₀ ⟨c, hc⟩
      rw [hch]
      rcases hcov3 c with rfl | rfl | rfl
      · exact absurd rfl hc
      · simp only [hb1, ↓reduceIte, t1]
        exact congrArg Prod.fst ((rootNegEquiv T l).apply_symm_apply _)
      · simp only [hb2, hb12.symm, ↓reduceIte, t2]
        exact congrArg Prod.fst ((rootNegEquiv T l).apply_symm_apply _)
    exact Finset.sum_pos' (fun _ _ =>
      hν_nn _) ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₀⟩,
      hν_pos ω₀⟩
  let B₁ := (1 + 3 * (1 - lam) + (5 * (4 : ℝ) ^ l + 2) * δ) * Real.log s
  let B₃ := (2 * (1 - lam) + ((4 : ℝ) ^ (l + 1) + 1) * δ) * Real.log s
  let E_y := E_cfg.filter fun ω => otherIn ω = y₀
  let U₁ : Finset G := E_y.image fun ω => (outTriple T ω a₁).val
  let U₂' : Finset G := E_y.image fun ω => (outTriple T ω a₂).val
  let U₃' : Finset G := E_y.image fun ω => (outTriple T ω a₃).val
  let shift : G := (y₀ ⟨b₁, hb1⟩).val + (y₀ ⟨b₂, hb2⟩).val
  let U₂ : Finset G := (U₂' + U₃').image fun z => z - shift
  -- Cardinality bounds via `fibre_card_bound`.
  have hfib_card : ∀ (a : Fin 3) (B : ℝ),
      (∀ ω ∈ E_y, Real.exp (-B) * fibreMass ν otherIn ω ≤
        fibreMass ν (fun u => (outTriple T u a, otherIn u)) ω) →
      ((E_y.image fun ω => (outTriple T ω a).val).card : ℝ) ≤ Real.exp B := by
    intro a B hB
    have hsub : E_y ⊆ Finset.univ.filter fun ω =>
        otherIn ω = y₀ ∧ Real.exp (-B) * fibreMass ν otherIn ω ≤
          fibreMass ν (fun u => ((outTriple T u a).val, otherIn u)) ω := by
      intro ω hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2, ?_⟩
      have hvol_eq : fibreMass ν (fun u => ((outTriple T u a).val, otherIn u)) ω =
          fibreMass ν (fun u => (outTriple T u a, otherIn u)) ω := by
        unfold fibreMass; congr 1; ext u; simp only [mem_fibreAt, Prod.mk.injEq, Subtype.ext_iff]
      rw [hvol_eq]; exact hB ω hω
    exact (by exact_mod_cast Finset.card_le_card (Finset.image_subset_image hsub) :
      ((E_y.image fun ω => (outTriple T ω a).val).card : ℝ) ≤ _).trans
      (fibre_card_bound ν hν_nn (fun u => (outTriple T u a).val) otherIn y₀ B hy₀_pos)
  have hbounds : ∀ ω ∈ E_y,
      Real.exp (-B₁) * fibreMass ν otherIn ω ≤
        fibreMass ν (fun u => (outTriple T u a₁, otherIn u)) ω ∧
      Real.exp (-B₁) * fibreMass ν otherIn ω ≤
        fibreMass ν (fun u => (outTriple T u a₂, otherIn u)) ω ∧
      Real.exp (-B₃) * fibreMass ν otherIn ω ≤
        fibreMass ν (fun u => (outTriple T u a₃, otherIn u)) ω := by
    intro ω hω
    obtain ⟨hgood, _, hch, hcl1, hcl2, hcl3⟩ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
    exact split_cond_vol_bounds hne T hTeq E_3 hs hlam9 hδ hcard' b a₁ a₂ a₃ j₁ j₂ f₁
      f₂ A₃
      hj12 hf1b hf2b hA3c hA3b ω hgood hch hcl1 hcl2 hcl3
  have hU1_card : (U₁.card : ℝ) ≤ Real.exp B₁ := hfib_card a₁ B₁ fun ω hω =>
      (hbounds ω hω).1
  have hU2'_card : (U₂'.card : ℝ) ≤ Real.exp B₁ := hfib_card a₂ B₁ fun ω hω =>
      (hbounds ω hω).2.1
  have hU3'_card : (U₃'.card : ℝ) ≤ Real.exp B₃ := hfib_card a₃ B₃ fun ω hω =>
      (hbounds ω hω).2.2
  have hU1_s : (U₁.card : ℝ) ≤ s ^ (1 + γ₀) := by
    refine hU1_card.trans ?_
    rw [Real.rpow_def_of_pos hs0, mul_comm (Real.log s)]
    dsimp only [B₁]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hlog.le)
    have hl_nn : (0 : ℝ) ≤ (4 : ℝ) ^ l := by positivity
    have h1lam : 0 ≤ 1 - lam := by linarith only [hlam1]
    nlinarith only [hγ_bound, hl_nn, hδ, h1lam]
  have hU2_s : (U₂.card : ℝ) ≤ s ^ (1 + γ₀) := by
    have hc1 : U₂.card ≤ U₂'.card * U₃'.card :=
      Finset.card_image_le.trans Finset.card_add_le
    have hc1R : (U₂.card : ℝ) ≤ (U₂'.card : ℝ) * (U₃'.card : ℝ) := by
        exact_mod_cast hc1
    calc (U₂.card : ℝ) ≤ (U₂'.card : ℝ) * (U₃'.card : ℝ) := hc1R
      _ ≤ Real.exp B₁ * Real.exp B₃ :=
          mul_le_mul hU2'_card hU3'_card (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (B₁ + B₃) := (Real.exp_add B₁ B₃).symm
      _ ≤ s ^ (1 + γ₀) := by
          rw [Real.rpow_def_of_pos hs0, mul_comm (Real.log s)]
          refine Real.exp_le_exp.mpr ?_
          dsimp only [B₁, B₃]
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hlog.le
          rw [pow_succ']; linarith
  -- Every `ω ∈ E_y` puts `(inTriple T ω b).val ∈ rest ∩ (U₁ + U₂ + E)`.
  let Hit : Finset G := E_y.image fun ω => (inTriple T ω b).val
  have hHit_sub : Hit ⊆ rest ∩ (U₁ + U₂ + E) := by
    intro x hx
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_inter.mpr ⟨(inTriple T ω b).prop, ?_⟩
    have hy_eq : otherIn ω = y₀ := (Finset.mem_filter.mp hω).2
    have hsum_in : ∑ i : Fin 3, (inTriple T ω i).val =
        (inTriple T ω b).val + shift := by
      rw [sum_fin3_perm hb1.symm hb2.symm hb12 (fun i => (inTriple T ω i).val)]
      have hcb1 : inTriple T ω b₁ = y₀ ⟨b₁, hb1⟩ := congrFun hy_eq ⟨b₁, hb1⟩
      have hcb2 : inTriple T ω b₂ = y₀ ⟨b₂, hb2⟩ := congrFun hy_eq ⟨b₂, hb2⟩
      rw [hcb1, hcb2]; dsimp only [shift]; abel
    have hsum_out : ∑ i : Fin 3, (outTriple T ω i).val =
        (outTriple T ω a₁).val + (outTriple T ω a₂).val + (outTriple T ω a₃).val :=
      sum_fin3_perm ha12 ha13 ha23 (fun i => (outTriple T ω i).val)
    have herr := hTerr (inTriple T ω)
    change (∑ i, (inTriple T ω i).val) - (∑ i, (outTriple T ω i).val) ∈ E at herr
    rw [hsum_in, hsum_out] at herr
    have hu1 : (outTriple T ω a₁).val ∈ U₁ := Finset.mem_image_of_mem _ hω
    have hu2 : (outTriple T ω a₂).val + (outTriple T ω a₃).val - shift ∈ U₂ :=
      Finset.mem_image.mpr ⟨(outTriple T ω a₂).val + (outTriple T ω a₃).val,
        Finset.add_mem_add (Finset.mem_image_of_mem _ hω) (Finset.mem_image_of_mem _ hω), rfl⟩
    refine Finset.mem_add.mpr ⟨(outTriple T ω a₁).val +
        ((outTriple T ω a₂).val + (outTriple T ω a₃).val - shift),
      Finset.add_mem_add hu1 hu2,
      ((inTriple T ω b).val + shift) -
        ((outTriple T ω a₁).val + (outTriple T ω a₂).val + (outTriple T ω a₃).val),
      herr, by abel⟩
  -- Lower bound `|Hit| ≥ c₀ * |rest|` using exact uniformity of `(inTriple T · b, otherIn)`.
  have hHit_card : c₀ * (rest.card : ℝ) ≤ (Hit.card : ℝ) := by
    -- Compute `∑_{otherIn = y₀} ν = |rest| ^ (-2)` and `∑_{inTriple b = x, otherIn = y₀}
    -- ν = |rest| ^ (-3)`.
    have hvol_full (ω₀ : Tree3 ↥rest (l + 1)) :
        fibreMass ν (fun u => (inTriple T u b, otherIn u)) ω₀ =
          ((rest.card : ℝ)⁻¹) ^ 3 := by
      have hbox : fibreAt (fun u => (inTriple T u b, otherIn u)) ω₀ =
          fibreAt (outTriple T) ω₀ := by
        ext u; simp only [mem_fibreAt, Prod.mk.injEq, funext_iff, otherIn, outTriple,
          Equiv.apply_eq_iff_eq]
        constructor
        · rintro ⟨hb, ho⟩ c
          by_cases hcb : c = b
          · subst hcb; exact hb
          · exact ho ⟨c, hcb⟩
        · intro h; exact ⟨h b, fun ⟨c, _⟩ => h c⟩
      change fibreMass ν (fun u => (inTriple T u b, otherIn u)) ω₀ = _
      have hw : fibreMass ν (fun u => (inTriple T u b, otherIn u)) ω₀ =
          fibreMass ν (outTriple T) ω₀ := by
        unfold fibreMass; rw [hbox]
      rw [hw, fibreMass_unif3_outTriple hne T ω₀, Fintype.card_coe]
    have hvol_y₀ : ∑ ω ∈ Finset.univ.filter (fun u => otherIn u = y₀), ν ω =
        ((rest.card : ℝ)⁻¹) ^ 2 := by
      have hmaps : ∀ ω ∈ Finset.univ.filter (fun u => otherIn u = y₀),
          inTriple T ω b ∈ (Finset.univ : Finset ↥rest) := fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ x : ↥rest,
          ∑ ω ∈ (Finset.univ.filter fun u => otherIn u = y₀).filter (fun u =>
            inTriple T u b = x),
            ν ω = ((rest.card : ℝ)⁻¹) ^ 3 := by
        intro x
        let t0 : Tree3 ↥rest l := (rootNegEquiv T l).symm (x, fun _ => x)
        let t1 : Tree3 ↥rest l := (rootNegEquiv T l).symm (y₀ ⟨b₁, hb1⟩, fun _ => x)
        let t2 : Tree3 ↥rest l := (rootNegEquiv T l).symm (y₀ ⟨b₂, hb2⟩, fun _ => x)
        let ω₀ : Tree3 ↥rest (l + 1) := (nodeEquiv l).symm fun c =>
          if c = b then t0 else if c = b₁ then t1 else t2
        have hω₀_b : inTriple T ω₀ b = x := by
          have hch : child3 ω₀ b = t0 := by
            have h := congrFun ((nodeEquiv l).apply_symm_apply
              (fun c => if c = b then t0 else if c = b₁ then t1 else t2)) b
            rw [ite_eq_left rfl] at h; exact h
          change root3 T (child3 ω₀ b) = x
          rw [hch]; exact congrArg Prod.fst ((rootNegEquiv T l).apply_symm_apply _)
        have hω₀_o : otherIn ω₀ = y₀ := by
          funext ⟨c, hc⟩
          have hch : child3 ω₀ c = if c = b then t0 else if c = b₁ then t1 else t2 :=
            congrFun ((nodeEquiv l).apply_symm_apply
              (fun c => if c = b then t0 else if c = b₁ then t1 else t2)) c
          change root3 T (child3 ω₀ c) = y₀ ⟨c, hc⟩
          rw [hch]
          rcases hcov3 c with rfl | rfl | rfl
          · exact absurd rfl hc
          · simp only [hb1, ↓reduceIte, t1]
            exact congrArg Prod.fst ((rootNegEquiv T l).apply_symm_apply _)
          · simp only [hb2, hb12.symm, ↓reduceIte, t2]
            exact congrArg Prod.fst ((rootNegEquiv T l).apply_symm_apply _)
        have hbox : (Finset.univ.filter fun u => otherIn u = y₀).filter
            (fun u => inTriple T u b = x) =
              fibreAt (fun u => (inTriple T u b, otherIn u)) ω₀ := by
          ext u; simp [mem_fibreAt, hω₀_b, hω₀_o, and_comm]
        rw [hbox]; exact hvol_full ω₀
      rw [Finset.sum_congr rfl fun x _ => hfib x, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul]
      have hR0 : (rest.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hRne).ne'
      field_simp
    have hEy_le : ∑ ω ∈ E_y, ν ω ≤ (Hit.card : ℝ) * ((rest.card : ℝ)⁻¹) ^ 3 := by
      have hmaps : ∀ ω ∈ E_y, (inTriple T ω b).val ∈ Hit :=
        fun ω hω => Finset.mem_image_of_mem _ hω
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ x ∈ Hit,
          ∑ ω ∈ E_y.filter (fun u => (inTriple T u b).val = x), ν ω ≤
            ((rest.card : ℝ)⁻¹) ^ 3 := by
        intro x hx
        obtain ⟨ω₀, hω₀, rfl⟩ := Finset.mem_image.mp hx
        have hsub : E_y.filter (fun u => (inTriple T u b).val = (inTriple T ω₀ b).val) ⊆
            fibreAt (fun u => (inTriple T u b, otherIn u)) ω₀ := by
          intro u hu
          obtain ⟨huEy, hub⟩ := Finset.mem_filter.mp hu
          exact (mem_fibreAt _ _ _).mpr (Prod.ext (Subtype.ext hub)
            ((Finset.mem_filter.mp huEy).2.trans (Finset.mem_filter.mp hω₀).2.symm))
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hν_nn _).trans_eq
          (hvol_full ω₀)
      calc ∑ x ∈ Hit, ∑ ω ∈ E_y.filter (fun u => (inTriple T u b).val = x), ν ω
          ≤ ∑ _x ∈ Hit, ((rest.card : ℝ)⁻¹) ^ 3 := Finset.sum_le_sum hfib
        _ = (Hit.card : ℝ) * ((rest.card : ℝ)⁻¹) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
    rw [hvol_y₀] at hy₀
    have hcomb : c₀ * ((rest.card : ℝ)⁻¹) ^ 2 ≤
        (Hit.card : ℝ) * ((rest.card : ℝ)⁻¹) ^ 3 :=
      hy₀.trans hEy_le
    have hmul := mul_le_mul_of_nonneg_right hcomb (pow_pos hRpos 3).le
    have hL : c₀ * ((rest.card : ℝ)⁻¹) ^ 2 * (rest.card : ℝ) ^ 3 =
        c₀ * (rest.card : ℝ) := by
      field_simp
    have hR : (Hit.card : ℝ) * ((rest.card : ℝ)⁻¹) ^ 3 * (rest.card : ℝ) ^ 3 =
        (Hit.card : ℝ) := by
      field_simp
    linarith
  exact ⟨U₁, U₂, hU1_s, hU2_s,
    hHit_card.trans (by exact_mod_cast Finset.card_le_card hHit_sub)⟩

end ConditionalSurprisalAndCover

section RadixEstimate

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Universal tree horizon `L₃ = 10²⁰` (independent of `γ₀` and `s`). -/
def l3Horizon : ℕ := 10 ^ 20

/-- Universal split-cover density constant `c_I > 0` (independent of `γ₀` and `s`). -/
noncomputable def cIConst : ℝ := (7 / 10 : ℝ) / (18 * (3 : ℝ) ^ (6 * l3Horizon))

/-- Verify the cancellation probability bound `≤ ρ_min` for every `m < L` from the
packing-halted budgets in `three_ary_split_cover_core`. -/
private lemma three_ary_cancel_from_pack
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (L : ℕ) {γ₀ s lam δ ρ_min C_big E_cut : ℝ}
    (hγ0 : 0 < γ₀) (hγ1 : γ₀ < 1 / 100) (hs1 : 1 < s)
    (hlam_def : lam = 1 - γ₀ / 10) (hlam9 : 9 / 10 < lam)
    (hδ_pos : 0 < δ) (hρ_def : ρ_min = 10 ^ (-16 : ℤ) / (9 * (3 : ℝ) ^ (2 * L)))
    (hρ_pos : 0 < ρ_min)
    (hC_def : C_big = 64 * (3 : ℝ) ^ (4 * 3 ^ L) * max 1 (512 / ρ_min ^ 3) *
      (3 + 32 * ((4 * 3 ^ L : ℕ) : ℝ)) + 100)
    (hlogs_ge : E_cut ≤ Real.log s)
    (hE_C : Real.log (2 * C_big * (400 / γ₀)) / (γ₀ / 400) ≤ E_cut)
    (hE_3L : Real.log (4 * (3 : ℝ) ^ L + 10) / 10 ≤ E_cut)
    (hE_10 : 10 ≤ E_cut)
    (h4Lδ_γ : (4 : ℝ) ^ (L + 2) * δ ≤ γ₀ / 100)
    (hδ_small_L : 15 * (4 : ℝ) ^ L * δ < 1 / 10)
    {rest R_0 F_0 F_E : Finset G} {r_0 r_E M_mark M_rad : ℕ} {θ_stop : ℝ}
    (hRne : rest.Nonempty) (hRsub : rest ⊆ R_0) (hr0_pos : 1 ≤ r_0)
    (hr0E : r_0 ≤ r_E)
    (hR_le : (rest.card : ℝ) ≤ s ^ 2)
    (hR_rel : (10 ^ (-4 : ℤ) : ℝ) * (R_0.card : ℝ) ≤ (rest.card : ℝ))
    (hpack : PackingHalted R_0 F_0 r_0 M_mark M_rad θ_stop)
    (hF_bud : ((F_E \ F_0).card : ℝ) ≤ (1 / 10 : ℝ) * (M_mark : ℝ))
    (hM_big : s ^ (1 - γ₀ / 200) ≤ (M_mark : ℝ))
    (hr_big : s ^ (105 : ℝ) * (r_E : ℝ) ≤ ((M_rad * r_0 : ℕ) : ℝ))
    (hθ_small : θ_stop ≤ (1 / 2 : ℝ) * (10 ^ (-25 : ℤ) : ℝ) / (3 : ℝ) ^ (2 * L))
    (T : Equiv.Perm (Fin 3 → ↥rest))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ↥rest), T (u ∘ σ) = (T u) ∘ σ)
    (hTerr : ∀ u : Fin 3 → ↥rest,
      (∑ i, (u i).val) - (∑ i, (T u i).val) ∈ ballOn F_E r_E)
    (E_3 : Finset (Fin 3 → ↥rest))
    (m : ℕ) (hmL : m < L) (a b : Fin 3) (S_b : Finset (Leaf3 m)) :
    ∑ ω ∈ cancelEvent T E_3 s lam δ m a b S_b, unif3 ↥rest (m + 1) ω ≤ ρ_min := by
  have hs0 : 0 < s := by linarith only [hs1]
  have h10_logs : 10 ≤ Real.log s := hE_10.trans hlogs_ge
  have hs2 : 2 ≤ s := by linarith only [h10_logs, Real.log_le_sub_one_of_pos hs0]
  let K : ℕ := Nat.ceil (s ^ (1 - γ₀ / 100))
  have hK1 : 1 ≤ K := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hs0 _)
  have hK_ge : s ^ (1 - γ₀ / 100) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * s ^ (1 - γ₀ / 100) := by
    have hs_one : (1 : ℝ) ≤ s ^ (1 - γ₀ / 100) :=
        Real.one_le_rpow hs1.le (by linarith only [hγ1])
    have hright := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs0 (1 - γ₀ / 100)).le
    dsimp only [K]; linarith only [hs_one, hright]
  have hlogR_le : Real.log (2 * (rest.card : ℝ)) / Real.log 2 ≤ 8 * Real.log s := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h; exact h
    have h2R : 2 * (rest.card : ℝ) ≤ s ^ 2 * s := by nlinarith only [hs2, hR_le, sq_nonneg s]
    have hRpos : (0 : ℝ) < 2 * (rest.card : ℝ) := by
      have := Finset.card_pos.mpr hRne; positivity
    have hlg := Real.log_le_log hRpos h2R
    rw [Real.log_mul (pow_ne_zero 2 hs0.ne') hs0.ne', Real.log_pow] at hlg
    push_cast at hlg
    rw [div_le_iff₀ (by linarith only [hlog2])]
    nlinarith only [hlg, hlog2, h10_logs]
  let r_max : ℕ := 4 * 3 ^ L
  let r_slot : ℕ := 4 * 3 ^ (m + 1)
  have hB_bud : 64 * (3 : ℝ) ^ r_slot * max 1 (512 / ρ_min ^ 3) *
      (3 + 2 * (K : ℝ) * (r_slot : ℝ) * Real.log (2 * (rest.card : ℝ)) / Real.log 2) ≤
      (1 / 2 : ℝ) * s ^ (1 - γ₀ / 200) := by
    have hr_le : r_slot ≤ r_max :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hmL)
    have h3le : (3 : ℝ) ^ r_slot ≤ (3 : ℝ) ^ r_max := pow_le_pow_right₀ (by norm_num) hr_le
    have hr_leR : (r_slot : ℝ) ≤ (r_max : ℝ) := by exact_mod_cast hr_le
    have hsK_ge1 : 1 ≤ s ^ (1 - γ₀ / 100) := Real.one_le_rpow hs1.le (by linarith only [hγ1])
    have hbrack : 3 + 2 * (K : ℝ) * (r_slot : ℝ) * Real.log (2 * (rest.card : ℝ)) /
        Real.log 2 ≤
        (3 + 32 * (r_max : ℝ)) * s ^ (1 - γ₀ / 100) * Real.log s := by
      have hs_one : 2 * (K : ℝ) * (r_slot : ℝ) *
          (Real.log (2 * (rest.card : ℝ)) / Real.log 2) ≤
          2 * (2 * s ^ (1 - γ₀ / 100)) * (r_max : ℝ) * (8 * Real.log s) := by
        have ha : 2 * (K : ℝ) * (r_slot : ℝ) ≤
            2 * (2 * s ^ (1 - γ₀ / 100)) * (r_max : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hr_leR
            (Nat.cast_nonneg _) (by positivity)
        have hlogR_nn : 0 ≤ Real.log (2 * (rest.card : ℝ)) / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by
            have : (1 : ℝ) ≤ (rest.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hRne
            linarith)) (Real.log_pos (by norm_num)).le
        exact mul_le_mul ha hlogR_le hlogR_nn (by positivity)
      rw [mul_div_assoc]
      have h3le' : (3 : ℝ) ≤ 3 * s ^ (1 - γ₀ / 100) * Real.log s := by
        nlinarith only [hsK_ge1, h10_logs]
      linarith only [hs_one, h3le']
    have hpre : 64 * (3 : ℝ) ^ r_slot * max 1 (512 / ρ_min ^ 3) *
        (3 + 2 * (K : ℝ) * (r_slot : ℝ) * Real.log (2 * (rest.card : ℝ)) / Real.log 2) ≤
        C_big * s ^ (1 - γ₀ / 100) * Real.log s := by
      have hmax_nn : (0 : ℝ) ≤ max 1 (512 / ρ_min ^ 3) :=
          le_trans zero_le_one (le_max_left _ _)
      have hmul' := mul_le_mul_of_nonneg_left hbrack
        (show 0 ≤ 64 * (3 : ℝ) ^ r_slot * max 1 (512 / ρ_min ^ 3) by positivity)
      have hright : 64 * (3 : ℝ) ^ r_slot * max 1 (512 / ρ_min ^ 3) * (3 +
        32 * (r_max : ℝ)) ≤
          C_big := by
        rw [hC_def]
        have h3m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3le (by norm_num : (0 : ℝ) ≤ 64)) hmax_nn
        have h4m :=
            mul_le_mul_of_nonneg_right h3m (show 0 ≤ (3 + 32 * (r_max : ℝ)) by positivity)
        linarith only [h4m]
      calc _ ≤ 64 * (3 : ℝ) ^ r_slot * max 1 (512 / ρ_min ^ 3) *
            ((3 + 32 * (r_max : ℝ)) * s ^ (1 - γ₀ / 100) * Real.log s) := hmul'
        _ = (64 * (3 : ℝ) ^ r_slot * max 1 (512 / ρ_min ^ 3) * (3 + 32 * (r_max : ℝ))) *
            (s ^ (1 - γ₀ / 100) * Real.log s) := by ring
        _ ≤ C_big * (s ^ (1 - γ₀ / 100) * Real.log s) :=
            mul_le_mul_of_nonneg_right hright (by positivity)
        _ = C_big * s ^ (1 - γ₀ / 100) * Real.log s := by ring
    refine hpre.trans ?_
    have hCpos_b : 0 < C_big := by rw [hC_def]; positivity
    have hlogs_rpow : Real.log s ≤ (400 / γ₀) * s ^ (γ₀ / 400) := by
      have ht := Real.add_one_le_exp ((γ₀ / 400) * Real.log s)
      have hγ₀_le : (γ₀ / 400) * Real.log s ≤ s ^ (γ₀ / 400) := by
        rw [Real.rpow_def_of_pos hs0, mul_comm (Real.log s)]; linarith only [ht]
      have hmul := mul_le_mul_of_nonneg_left hγ₀_le (show 0 ≤ 400 / γ₀ by positivity)
      have hsimp : (400 / γ₀) * ((γ₀ / 400) * Real.log s) = Real.log s := by field_simp
      linarith only [hmul, hsimp]
    have hC_rpow : 2 * C_big * (400 / γ₀) ≤ s ^ (γ₀ / 400) := by
      have hmul : Real.log (2 * C_big * (400 / γ₀)) ≤ (γ₀ / 400) * Real.log s := by
        have h :=
            (div_le_iff₀ (show (0 : ℝ) < γ₀ / 400 by positivity)).mp (hE_C.trans hlogs_ge)
        linarith only [h]
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (by positivity), mul_comm (γ₀ / 400),
        ← Real.rpow_def_of_pos hs0] at hexp
      exact hexp
    have hcomb : C_big * Real.log s ≤ (1 / 2 : ℝ) * s ^ (γ₀ / 200) := by
      calc C_big * Real.log s
          ≤ C_big * ((400 / γ₀) * s ^ (γ₀ / 400)) :=
            mul_le_mul_of_nonneg_left hlogs_rpow hCpos_b.le
        _ = (1 / 2 : ℝ) * ((2 * C_big * (400 / γ₀)) * s ^ (γ₀ / 400)) := by ring
        _ ≤ (1 / 2 : ℝ) * (s ^ (γ₀ / 400) * s ^ (γ₀ / 400)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hC_rpow (Real.rpow_pos_of_pos hs0 _).le) (by norm_num)
        _ = (1 / 2 : ℝ) * s ^ (γ₀ / 200) := by rw [← Real.rpow_add hs0]; congr 2; ring
    calc C_big * s ^ (1 - γ₀ / 100) * Real.log s
        = (C_big * Real.log s) * s ^ (1 - γ₀ / 100) := by ring
      _ ≤ ((1 / 2 : ℝ) * s ^ (γ₀ / 200)) * s ^ (1 - γ₀ / 100) :=
          mul_le_mul_of_nonneg_right hcomb (Real.rpow_pos_of_pos hs0 _).le
      _ = (1 / 2 : ℝ) * s ^ (1 - γ₀ / 200) := by
          rw [mul_assoc, ← Real.rpow_add hs0]; congr 2; ring
  have h4m : (4 : ℝ) ^ (m + 1) * δ ≤ (4 : ℝ) ^ (L + 2) * δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hδ_pos.le
  have hK_leaf : s ^ (lam + (4 : ℝ) ^ (m + 1) * δ) ≤ (K : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hs1.le
      (by linarith only [hlam_def, h4m, h4Lδ_γ, hγ0])).trans
      hK_ge
  have hK_neg : s ^ (1 / 10 + 4 * (4 : ℝ) ^ (m + 1) * δ + 3 * δ) ≤ (K : ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_le hs1.le ?_).trans hK_ge
    have hδle : δ ≤ (4 : ℝ) ^ (L + 2) * δ := by
      have hL_one : (1 : ℝ) ≤ (4 : ℝ) ^ (L + 2) := one_le_pow₀ (by norm_num)
      nlinarith only [hL_one, hδ_pos]
    linarith only [h4m, h4Lδ_γ, hδle, hγ1]
  have hK_lam : s ^ lam ≤ (K : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hlam_def, hγ0])).trans hK_ge
  have hδ_m : 15 * (4 : ℝ) ^ m * δ < 1 / 10 := by
    have h4le : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hmL.le
    nlinarith only [h4le, hδ_pos, hδ_small_L]
  have hmark_bud : let r_slot : ℕ := 4 * 3 ^ (m + 1)
      ((F_E \ F_0).card : ℝ) + 64 * (3 : ℝ) ^ r_slot * max 1 (512 / ρ_min ^ 3) *
        (3 + 2 * (K : ℝ) * (r_slot : ℝ) * Real.log (2 * (rest.card : ℝ)) / Real.log 2) ≤
        (M_mark : ℝ) := by
    dsimp only; linarith only [hB_bud, hF_bud, hM_big]
  have hrad_bud : let r_slot : ℕ := 4 * 3 ^ (m + 1)
      64 * (3 : ℝ) ^ r_slot * max 1 (512 / ρ_min ^ 3) *
        (3 + 2 * (K : ℝ) * (r_slot : ℝ) * Real.log (2 * (rest.card : ℝ)) / Real.log 2) +
        ((4 * 3 ^ (m + 1) * rest.card ^ 2 * r_E : ℕ) : ℝ) ≤ ((M_rad * r_0 : ℕ) : ℝ) := by
    dsimp only
    have h1r : (1 : ℝ) ≤ (r_E : ℝ) := by exact_mod_cast hr0_pos.trans hr0E
    have h3m_le : (4 : ℝ) * (3 : ℝ) ^ (m + 1) ≤ s ^ (10 : ℝ) := by
      have hm_le : (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hmL
      have hmul10 : Real.log (4 * (3 : ℝ) ^ L + 10) ≤ 10 * Real.log s := by
        linarith only [(div_le_iff₀ (by norm_num : (0 : ℝ) < 10)).mp (hE_3L.trans hlogs_ge)]
      have hexp := Real.exp_le_exp.mpr hmul10
      rw [Real.exp_log (by positivity), mul_comm (10 : ℝ), ← Real.rpow_def_of_pos hs0] at hexp
      linarith only [hm_le, hexp]
    have hR4 : (rest.card : ℝ) ^ 2 ≤ s ^ (4 : ℝ) := by
      calc (rest.card : ℝ) ^ 2 ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2
        _ = s ^ (4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    have hterm2 : ((4 * 3 ^ (m + 1) * rest.card ^ 2 * r_E : ℕ) : ℝ) ≤
        s ^ (14 : ℝ) * (r_E : ℝ) := by
      push_cast
      calc 4 * (3 : ℝ) ^ (m + 1) * (rest.card : ℝ) ^ 2 * (r_E : ℝ)
          ≤ (s ^ (10 : ℝ) * s ^ (4 : ℝ)) * (r_E : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h3m_le hR4 (sq_nonneg _) (Real.rpow_pos_of_pos hs0 _).le)
              (Nat.cast_nonneg _)
        _ = s ^ (14 : ℝ) * (r_E : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    have hterm1 : (1 / 2 : ℝ) * s ^ (1 - γ₀ / 200) ≤
        (1 / 2 : ℝ) * s ^ (14 : ℝ) * (r_E : ℝ) := by
      have hs_le : s ^ (1 - γ₀ / 200) ≤ s ^ (14 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hγ0])
      nlinarith only [hs_le, h1r, Real.rpow_pos_of_pos hs0 (14 : ℝ)]
    have h2s14 : (2 : ℝ) * s ^ (14 : ℝ) ≤ s ^ (105 : ℝ) := by
      have hright : (2 : ℝ) ≤ s ^ (91 : ℝ) := by
        calc (2 : ℝ) ≤ s := hs2
          _ = s ^ (1 : ℝ) := (Real.rpow_one s).symm
          _ ≤ s ^ (91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      calc (2 : ℝ) * s ^ (14 : ℝ) ≤ s ^ (91 : ℝ) * s ^ (14 : ℝ) :=
            mul_le_mul_of_nonneg_right hright (Real.rpow_pos_of_pos hs0 _).le
        _ = s ^ (105 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    have hmul_r : (2 : ℝ) * s ^ (14 : ℝ) * (r_E : ℝ) ≤ s ^ (105 : ℝ) * (r_E : ℝ) :=
      mul_le_mul_of_nonneg_right h2s14 (Nat.cast_nonneg r_E)
    have hs14_nn : 0 ≤ s ^ (14 : ℝ) * (r_E : ℝ) := by positivity
    linarith only [hB_bud, hterm1, hterm2, hmul_r, hr_big, hs14_nn]
  have hdens : θ_stop * (R_0.card : ℝ) < (5 / 8) * ρ_min * (rest.card : ℝ) := by
    have hR0_pos : (0 : ℝ) < (R_0.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hRne.mono hRsub))
    have hcoeff : θ_stop < (5 / 8) * ρ_min * (10 ^ (-4 : ℤ) : ℝ) := by
      rw [hρ_def]
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ (2 * L) := by positivity
      refine hθ_small.trans_lt ?_
      have hnum : (1 / 2 : ℝ) * (10 ^ (-25 : ℤ) : ℝ) <
          (5 / 8) * (10 ^ (-16 : ℤ) / 9) * (10 ^ (-4 : ℤ) : ℝ) := by norm_num
      have hdiv := div_lt_div_of_pos_right hnum h3pos
      have hrhs : (5 / 8) * (10 ^ (-16 : ℤ) / 9) * (10 ^ (-4 : ℤ) : ℝ) / (3 : ℝ) ^ (2 * L) =
          (5 / 8) * (10 ^ (-16 : ℤ) / (9 * (3 : ℝ) ^ (2 * L))) * (10 ^ (-4 : ℤ) : ℝ) := by
        field_simp
      linarith only [hdiv, hrhs]
    calc θ_stop * (R_0.card : ℝ)
        < ((5 / 8) * ρ_min * (10 ^ (-4 : ℤ) : ℝ)) * (R_0.card : ℝ) :=
          mul_lt_mul_of_pos_right hcoeff hR0_pos
      _ = (5 / 8) * ρ_min * ((10 ^ (-4 : ℤ) : ℝ) * (R_0.card : ℝ)) := by ring
      _ ≤ (5 / 8) * ρ_min * (rest.card : ℝ) :=
          mul_le_mul_of_nonneg_left hR_rel (by positivity)
  exact (cancellation_prob_lt hRne hRsub hpack T hTeq hTerr E_3 hK1
    hs1 hlam9 hδ_pos.le hδ_m hR_le hK_leaf hK_neg hK_lam hρ_pos
    hmark_bud hrad_bud hdens a b S_b).le

/-- At height `L`, two alphabets of size at most `s ^ (1 + γ₀)` cover a fraction of
the remainder bounded below in terms of `L`, up to the error ball. -/
private theorem three_ary_split_cover_core
    (L : ℕ) (hL3 : 3 ≤ L) (hL2_ge : (10 : ℝ) ^ 20 - 2 ≤ ((L - 2 : ℕ) : ℝ))
    {γ₀ : ℝ} (hγ0 : 0 < γ₀) (hγ1 : γ₀ < 1 / 100) :
    ∃ S₃ : ℝ, 1 < S₃ ∧ ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
      {s : ℝ}, S₃ ≤ s →
      ∀ {rest R_0 F_0 F_E : Finset G} {r_0 r_E M_mark M_rad : ℕ} {θ_stop : ℝ},
      rest.Nonempty → rest ⊆ R_0 → F_0 ⊆ F_E → 1 ≤ r_0 →
      r_0 ≤ r_E →
      (rest.card : ℝ) ≤ s ^ 2 →
      (10 ^ (-4 : ℤ) : ℝ) * (R_0.card : ℝ) ≤ (rest.card : ℝ) →
      PackingHalted R_0 F_0 r_0 M_mark M_rad θ_stop →
      ((F_E \ F_0).card : ℝ) ≤ (1 / 10 : ℝ) * (M_mark : ℝ) →
      s ^ (1 - γ₀ / 200) ≤ (M_mark : ℝ) →
      s ^ (105 : ℝ) * (r_E : ℝ) ≤ ((M_rad * r_0 : ℕ) : ℝ) →
      θ_stop ≤ (1 / 2 : ℝ) * (10 ^ (-25 : ℤ) : ℝ) / (3 : ℝ) ^ (2 * L) →
      ∀ (T : Equiv.Perm (Fin 3 → ↥rest)),
      (∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ↥rest), T (u ∘ σ) = (T u) ∘ σ) →
      (∀ u : Fin 3 → ↥rest,
        (∑ i, (u i).val) - (∑ i, (T u i).val) ∈ ballOn F_E r_E) →
      ∀ (E_3 : Finset (Fin 3 → ↥rest)),
      (∀ u ∈ E_3, ∀ i j : Fin 3, i ≠ j → u i ≠ u j) →
      (∀ u ∈ E_3, Finset.univ.image u ≠ Finset.univ.image (T u)) →
      ((Finset.univ \ E_3).card : ℝ) ≤ 10 ^ (-24 : ℤ) * (rest.card : ℝ) ^ 3 →
      ∃ U₁ U₂ : Finset G,
        (U₁.card : ℝ) ≤ s ^ (1 + γ₀) ∧
        (U₂.card : ℝ) ≤ s ^ (1 + γ₀) ∧
        ((7 / 10 : ℝ) / (18 * (3 : ℝ) ^ (6 * L))) * (rest.card : ℝ) ≤
          ((rest ∩ (U₁ + U₂ + ballOn F_E r_E)).card : ℝ) := by
  let lam : ℝ := 1 - γ₀ / 10
  have hlam9 : 9 / 10 < lam := by dsimp only [lam]; linarith
  let δ : ℝ := min (10 ^ (-24 : ℤ) : ℝ) (γ₀ / 100) / (4 : ℝ) ^ (L + 2)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; exact div_pos (lt_min (by norm_num) (by linarith)) (by positivity)
  let ρ_min : ℝ := 10 ^ (-16 : ℤ) / (9 * (3 : ℝ) ^ (2 * L))
  have hρ_pos : 0 < ρ_min := by dsimp only [ρ_min]; positivity
  let Qmax : ℝ := (goodEvent3QuadCount L : ℝ) + 1
  let r_max : ℕ := 4 * 3 ^ L
  let C_big : ℝ :=
      64 * (3 : ℝ) ^ r_max * max 1 (512 / ρ_min ^ 3) * (3 + 32 * (r_max : ℝ)) + 100
  let E_cut : ℝ := max (Real.log (6 * Qmax * 10 ^ (24 : ℕ)) / δ)
    (max (Real.log (2 * C_big * (400 / γ₀)) / (γ₀ / 400))
      (max (Real.log (4 * (3 : ℝ) ^ L + 10) / 10) (400 / γ₀))) + 10
  let S₃ : ℝ := Real.exp E_cut
  have hE_10 : 10 ≤ E_cut := by
    have hγ₀_nn : 0 ≤ 400 / γ₀ := by positivity
    have hm1 := le_max_right (Real.log (4 * (3 : ℝ) ^ L + 10) / 10) (400 / γ₀)
    have hm2 := le_max_right (Real.log (2 * C_big * (400 / γ₀)) / (γ₀ / 400))
      (max (Real.log (4 * (3 : ℝ) ^ L + 10) / 10) (400 / γ₀))
    have hm3 := le_max_right (Real.log (6 * Qmax * 10 ^ (24 : ℕ)) / δ)
      (max (Real.log (2 * C_big * (400 / γ₀)) / (γ₀ / 400))
        (max (Real.log (4 * (3 : ℝ) ^ L + 10) / 10) (400 / γ₀)))
    dsimp only [E_cut]; linarith only [hγ₀_nn, hm1, hm2, hm3]
  have hE_C : Real.log (2 * C_big * (400 / γ₀)) / (γ₀ / 400) ≤ E_cut := by
    have hm1 := le_max_left (Real.log (2 * C_big * (400 / γ₀)) / (γ₀ / 400))
      (max (Real.log (4 * (3 : ℝ) ^ L + 10) / 10) (400 / γ₀))
    have hm2 := le_max_right (Real.log (6 * Qmax * 10 ^ (24 : ℕ)) / δ)
      (max (Real.log (2 * C_big * (400 / γ₀)) / (γ₀ / 400))
        (max (Real.log (4 * (3 : ℝ) ^ L + 10) / 10) (400 / γ₀)))
    dsimp only [E_cut]; linarith only [hm1, hm2]
  have hE_3L : Real.log (4 * (3 : ℝ) ^ L + 10) / 10 ≤ E_cut := by
    have hm1 := le_max_left (Real.log (4 * (3 : ℝ) ^ L + 10) / 10) (400 / γ₀)
    have hm2 := le_max_right (Real.log (2 * C_big * (400 / γ₀)) / (γ₀ / 400))
      (max (Real.log (4 * (3 : ℝ) ^ L + 10) / 10) (400 / γ₀))
    have hm3 := le_max_right (Real.log (6 * Qmax * 10 ^ (24 : ℕ)) / δ)
      (max (Real.log (2 * C_big * (400 / γ₀)) / (γ₀ / 400))
        (max (Real.log (4 * (3 : ℝ) ^ L + 10) / 10) (400 / γ₀)))
    dsimp only [E_cut]; linarith only [hm1, hm2, hm3]
  have hS3_gt1 : 1 < S₃ := by
    dsimp only [S₃]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith only [hE_10])
  refine ⟨S₃, hS3_gt1, ?_⟩
  intro G _ _ s hs rest R_0 F_0 F_E r_0 r_E M_mark M_rad θ_stop
    hRne hRsub hF0E hr0_pos hr0E hR_le hR_rel hpack hF_bud hM_big hr_big hθ_small
    T hTeq hTerr E_3 hE3_inj hE3_ne hE3_mass
  have hs1 : 1 < s := lt_of_lt_of_le hS3_gt1 hs
  have hlogs_ge : E_cut ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos E_cut) hs; rwa [Real.log_exp] at this
  have hne : Nonempty ↥rest := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
  have hcard' : (Fintype.card ↥rest : ℝ) ≤ s ^ 2 := by simpa [Fintype.card_coe] using hR_le
  have h4Lδ : (4 : ℝ) ^ L * δ ≤ 10 ^ (-24 : ℤ) / 16 := by
    dsimp only [δ]
    have hmin : min (10 ^ (-24 : ℤ) : ℝ) (γ₀ / 100) ≤ 10 ^ (-24 : ℤ) := min_le_left _ _
    have hpow : (4 : ℝ) ^ (L + 2) = 16 * (4 : ℝ) ^ L := by rw [pow_add]; norm_num; ring
    rw [hpow]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ L := by positivity
    calc (4 : ℝ) ^ L * (min (10 ^ (-24 : ℤ) : ℝ) (γ₀ / 100) / (16 * (4 : ℝ) ^ L))
        = min (10 ^ (-24 : ℤ) : ℝ) (γ₀ / 100) / 16 := by field_simp
      _ ≤ 10 ^ (-24 : ℤ) / 16 := div_le_div_of_nonneg_right hmin (by norm_num)
  have h4Lδ_γ : (4 : ℝ) ^ (L + 2) * δ ≤ γ₀ / 100 := by
    dsimp only [δ]; rw [mul_div_cancel₀ _ (by positivity)]; exact min_le_right _ _
  have hδ_small_L : 15 * (4 : ℝ) ^ L * δ < 1 / 10 := by
    have : (15 : ℝ) * (10 ^ (-24 : ℤ) / 16) < 1 / 10 := by norm_num
    nlinarith only [h4Lδ, this]
  -- Bound `goodEvent3Sym` failure probability `≤ 7 * 10^(-24)` for all `m < L`.
  have hη : ∀ m < L,
      ∑ ω ∈ Finset.univ \ goodEvent3Sym T E_3 m s δ, unif3 ↥rest (m + 1) ω ≤
        7 * 10 ^ (-24 : ℤ) := by
    intro m hm
    have hneSpec := goodEvent3Sym_compl_mass_le hne T E_3 m s δ hs1
    have hE3_div : ((Finset.univ \ E_3).card : ℝ) / ((Fintype.card ↥rest : ℝ) ^ 3) ≤
        10 ^ (-24 : ℤ) := by
      rw [Fintype.card_coe]
      have hRpos : (0 : ℝ) < (rest.card : ℝ) ^ 3 :=
        pow_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)) 3
      exact (div_le_iff₀ hRpos).mpr hE3_mass
    have hQmono : (goodEvent3QuadCount m : ℝ) ≤ Qmax := by
      have hnat : goodEvent3QuadCount m ≤ goodEvent3QuadCount L := by
        unfold goodEvent3QuadCount
        have hm_le' : 3 ^ (m + 1) ≤ 3 ^ (L + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hm_le : 2 ^ 3 ^ (m + 1) ≤ 2 ^ 3 ^ (L + 1) := Nat.pow_le_pow_right (by decide) hm_le'
        exact Nat.add_le_add (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left hm_le 3))
          (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hm_le' 2))
      have : (goodEvent3QuadCount m : ℝ) ≤ (goodEvent3QuadCount L : ℝ) := by
          exact_mod_cast hnat
      dsimp only [Qmax]; linarith
    have hexp_sm : Qmax * Real.exp (-(δ * Real.log s)) ≤ 10 ^ (-24 : ℤ) / 6 := by
      have hlog_ge : Real.log (6 * Qmax * 10 ^ (24 : ℕ)) / δ ≤ Real.log s := by
        have hm1 := le_max_left (Real.log (6 * Qmax * 10 ^ (24 : ℕ)) / δ)
          (max (Real.log (2 * C_big * (400 / γ₀)) / (γ₀ / 400))
            (max (Real.log (4 * (3 : ℝ) ^ L + 10) / 10) (400 / γ₀)))
        dsimp only [E_cut] at hlogs_ge; linarith only [hm1, hlogs_ge]
      have hmul : Real.log (6 * Qmax * 10 ^ (24 : ℕ)) ≤ δ * Real.log s := by
        have h := (div_le_iff₀ hδ_pos).mp hlog_ge; linarith
      have hQpos : 0 < Qmax := by dsimp only [Qmax]; positivity
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (by positivity)] at hexp
      rw [Real.exp_neg]
      have hinv : (Real.exp (δ * Real.log s))⁻¹ ≤ (6 * Qmax * (10 : ℝ) ^ (24 : ℕ))⁻¹ :=
        inv_anti₀ (by positivity) hexp
      calc Qmax * (Real.exp (δ * Real.log s))⁻¹
          ≤ Qmax * (6 * Qmax * (10 : ℝ) ^ (24 : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv hQpos.le
        _ = 10 ^ (-24 : ℤ) / 6 := by field_simp
    have hmul_q : (goodEvent3QuadCount m : ℝ) * Real.exp (-(δ * Real.log s)) ≤
        10 ^ (-24 : ℤ) / 6 :=
      (mul_le_mul_of_nonneg_right hQmono (Real.exp_pos _).le).trans hexp_sm
    calc ∑ ω ∈ Finset.univ \ goodEvent3Sym T E_3 m s δ, unif3 ↥rest (m + 1) ω
        ≤ 6 * (((Finset.univ \ E_3).card : ℝ) / ((Fintype.card ↥rest : ℝ) ^ 3) +
            (goodEvent3QuadCount m : ℝ) * Real.exp (-(δ * Real.log s))) := hneSpec
      _ ≤ 6 * ((10 ^ (-24 : ℤ) : ℝ) + (10 ^ (-24 : ℤ) : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left (add_le_add hE3_div hmul_q) (by norm_num)
      _ = 7 * (10 ^ (-24 : ℤ) : ℝ) := by ring
  -- Obtain a good 3-level window `l < L - 2` via `exists_good_window3`.
  obtain ⟨l, hl_lt, hwin_raw⟩ := exists_good_window3 hne T hTeq E_3 hs1 hlam9 hδ_pos.le hcard'
    L hL3 hδ_small_L hη
  have hwin : badProb3 T E_3 s lam δ l + badProb3 T E_3 s lam δ (l + 1) +
      badProb3 T E_3 s lam δ (l + 2) ≤ 10 ^ (-16 : ℤ) := by
    refine hwin_raw.trans ?_
    have hdiv : 426 / ((L - 2 : ℕ) : ℝ) ≤ 426 / ((10 : ℝ) ^ 20 - 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL2_ge
    have hnum : 3 * (426 / ((10 : ℝ) ^ 20 - 2) + 1050 * (10 ^ (-24 : ℤ) / 16) +
        427 * (7 * 10 ^ (-24 : ℤ))) ≤ 10 ^ (-16 : ℤ) := by norm_num
    linarith only [hdiv, hnum, h4Lδ]
  -- Verify cancellation probability bound via `three_ary_cancel_from_pack`.
  have hcancel : ∀ m : ℕ, m ≤ l + 2 →
      ∀ a b : Fin 3, ∀ S_b : Finset (Leaf3 m), S_b.card ≤ 2 →
      ∑ ω ∈ cancelEvent T E_3 s lam δ m a b S_b, unif3 ↥rest (m + 1) ω ≤ ρ_min :=
    fun m hm a b S_b _ =>
      three_ary_cancel_from_pack L hγ0 hγ1 hs1 rfl hlam9 hδ_pos rfl hρ_pos rfl
        hlogs_ge hE_C hE_3L hE_10 h4Lδ_γ hδ_small_L hRne hRsub hr0_pos hr0E hR_le hR_rel
        hpack hF_bud hM_big hr_big hθ_small T hTeq hTerr E_3 m (by omega) a b S_b
  -- Extract fixed split configuration and build `(U₁, U₂)`.
  have hδ_l2 : 15 * (4 : ℝ) ^ (l + 2) * δ < 1 / 10 := by
    have h4le : (4 : ℝ) ^ (l + 2) ≤ (4 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hl_lt.le
    nlinarith
  have hρ_sm : 9 * (3 : ℝ) ^ (2 * (l + 2)) * ρ_min ≤ 10 ^ (-16 : ℤ) := by
    dsimp only [ρ_min]
    have h3le : (3 : ℝ) ^ (2 * (l + 2)) ≤ (3 : ℝ) ^ (2 * L) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (2 * L) := by positivity
    calc 9 * (3 : ℝ) ^ (2 * (l + 2)) * (10 ^ (-16 : ℤ) / (9 * (3 : ℝ) ^ (2 * L)))
        ≤ 9 * (3 : ℝ) ^ (2 * L) * (10 ^ (-16 : ℤ) / (9 * (3 : ℝ) ^ (2 * L))) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3le (by norm_num))
            (by positivity)
      _ = 10 ^ (-16 : ℤ) := by field_simp
  obtain ⟨b, a₁, a₂, a₃, j₁, j₂, f₁, f₂, A₃, ha12, ha13, ha23, hj12, hf1b, hf2b,
      hA3c, hA3b, hcfg⟩ :=
    exists_fixed_split_event hne T hTeq E_3 hE3_inj hE3_ne hs1 hlam9 hδ_pos.le hcard'
      l hδ_l2 hwin hρ_sm hρ_pos.le hcancel
  have hcI_pos : 0 < (7 / 10 : ℝ) / (18 * (3 : ℝ) ^ (6 * L)) := by positivity
  have hcI_le : (7 / 10 : ℝ) / (18 * (3 : ℝ) ^ (6 * L)) ≤
      (7 / 10 : ℝ) / (18 * (3 : ℝ) ^ (6 * (l + 1))) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have hpow : (3 : ℝ) ^ (6 * (l + 1)) ≤ (3 : ℝ) ^ (6 * L) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith only [hpow]
  have hγ_bd : 5 * (1 - lam) + (9 * (4 : ℝ) ^ l + 3) * δ ≤ γ₀ := by
    have h4l : (4 : ℝ) ^ l * δ ≤ (4 : ℝ) ^ (L + 2) * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hδ_pos.le
    have hδle : δ ≤ (4 : ℝ) ^ (L + 2) * δ := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ (L + 2) := one_le_pow₀ (by norm_num)
      nlinarith only [this, hδ_pos]
    have hexp : (9 * (4 : ℝ) ^ l + 3) * δ = 9 * ((4 : ℝ) ^ l * δ) + 3 * δ := by ring
    dsimp only [lam]; linarith only [hexp, h4l, h4Lδ_γ, hδle, hγ0]
  exact split_event_to_cover hRne T hTeq hTerr E_3
    hs1 hlam9 (by dsimp only [lam]; linarith only [hγ0]) hδ_pos.le hcI_pos hR_le hγ_bd
    b a₁ a₂ a₃ ha12 ha13 ha23 j₁ j₂ f₁ f₂ A₃ hj12 hf1b hf2b hA3c hA3b
      (hcI_le.trans hcfg)

/-- Given `rest ⊆ R_0` packing-halted on `R_0` with `|rest| ≥ 10⁻⁴ |R_0|`,
  an `S₃`-equivariant
bijection `T` with error `E = B_{r_E}(F_E)` and `|rest^3 \ E_3| ≤ 10⁻²⁴ |rest|^3`, produces
`U₁, U₂` of size `≤ s ^ (1 + γ₀)` such that `|rest ∩ (U₁ + U₂ + E)| ≥ c_I *
  |rest|` for all `s
≥ S₃(γ₀)`. -/
theorem three_ary_split_cover
    {γ₀ : ℝ} (hγ0 : 0 < γ₀) (hγ1 : γ₀ < 1 / 100) :
    ∃ S₃ : ℝ, 1 < S₃ ∧ ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
      {s : ℝ}, S₃ ≤ s →
      ∀ {rest R_0 F_0 F_E : Finset G} {r_0 r_E M_mark M_rad : ℕ} {θ_stop : ℝ},
      rest.Nonempty → rest ⊆ R_0 → F_0 ⊆ F_E → 1 ≤ r_0 →
      r_0 ≤ r_E →
      (rest.card : ℝ) ≤ s ^ 2 →
      (10 ^ (-4 : ℤ) : ℝ) * (R_0.card : ℝ) ≤ (rest.card : ℝ) →
      PackingHalted R_0 F_0 r_0 M_mark M_rad θ_stop →
      ((F_E \ F_0).card : ℝ) ≤ (1 / 10 : ℝ) * (M_mark : ℝ) →
      s ^ (1 - γ₀ / 200) ≤ (M_mark : ℝ) →
      s ^ (105 : ℝ) * (r_E : ℝ) ≤ ((M_rad * r_0 : ℕ) : ℝ) →
      θ_stop ≤ (1 / 2 : ℝ) * (10 ^ (-25 : ℤ) : ℝ) / (3 : ℝ) ^ (2 * l3Horizon) →
      ∀ (T : Equiv.Perm (Fin 3 → ↥rest)),
      (∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ↥rest), T (u ∘ σ) = (T u) ∘ σ) →
      (∀ u : Fin 3 → ↥rest,
        (∑ i, (u i).val) - (∑ i, (T u i).val) ∈ ballOn F_E r_E) →
      ∀ (E_3 : Finset (Fin 3 → ↥rest)),
      (∀ u ∈ E_3, ∀ i j : Fin 3, i ≠ j → u i ≠ u j) →
      (∀ u ∈ E_3, Finset.univ.image u ≠ Finset.univ.image (T u)) →
      ((Finset.univ \ E_3).card : ℝ) ≤ 10 ^ (-24 : ℤ) * (rest.card : ℝ) ^ 3 →
      ∃ U₁ U₂ : Finset G,
        (U₁.card : ℝ) ≤ s ^ (1 + γ₀) ∧
        (U₂.card : ℝ) ≤ s ^ (1 + γ₀) ∧
        cIConst * (rest.card : ℝ) ≤
          ((rest ∩ (U₁ + U₂ + ballOn F_E r_E)).card : ℝ) :=
  three_ary_split_cover_core l3Horizon (by unfold l3Horizon; norm_num)
    (by unfold l3Horizon; norm_num) hγ0 hγ1

end RadixEstimate

end TripleSums
