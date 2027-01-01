/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.TernaryScore

/-!
We prove subadditivity of the score for pairs and triples on the good event at a ternary node.
(Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section SubadditivityAndGoodEvent

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Union bound for a nonnegative sum over `s₁ ∪ s₂`. -/
lemma sum_union_le_of_nonneg {β : Type*} [DecidableEq β]
    {s₁ s₂ : Finset β} {ν : β → ℝ} (hν : ∀ x, 0 ≤ ν x) :
    ∑ x ∈ s₁ ∪ s₂, ν x ≤ (∑ x ∈ s₁, ν x) + ∑ x ∈ s₂, ν x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := ν)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, ν x := Finset.sum_nonneg fun x _ => hν x
  linarith

/-- Finite union bound for nonnegative sums over a `biUnion`. -/
lemma sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β]
    {I : Finset ι} {f : ι → Finset β} {ν : β → ℝ} (hν : ∀ x, 0 ≤ ν x) :
    ∑ x ∈ I.biUnion f, ν x ≤ ∑ i ∈ I, ∑ x ∈ f i, ν x := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hν).trans (add_le_add le_rfl ih)

/-- Embed a leaf subset of child `b : Fin 3` into `Leaf3 (l + 1)`. -/
def embedChildLeaves {l : ℕ} (b : Fin 3) (S : Finset (Leaf3 l)) : Finset (Leaf3 (l + 1)) :=
  Finset.image (β := Leaf3 (l + 1)) (fun j : Leaf3 l => (b, j)) S

/-- Restrict a leaf subset of `Leaf3 (l + 1)` to child `b : Fin 3`. -/
noncomputable def restrictChildLeaves {l : ℕ} (b : Fin 3) (J : Finset (Leaf3 (l + 1))) :
    Finset (Leaf3 l) :=
  open scoped Classical in
  Finset.univ.filter fun j : Leaf3 l => ((b, j) : Leaf3 (l + 1)) ∈ J

lemma mem_embedChildLeaves {l : ℕ} (b : Fin 3) (S : Finset (Leaf3 l)) (x : Leaf3 (l + 1)) :
    x ∈ embedChildLeaves b S ↔ x.1 = b ∧ x.2 ∈ S := by
  rcases x with ⟨i, j⟩
  change (i, j) ∈ S.image (fun j' : Leaf3 l => (b, j')) ↔ i = b ∧ j ∈ S
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j', hj', h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, hj'⟩
  · rintro ⟨rfl, hj⟩; exact ⟨j, hj, rfl⟩

lemma mem_restrictChildLeaves {l : ℕ} (b : Fin 3) (J : Finset (Leaf3 (l + 1))) (j : Leaf3 l) :
    j ∈ restrictChildLeaves b J ↔ ((b, j) : Leaf3 (l + 1)) ∈ J := by
  classical
  unfold restrictChildLeaves
  simp

lemma card_embedChildLeaves {l : ℕ} (b : Fin 3) (S : Finset (Leaf3 l)) :
    (embedChildLeaves b S).card = S.card :=
  Finset.card_image_of_injective S fun _ _ h => (Prod.mk.inj h).2

lemma card_restrictChildLeaves_sum {l : ℕ} (J : Finset (Leaf3 (l + 1))) :
    (restrictChildLeaves 0 J).card + (restrictChildLeaves 1 J).card +
      (restrictChildLeaves 2 J).card = J.card := by
  have hpart : J = embedChildLeaves 0 (restrictChildLeaves 0 J) ∪
      embedChildLeaves 1 (restrictChildLeaves 1 J) ∪
      embedChildLeaves 2 (restrictChildLeaves 2 J) := by
    ext x
    simp only [Finset.mem_union, mem_embedChildLeaves, mem_restrictChildLeaves]
    have hcases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    rcases hcases x.1 with hzero | hleft | hright
    · have hx : ((0, x.2) : Leaf3 (l + 1)) = x := Prod.ext hzero.symm rfl
      simp only [hzero, hx, Fin.isValue, true_and, or_false,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, false_and]
      exact Iff.rfl
    · have hx : ((1, x.2) : Leaf3 (l + 1)) = x := Prod.ext hleft.symm rfl
      simp only [hleft, hx, Fin.isValue, true_and, false_or, or_false,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, false_and]
      exact Iff.rfl
    · have hx : ((2, x.2) : Leaf3 (l + 1)) = x := Prod.ext hright.symm rfl
      simp only [hright, hx, Fin.isValue, true_and, false_or,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, false_and]
      exact Iff.rfl
  have hd01 : Disjoint (embedChildLeaves 0 (restrictChildLeaves 0 J))
      (embedChildLeaves 1 (restrictChildLeaves 1 J)) :=
    disjoint_left.mpr fun x hzero hleft => by
      have hzero' := (mem_embedChildLeaves 0 _ x).mp hzero |>.1
      have hleft' := (mem_embedChildLeaves 1 _ x).mp hleft |>.1
      rw [hzero'] at hleft'; exact absurd hleft' (by decide)
  have hd012 : Disjoint (embedChildLeaves 0 (restrictChildLeaves 0 J) ∪
      embedChildLeaves 1 (restrictChildLeaves 1 J))
      (embedChildLeaves 2 (restrictChildLeaves 2 J)) :=
    disjoint_left.mpr fun x hzeroOne hright => by
      have hright' := (mem_embedChildLeaves 2 _ x).mp hright |>.1
      rcases Finset.mem_union.mp hzeroOne with hzero | hleft
      · have hzero' := (mem_embedChildLeaves 0 _ x).mp hzero |>.1
        rw [hzero'] at hright'; exact absurd hright' (by decide)
      · have hleft' := (mem_embedChildLeaves 1 _ x).mp hleft |>.1
        rw [hleft'] at hright'; exact absurd hright' (by decide)
  conv_rhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
    card_embedChildLeaves, card_embedChildLeaves, card_embedChildLeaves]

/-- Exact product decomposition of `iN(inTriple T; leafSub J)` across the three subtrees. -/
lemma iN_inTriple_leafSub (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    {l : ℕ} (s : ℝ) (J : Finset (Leaf3 (l + 1))) (ω : Tree3 α (l + 1)) :
    iN s (unif3 α (l + 1)) (inTriple T) (leafSub J) ω =
      ∑ b : Fin 3,
        iN s (unif3 α l) (root3 T) (leafSub (restrictChildLeaves b J)) (child3 ω b) := by
  classical
  have hvol_in : fibreMass (unif3 α (l + 1)) (inTriple T) ω =
      ((Fintype.card α : ℝ)⁻¹) ^ 3 := by
    have hbox : fibreAt (inTriple T) ω = fibreAt (outTriple T) ω := by
      ext u; simp [fibreAt, outTriple]
    unfold fibreMass; rw [hbox]; exact fibreMass_unif3_outTriple hne T ω
  have hvol_pair : fibreMass (unif3 α (l + 1)) (fun u => (inTriple T u, leafSub J u)) ω =
      fibreMass (unif3 α l) (fun t => (root3 T t, leafSub (restrictChildLeaves 0 J) t))
        (child3 ω 0) *
      (fibreMass (unif3 α l) (fun t => (root3 T t, leafSub (restrictChildLeaves 1 J) t))
        (child3 ω 1) *
       fibreMass (unif3 α l) (fun t => (root3 T t, leafSub (restrictChildLeaves 2 J) t))
        (child3 ω 2)) := by
    have hbox : fibreAt (fun u => (inTriple T u, leafSub J u)) ω =
        fibreAt (fun u =>
          ((root3 T (child3 u 0), leafSub (restrictChildLeaves 0 J) (child3 u 0)),
           (root3 T (child3 u 1), leafSub (restrictChildLeaves 1 J) (child3 u 1)),
           (root3 T (child3 u 2), leafSub (restrictChildLeaves 2 J) (child3 u 2)))) ω := by
      ext u
      simp only [mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
      simp only [funext_iff, inTriple]
      constructor
      · rintro ⟨hr, hl⟩
        refine ⟨⟨hr 0, fun j hj => ?_⟩, ⟨hr 1, fun j hj => ?_⟩, ⟨hr 2, fun j hj =>
          ?_⟩⟩
        · simpa [leafAt_node] using hl (0, j) ((mem_restrictChildLeaves 0 J j).mp hj)
        · simpa [leafAt_node] using hl (1, j) ((mem_restrictChildLeaves 1 J j).mp hj)
        · simpa [leafAt_node] using hl (2, j) ((mem_restrictChildLeaves 2 J j).mp hj)
      · rintro ⟨⟨hr0, hl0⟩, ⟨hr1, hl1⟩, ⟨hr2, hl2⟩⟩
        refine ⟨fun i => by fin_cases i <;> assumption, fun ⟨i, j⟩ hij => ?_⟩
        rw [leafAt_node, leafAt_node]
        fin_cases i
        · exact hl0 j ((mem_restrictChildLeaves 0 J j).mpr hij)
        · exact hl1 j ((mem_restrictChildLeaves 1 J j).mpr hij)
        · exact hl2 j ((mem_restrictChildLeaves 2 J j).mpr hij)
    unfold fibreMass; rw [hbox]
    exact fibreMass_unif3_children
      (fun t => (root3 T t, leafSub (restrictChildLeaves 0 J) t))
      (fun t => (root3 T t, leafSub (restrictChildLeaves 1 J) t))
      (fun t => (root3 T t, leafSub (restrictChildLeaves 2 J) t)) ω
  have hpos_a : (0 : ℝ) < (Fintype.card α : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne))
  have hpos_c (b : Fin 3) : 0 < fibreMass (unif3 α l)
      (fun t => (root3 T t, leafSub (restrictChildLeaves b J) t)) (child3 ω b) :=
    fibreMass_pos (unif3_pos hne l) _ _
  rw [Fin.sum_univ_three]
  unfold iN pointwiseInfo surprisal
  rw [hvol_in, hvol_pair, fibreMass_unif3_leafSub hne J ω,
    fibreMass_unif3_root3 hne T l, fibreMass_unif3_root3 hne T l, fibreMass_unif3_root3 hne T l,
    fibreMass_unif3_leafSub hne (restrictChildLeaves 0 J),
    fibreMass_unif3_leafSub hne (restrictChildLeaves 1 J),
    fibreMass_unif3_leafSub hne (restrictChildLeaves 2 J),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul (hpos_c 0).ne' (mul_pos (hpos_c 1) (hpos_c 2)).ne',
    Real.log_mul (hpos_c 1).ne' (hpos_c 2).ne']
  have hcards : ((restrictChildLeaves 0 J).card : ℝ) + ((restrictChildLeaves 1 J).card : ℝ) +
      ((restrictChildLeaves 2 J).card : ℝ) = (J.card : ℝ) := by
    exact_mod_cast card_restrictChildLeaves_sum J
  rw [← hcards]
  ring

/-- Bad set for one submodularity quadruple at normalized tolerance `δ`. -/
noncomputable def badQuad {W A B C D : Type*} [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (s δ : ℝ) (ν : W → ℝ) (p : W → A) (q : W → B) (r : W → C) (sm : W →
      D) : Finset W :=
  open scoped Classical in
  Finset.univ.filter fun w => hN s ν p w + hN s ν q w + δ < hN s ν sm w + hN s ν r w

lemma mem_badQuad_iff {W A B C D : Type*} [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (s δ : ℝ) (ν : W → ℝ) (p : W → A) (q : W → B) (r : W → C) (sm : W → D) (w : W) :
    w ∈ badQuad s δ ν p q r sm ↔
      hN s ν p w + hN s ν q w + δ < hN s ν sm w + hN s ν r w := by
  classical
  unfold badQuad
  simp

lemma badQuad_mass_le {W A B C D : Type*} [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (s δ : ℝ) (hs : 1 < s) (ν : W → ℝ) (hν : ∀ w, 0 < ν w) (hsum : ∑ w, ν w = 1)
    (p : W → A) (q : W → B) (r : W → C) (sm : W → D)
    (hp : ∀ u v, p u = p v → r u = r v)
    (hq : ∀ u v, q u = q v → r u = r v)
    (hsm : ∀ u v, p u = p v → q u = q v → sm u = sm v) :
    ∑ w ∈ badQuad s δ ν p q r sm, ν w ≤ Real.exp (-(δ * Real.log s)) := by
  have hlog : 0 < Real.log s := Real.log_pos hs
  have heq : badQuad s δ ν p q r sm =
      Finset.univ.filter fun w =>
        surprisal ν p w + surprisal ν q w + δ * Real.log s
          < surprisal ν sm w + surprisal ν r w := by
    ext w
    rw [mem_badQuad_iff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hN]
    rw [show surprisal ν p w / Real.log s + surprisal ν q w / Real.log s + δ =
        (surprisal ν p w + surprisal ν q w + δ * Real.log s) / Real.log s by field_simp,
      show surprisal ν sm w / Real.log s + surprisal ν r w / Real.log s =
        (surprisal ν sm w + surprisal ν r w) / Real.log s by ring]
    exact div_lt_div_iff_of_pos_right hlog
  rw [heq]
  exact submod_tail ν hν hsum p q r sm hp hq hsm (δ * Real.log s)

/-- Small leaf subsets of `Leaf3 (l + 1)` of size at most `k`. -/
def smallLeaves (l k : ℕ) : Finset (Finset (Leaf3 (l + 1))) :=
  Finset.univ.filter fun J => J.card ≤ k

/-- The regular event `goodEvent3` on `Tree3 α (l + 1)` where `inTriple ∈ E_3` and all 7
submodularity quadruple families hold within additive normalized error `δ`. -/
noncomputable def goodEvent3 (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (l : ℕ) (s δ : ℝ) : Finset (Tree3 α (l + 1)) :=
  open scoped Classical in
  let ν := unif3 α (l + 1)
  let M0 : Tree3 α (l + 1) → Fin 3 → α := inTriple T
  let outAt (a : Fin 3) (ω : Tree3 α (l + 1)) := outTriple T ω a
  let inAt (b : Fin 3) (ω : Tree3 α (l + 1)) := inTriple T ω b
  let otherIn (b : Fin 3) (ω : Tree3 α (l + 1)) : {j : Fin 3 // j ≠ b} → α :=
    fun j => inTriple T ω j.val
  Finset.univ.filter fun ω =>
    inTriple T ω ∈ E_3 ∧
    (∀ a : Fin 3, ∀ A' ∈ smallLeaves l 2, ∀ B0 ∈ smallLeaves l 6, ∀ C ∈
      smallLeaves l 2,
      A' ⊆ B0 →
      hN s ν (fun u => (M0 u, leafSub B0 u, leafSub C u)) ω +
        hN s ν (fun u => (outAt a u, leafSub A' u)) ω ≤
      hN s ν (fun u => (outAt a u, leafSub A' u, leafSub C u)) ω +
        hN s ν (fun u => (M0 u, leafSub B0 u)) ω + δ) ∧
    (∀ a b : Fin 3, ∀ A₁ ∈ smallLeaves l 2, ∀ A₂ ∈ smallLeaves l 2,
      hN s ν (fun u => (outAt a u, outAt b u, leafSub (A₁ ∪ A₂) u)) ω +
        hN s ν (leafSub (A₁ ∩ A₂)) ω ≤
      hN s ν (fun u => (outAt a u, leafSub A₁ u)) ω +
        hN s ν (fun u => (outAt b u, leafSub A₂ u)) ω + δ) ∧
    (∀ a b : Fin 3, ∀ J ∈ smallLeaves l 4,
      hN s ν (fun u => (M0 u, leafSub J u)) ω +
        hN s ν (fun u => (outAt a u, outAt b u)) ω ≤
      hN s ν (fun u => (outAt a u, outAt b u, leafSub J u)) ω + hN s ν M0 ω + δ) ∧
    (∀ A₀ ∈ smallLeaves l 2, ∀ A₁ ∈ smallLeaves l 2, ∀ A₂ ∈ smallLeaves l 2,
      hN s ν (fun u => (M0 u, leafSub (A₀ ∪ A₁ ∪ A₂) u)) ω +
        hN s ν (leafSub ((A₀ ∪ A₁) ∩ A₂)) ω ≤
      hN s ν (fun u => (outAt 0 u, outAt 1 u, leafSub (A₀ ∪ A₁) u)) ω +
        hN s ν (fun u => (outAt 2 u, leafSub A₂ u)) ω + δ) ∧
    (∀ a b : Fin 3, ∀ S ∈ smallLeaves l 2,
      hN s ν (fun u => (leafSub S u, M0 u)) ω +
        hN s ν (fun u => (outAt a u, inAt b u)) ω ≤
      hN s ν (fun u => (leafSub S u, outAt a u, inAt b u)) ω + hN s ν M0 ω + δ) ∧
    (∀ a : Fin 3, ∀ e f : Leaf3 (l + 1),
      hN s ν (fun u => (M0 u, leafAt u e, leafAt u f)) ω +
        hN s ν (fun u => (outAt a u, leafAt u f)) ω ≤
      hN s ν (fun u => (outAt a u, leafAt u e, leafAt u f)) ω +
        hN s ν (fun u => (M0 u, leafAt u f)) ω + δ) ∧
    (∀ a b : Fin 3, ∀ J ∈ smallLeaves l 2,
      hN s ν (fun u => (outAt a u, otherIn b u, leafSub J u)) ω + hN s ν (leafSub J) ω ≤
      hN s ν (fun u => (outAt a u, leafSub J u)) ω +
        hN s ν (fun u => (otherIn b u, leafSub J u)) ω + δ)

/-- Crude finite count of submodularity quadruples checked in `goodEvent3`. -/
def goodEvent3QuadCount (l : ℕ) : ℕ :=
  60 * (2 ^ (3 ^ (l + 1))) ^ 3 + 3 * (3 ^ (l + 1)) ^ 2

/-- Bound the mass of a `biUnion` when each piece has mass `≤ c`. -/
private lemma biUnion_const_mass_le {ι Ω : Type*} [DecidableEq Ω]
    (ν : Ω → ℝ) (hν : ∀ w, 0 ≤ ν w) (c : ℝ) (I : Finset ι) (f : ι → Finset Ω)
    (hf : ∀ i ∈ I, ∑ w ∈ f i, ν w ≤ c) :
    ∑ w ∈ I.biUnion f, ν w ≤ (I.card : ℝ) * c := by
  calc ∑ w ∈ I.biUnion f, ν w
      ≤ ∑ i ∈ I, ∑ w ∈ f i, ν w := sum_biUnion_le_of_nonneg hν
    _ ≤ ∑ _i ∈ I, c := Finset.sum_le_sum hf
    _ = (I.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Upper bound on the probability of `(goodEvent3)^c`. -/
lemma goodEvent3_compl_mass_le (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (E_3 : Finset (Fin 3 → α)) (l : ℕ) (s δ : ℝ) (hs : 1 < s) :
    ∑ ω ∈ Finset.univ \ goodEvent3 T E_3 l s δ, unif3 α (l + 1) ω ≤
      ((Finset.univ \ E_3).card : ℝ) / ((Fintype.card α : ℝ) ^ 3) +
        (goodEvent3QuadCount l : ℝ) * Real.exp (-(δ * Real.log s)) := by
  classical
  let ν := unif3 α (l + 1)
  have hν_pos := unif3_pos hne (l + 1)
  have hν_nn : ∀ ω, 0 ≤ ν ω := fun ω => (hν_pos ω).le
  have hν_sum := unif3_sum hne (l + 1)
  let M0 : Tree3 α (l + 1) → Fin 3 → α := inTriple T
  let outAt (a : Fin 3) (ω : Tree3 α (l + 1)) := outTriple T ω a
  let inAt (b : Fin 3) (ω : Tree3 α (l + 1)) := inTriple T ω b
  let otherIn (b : Fin 3) (ω : Tree3 α (l + 1)) : {j : Fin 3 // j ≠ b} → α :=
    fun j => inTriple T ω j.val
  let B_E3 : Finset (Tree3 α (l + 1)) := Finset.univ.filter fun ω => inTriple T ω ∉ E_3
  let I₁ := (Finset.univ : Finset (Fin 3)) ×ˢ
    ((smallLeaves l 2 ×ˢ smallLeaves l 6 ×ˢ smallLeaves l 2).filter fun t => t.1 ⊆ t.2.1)
  let B₁ : Finset (Tree3 α (l + 1)) := I₁.biUnion fun idx =>
    badQuad s δ ν (fun u => (outAt idx.1 u, leafSub idx.2.1 u, leafSub idx.2.2.2 u))
      (fun u => (M0 u, leafSub idx.2.2.1 u))
      (fun u => (outAt idx.1 u, leafSub idx.2.1 u))
      (fun u => (M0 u, leafSub idx.2.2.1 u, leafSub idx.2.2.2 u))
  let I₂ := (Finset.univ : Finset (Fin 3 × Fin 3)) ×ˢ (smallLeaves l 2 ×ˢ smallLeaves l 2)
  let B₂ : Finset (Tree3 α (l + 1)) := I₂.biUnion fun idx =>
    badQuad s δ ν (fun u => (outAt idx.1.1 u, leafSub idx.2.1 u))
      (fun u => (outAt idx.1.2 u, leafSub idx.2.2 u))
      (leafSub (idx.2.1 ∩ idx.2.2))
      (fun u => (outAt idx.1.1 u, outAt idx.1.2 u, leafSub (idx.2.1 ∪ idx.2.2) u))
  let I₃ := (Finset.univ : Finset (Fin 3 × Fin 3)) ×ˢ smallLeaves l 4
  let B₃ : Finset (Tree3 α (l + 1)) := I₃.biUnion fun idx =>
    badQuad s δ ν (fun u => (outAt idx.1.1 u, outAt idx.1.2 u, leafSub idx.2 u))
      M0 (fun u => (outAt idx.1.1 u, outAt idx.1.2 u)) (fun u => (M0 u, leafSub idx.2 u))
  let I₄ := smallLeaves l 2 ×ˢ smallLeaves l 2 ×ˢ smallLeaves l 2
  let B₄ : Finset (Tree3 α (l + 1)) := I₄.biUnion fun idx =>
    badQuad s δ ν (fun u => (outAt 0 u, outAt 1 u, leafSub (idx.1 ∪ idx.2.1) u))
      (fun u => (outAt 2 u, leafSub idx.2.2 u))
      (leafSub ((idx.1 ∪ idx.2.1) ∩ idx.2.2))
      (fun u => (M0 u, leafSub (idx.1 ∪ idx.2.1 ∪ idx.2.2) u))
  let I₅ := (Finset.univ : Finset (Fin 3 × Fin 3)) ×ˢ smallLeaves l 2
  let B₅ : Finset (Tree3 α (l + 1)) := I₅.biUnion fun idx =>
    badQuad s δ ν (fun u => (leafSub idx.2 u, outAt idx.1.1 u, inAt idx.1.2 u))
      M0 (fun u => (outAt idx.1.1 u, inAt idx.1.2 u)) (fun u => (leafSub idx.2 u, M0 u))
  let I₆ := (Finset.univ : Finset (Fin 3)) ×ˢ
    (Finset.univ : Finset (Leaf3 (l + 1) × Leaf3 (l + 1)))
  let B₆ : Finset (Tree3 α (l + 1)) := I₆.biUnion fun idx =>
    badQuad s δ ν (fun u => (outAt idx.1 u, leafAt u idx.2.1, leafAt u idx.2.2))
      (fun u => (M0 u, leafAt u idx.2.2))
      (fun u => (outAt idx.1 u, leafAt u idx.2.2))
      (fun u => (M0 u, leafAt u idx.2.1, leafAt u idx.2.2))
  let I₇ := (Finset.univ : Finset (Fin 3 × Fin 3)) ×ˢ smallLeaves l 2
  let B₇ : Finset (Tree3 α (l + 1)) := I₇.biUnion fun idx =>
    badQuad s δ ν (fun u => (outAt idx.1.1 u, leafSub idx.2 u))
      (fun u => (otherIn idx.1.2 u, leafSub idx.2 u))
      (leafSub idx.2)
      (fun u => (outAt idx.1.1 u, otherIn idx.1.2 u, leafSub idx.2 u))
  -- Cover `univ \ goodEvent3` by `B_E3 ∪ B₁ ∪ ... ∪ B₇`.
  have hcov : Finset.univ \ goodEvent3 T E_3 l s δ ⊆
      B_E3 ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ B₇ := by
    intro ω hω
    have hnot : ω ∉ goodEvent3 T E_3 l s δ := (Finset.mem_sdiff.mp hω).2
    by_contra hmiss
    simp only [Finset.mem_union, not_or] at hmiss
    obtain ⟨⟨⟨⟨⟨⟨⟨hE3, hle_left⟩, hright⟩, hthird⟩, hfourth⟩, hfifth⟩,
      hsixth⟩, hseventh⟩ := hmiss
    apply hnot
    unfold goodEvent3
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra h; exact hE3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · intro a A' hA' B0 hB0 C hC hsub
      by_contra hlt; rw [not_le] at hlt
      exact hle_left (Finset.mem_biUnion.mpr ⟨(a, A', B0, C),
        Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA',
            Finset.mem_product.mpr ⟨hB0, hC⟩⟩,
            hsub⟩⟩, (mem_badQuad_iff ..).mpr hlt⟩)
    · intro a b A₁ hA₁ A₂ hA₂
      by_contra hlt; rw [not_le] at hlt
      exact hright (Finset.mem_biUnion.mpr ⟨((a, b), A₁, A₂),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hA₁, hA₂⟩⟩,
        (mem_badQuad_iff ..).mpr hlt⟩)
    · intro a b J hJ
      by_contra hlt; rw [not_le] at hlt
      exact hthird (Finset.mem_biUnion.mpr ⟨((a, b), J),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hJ⟩,
        (mem_badQuad_iff ..).mpr hlt⟩)
    · intro A₀ hA₀ A₁ hA₁ A₂ hA₂
      by_contra hlt; rw [not_le] at hlt
      exact hfourth (Finset.mem_biUnion.mpr ⟨(A₀, A₁, A₂),
        Finset.mem_product.mpr ⟨hA₀, Finset.mem_product.mpr ⟨hA₁, hA₂⟩⟩,
        (mem_badQuad_iff ..).mpr hlt⟩)
    · intro a b S hS
      by_contra hlt; rw [not_le] at hlt
      exact hfifth (Finset.mem_biUnion.mpr ⟨((a, b), S),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hS⟩,
        (mem_badQuad_iff ..).mpr hlt⟩)
    · intro a e f
      by_contra hlt; rw [not_le] at hlt
      exact hsixth (Finset.mem_biUnion.mpr ⟨(a, e, f), Finset.mem_univ _,
        (mem_badQuad_iff ..).mpr hlt⟩)
    · intro a b J hJ
      by_contra hlt; rw [not_le] at hlt
      exact hseventh (Finset.mem_biUnion.mpr ⟨((a, b), J),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hJ⟩,
        (mem_badQuad_iff ..).mpr hlt⟩)
  -- Mass of `B_E3`.
  have hBE3 : ∑ ω ∈ B_E3, ν ω =
      ((Finset.univ \ E_3).card : ℝ) / ((Fintype.card α : ℝ) ^ 3) := by
    have hmaps : ∀ ω ∈ B_E3, inTriple T ω ∈ Finset.univ \ E_3 := fun ω hω =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ y ∈ Finset.univ \ E_3,
        ∑ ω ∈ B_E3.filter (fun ω => inTriple T ω = y), ν ω =
          ((Fintype.card α : ℝ)⁻¹) ^ 3 := by
      intro y hy
      have hne_y : ∃ ω₀ : Tree3 α (l + 1), inTriple T ω₀ = y := by
        let t (i : Fin 3) := (rootNegEquiv T l).symm (y i, fun _ => y 0)
        refine ⟨.node (t 0) (t 1) (t 2), funext fun i => ?_⟩
        fin_cases i <;> exact congrArg Prod.fst ((rootNegEquiv T l).apply_symm_apply _)
      obtain ⟨ω₀, hω₀⟩ := hne_y
      have hbox : B_E3.filter (fun ω => inTriple T ω = y) = fibreAt (inTriple T) ω₀ := by
        ext ω
        simp only [B_E3, Finset.mem_filter, Finset.mem_univ, true_and, mem_fibreAt, hω₀]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_sdiff.mp hy).2, h⟩⟩
      rw [hbox]
      have hbox2 : fibreAt (inTriple T) ω₀ = fibreAt (outTriple T) ω₀ := by
        ext u; simp [fibreAt, outTriple]
      change fibreMass (unif3 α (l + 1)) (inTriple T) ω₀ = _
      unfold fibreMass; rw [hbox2]; exact fibreMass_unif3_outTriple hne T ω₀
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
  have hB1 : ∑ ω ∈ B₁, ν ω ≤ (I₁.card : ℝ) * Real.exp (-(δ * Real.log s)) := by
    refine biUnion_const_mass_le ν hν_nn _ I₁ _ fun ⟨a, A', B0, C⟩ hidx => ?_
    have hsub : A' ⊆ B0 := (Finset.mem_filter.mp (Finset.mem_product.mp hidx).2).2
    refine badQuad_mass_le s δ hs ν hν_pos hν_sum _ _ _ _
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
      (fun u v h => ?_)
      (fun _ _ hle_left hright => Prod.ext (Prod.mk.inj hright).1
        (Prod.ext (Prod.mk.inj hright).2 (Prod.mk.inj (Prod.mk.inj hle_left).2).2))
    obtain ⟨hM, hB⟩ := Prod.mk.inj h
    exact Prod.ext (by simp only [outAt, outTriple, M0] at hM ⊢; rw [hM])
      ((leafSub_eq_iff A' u v).mpr fun j hj => (leafSub_eq_iff B0 u v).mp hB j (hsub hj))
  have hB2 : ∑ ω ∈ B₂, ν ω ≤ (I₂.card : ℝ) * Real.exp (-(δ * Real.log s)) := by
    refine biUnion_const_mass_le ν hν_nn _ I₂ _ fun ⟨⟨a, b⟩, A₁, A₂⟩ _ => ?_
    exact badQuad_mass_le s δ hs ν hν_pos hν_sum _ _ _ _
      (fun u v h => (leafSub_eq_iff _ u v).mpr fun j hj =>
        (leafSub_eq_iff _ u v).mp (Prod.mk.inj h).2 j (Finset.mem_inter.mp hj).1)
      (fun u v h => (leafSub_eq_iff _ u v).mpr fun j hj =>
        (leafSub_eq_iff _ u v).mp (Prod.mk.inj h).2 j (Finset.mem_inter.mp hj).2)
      (fun u v hle_left hright => Prod.ext (Prod.mk.inj hle_left).1 (Prod.ext (Prod.mk.inj hright).1
        ((leafSub_eq_iff _ u v).mpr fun j hj => by
          rcases Finset.mem_union.mp hj with hj1 | hj2
          · exact (leafSub_eq_iff _ u v).mp (Prod.mk.inj hle_left).2 j hj1
          · exact (leafSub_eq_iff _ u v).mp (Prod.mk.inj hright).2 j hj2)))
  have hB3 : ∑ ω ∈ B₃, ν ω ≤ (I₃.card : ℝ) * Real.exp (-(δ * Real.log s)) := by
    refine biUnion_const_mass_le ν hν_nn _ I₃ _ fun ⟨⟨a, b⟩, J⟩ _ => ?_
    exact badQuad_mass_le s δ hs ν hν_pos hν_sum _ _ _ _
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
      (fun _ _ h => by simp only [outAt, outTriple, M0] at h ⊢; rw [h])
      (fun _ _ hle_left hright => Prod.ext hright (Prod.mk.inj (Prod.mk.inj hle_left).2).2)
  have hB4 : ∑ ω ∈ B₄, ν ω ≤ (I₄.card : ℝ) * Real.exp (-(δ * Real.log s)) := by
    refine biUnion_const_mass_le ν hν_nn _ I₄ _ fun ⟨A₀, A₁, A₂⟩ _ => ?_
    refine badQuad_mass_le s δ hs ν hν_pos hν_sum _ _ _ _
      (fun u v h => (leafSub_eq_iff _ u v).mpr fun j hj =>
        (leafSub_eq_iff _ u v).mp (Prod.mk.inj (Prod.mk.inj h).2).2 j (Finset.mem_inter.mp hj).1)
      (fun u v h => (leafSub_eq_iff _ u v).mpr fun j hj =>
        (leafSub_eq_iff _ u v).mp (Prod.mk.inj h).2 j (Finset.mem_inter.mp hj).2)
      (fun u v hle_left hright => ?_)
    have hout : outTriple T u = outTriple T v := by
      funext i
      fin_cases i
      · exact (Prod.mk.inj hle_left).1
      · exact (Prod.mk.inj (Prod.mk.inj hle_left).2).1
      · exact (Prod.mk.inj hright).1
    refine Prod.ext (T.injective hout) ((leafSub_eq_iff _ u v).mpr fun j hj => ?_)
    rcases Finset.mem_union.mp hj with hj01 | hj2
    · exact (leafSub_eq_iff _ u v).mp (Prod.mk.inj (Prod.mk.inj hle_left).2).2 j hj01
    · exact (leafSub_eq_iff _ u v).mp (Prod.mk.inj hright).2 j hj2
  have hB5 : ∑ ω ∈ B₅, ν ω ≤ (I₅.card : ℝ) * Real.exp (-(δ * Real.log s)) := by
    refine biUnion_const_mass_le ν hν_nn _ I₅ _ fun ⟨⟨a, b⟩, S⟩ _ => ?_
    exact badQuad_mass_le s δ hs ν hν_pos hν_sum _ _ _ _
      (fun _ _ h => (Prod.mk.inj h).2)
      (fun _ _ h => by simp only [outAt, inAt, outTriple, M0] at h ⊢; rw [h])
      (fun _ _ hle_left hright => Prod.ext (Prod.mk.inj hle_left).1 hright)
  have hB6 : ∑ ω ∈ B₆, ν ω ≤ (I₆.card : ℝ) * Real.exp (-(δ * Real.log s)) := by
    refine biUnion_const_mass_le ν hν_nn _ I₆ _ fun ⟨a, e, f⟩ _ => ?_
    exact badQuad_mass_le s δ hs ν hν_pos hν_sum _ _ _ _
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
      (fun _ _ h => Prod.ext (by simp only [outAt, outTriple, M0] at h ⊢; rw [(Prod.mk.inj h).1])
        (Prod.mk.inj h).2)
      (fun _ _ hle_left hright => Prod.ext (Prod.mk.inj hright).1
        (Prod.ext (Prod.mk.inj (Prod.mk.inj hle_left).2).1 (Prod.mk.inj hright).2))
  have hB7 : ∑ ω ∈ B₇, ν ω ≤ (I₇.card : ℝ) * Real.exp (-(δ * Real.log s)) := by
    refine biUnion_const_mass_le ν hν_nn _ I₇ _ fun ⟨⟨a, b⟩, J⟩ _ => ?_
    exact badQuad_mass_le s δ hs ν hν_pos hν_sum _ _ _ _
      (fun _ _ h => (Prod.mk.inj h).2)
      (fun _ _ h => (Prod.mk.inj h).2)
      (fun _ _ hle_left hright =>
        Prod.ext (Prod.mk.inj hle_left).1 (Prod.ext (Prod.mk.inj hright).1 (Prod.mk.inj
          hle_left).2))
  -- Crude bound on `I₁.card + ... + I₇.card ≤ goodEvent3QuadCount l`.
  let P := 2 ^ (3 ^ (l + 1))
  have hsmall_le (k : ℕ) : (smallLeaves l k).card ≤ P := by
    calc (smallLeaves l k).card ≤ (Finset.univ : Finset (Finset (Leaf3 (l + 1)))).card :=
          Finset.card_le_univ _
      _ = 2 ^ Fintype.card (Leaf3 (l + 1)) := by rw [Finset.card_univ, Fintype.card_finset]
      _ = P := by rw [card_leaf3]
  have hP1 : 1 ≤ P := Nat.one_le_pow _ 2 (by decide)
  have hP_le_cube : P ≤ P ^ 3 := by
    calc P = P * 1 * 1 := by ring
      _ ≤ P * P * P := Nat.mul_le_mul (Nat.mul_le_mul_left P hP1) hP1
      _ = P ^ 3 := by ring
  have hP2_le_cube : P * P ≤ P ^ 3 := by
    calc P * P = P * P * 1 := by ring
      _ ≤ P * P * P := Nat.mul_le_mul_left _ hP1
      _ = P ^ 3 := by ring
  have hI1 : I₁.card ≤ 3 * P ^ 3 := by
    have hcardI₁_le : I₁.card ≤ 3 * ((smallLeaves l 2).card * ((smallLeaves l 6).card *
        (smallLeaves l 2).card)) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      refine Nat.mul_le_mul_left 3 ((Finset.card_filter_le _ _).trans ?_)
      simp [Finset.card_product]
    have hright : (smallLeaves l 2).card * ((smallLeaves l 6).card * (smallLeaves l 2).card) ≤
        P ^ 3 := by
      calc _ ≤ P * (P * P) := Nat.mul_le_mul (hsmall_le 2)
            (Nat.mul_le_mul (hsmall_le 6) (hsmall_le 2))
        _ = P ^ 3 := by ring
    omega
  have hI2 : I₂.card ≤ 9 * P ^ 3 := by
    have hcardI₂_eq : I₂.card = 9 * ((smallLeaves l 2).card * (smallLeaves l 2).card) := by
      simp [I₂, Finset.card_product]
    have hright : (smallLeaves l 2).card * (smallLeaves l 2).card ≤ P ^ 3 :=
      (Nat.mul_le_mul (hsmall_le 2) (hsmall_le 2)).trans hP2_le_cube
    omega
  have hI3 : I₃.card ≤ 9 * P ^ 3 := by
    have hcardI₃_eq : I₃.card = 9 * (smallLeaves l 4).card := by simp [I₃,
      Finset.card_product]
    have hright : (smallLeaves l 4).card ≤ P ^ 3 := (hsmall_le 4).trans hP_le_cube
    omega
  have hI4 : I₄.card ≤ P ^ 3 := by
    have hcardI₄_eq : I₄.card = (smallLeaves l 2).card * ((smallLeaves l 2).card *
        (smallLeaves l 2).card) := by simp [I₄, Finset.card_product]
    calc I₄.card = _ := hcardI₄_eq
      _ ≤ P * (P * P) := Nat.mul_le_mul (hsmall_le 2)
          (Nat.mul_le_mul (hsmall_le 2) (hsmall_le 2))
      _ = P ^ 3 := by ring
  have hI5 : I₅.card ≤ 9 * P ^ 3 := by
    have hcardI₅_eq : I₅.card = 9 * (smallLeaves l 2).card := by simp [I₅,
      Finset.card_product]
    have hright : (smallLeaves l 2).card ≤ P ^ 3 := (hsmall_le 2).trans hP_le_cube
    omega
  have hI6 : I₆.card = 3 * (3 ^ (l + 1)) ^ 2 := by
    simp [I₆, card_leaf3, sq]
  have hI7 : I₇.card ≤ 9 * P ^ 3 := by
    have hcardI₇_eq : I₇.card = 9 * (smallLeaves l 2).card := by simp [I₇,
      Finset.card_product]
    have hright : (smallLeaves l 2).card ≤ P ^ 3 := (hsmall_le 2).trans hP_le_cube
    omega
  have hsum_I : I₁.card + I₂.card + I₃.card + I₄.card + I₅.card + I₆.card +
      I₇.card ≤
      goodEvent3QuadCount l := by
    unfold goodEvent3QuadCount; dsimp only [P] at hI1 hI2 hI3 hI4 hI5 hI7; omega
  have hunion : ∀ X Y : Finset (Tree3 α (l + 1)),
      ∑ ω ∈ X ∪ Y, ν ω ≤ (∑ ω ∈ X, ν ω) + ∑ ω ∈ Y, ν ω :=
    fun X Y => sum_union_le_of_nonneg hν_nn
  calc ∑ ω ∈ Finset.univ \ goodEvent3 T E_3 l s δ, ν ω
      ≤ ∑ ω ∈ B_E3 ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ B₇, ν ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ => hν_nn ω
    _ ≤ (∑ ω ∈ B_E3, ν ω) + (∑ ω ∈ B₁, ν ω) + (∑ ω ∈ B₂, ν ω) +
        (∑ ω ∈ B₃, ν ω) +
        (∑ ω ∈
          B₄, ν ω) + (∑ ω ∈ B₅, ν ω) + (∑ ω ∈ B₆, ν ω) +
          (∑ ω ∈ B₇, ν ω) := by
        linarith [hunion (B_E3 ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) B₇,
          hunion (B_E3 ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) B₆,
          hunion (B_E3 ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄) B₅,
          hunion (B_E3 ∪ B₁ ∪ B₂ ∪ B₃) B₄,
          hunion (B_E3 ∪ B₁ ∪ B₂) B₃,
          hunion (B_E3 ∪ B₁) B₂,
          hunion B_E3 B₁]
    _ ≤ ((Finset.univ \ E_3).card : ℝ) / ((Fintype.card α : ℝ) ^ 3) +
        ((I₁.card + I₂.card + I₃.card + I₄.card + I₅.card + I₆.card +
          I₇.card : ℕ) : ℝ) *
          Real.exp (-(δ * Real.log s)) := by
        push_cast; linarith [hBE3, hB1, hB2, hB3, hB4, hB5, hB6, hB7]
    _ ≤ ((Finset.univ \ E_3).card : ℝ) / ((Fintype.card α : ℝ) ^ 3) +
        (goodEvent3QuadCount l : ℝ) * Real.exp (-(δ * Real.log s)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_I)
          (Real.exp_pos _).le)

/-- Clipping inequality on `goodEvent3`: given `ε`-approximate maximizers `S_0, S_1, S_2` of
size `≤ 2` for the three children, clipping any `A` of size `≤ 2` to `B_0 = S_0 ⊔ S_1 ⊔ S_2`
decreases `scoreAt` for `outTriple T · a` by at most `3 * ε + δ`. -/
lemma clip_score_ge (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (E_3 : Finset (Fin 3 → α)) {l : ℕ} {s lam δ ε : ℝ}
    (ω : Tree3 α (l + 1)) (hgood : ω ∈ goodEvent3 T E_3 l s δ)
    (S : Fin 3 → Finset (Leaf3 l)) (hScard : ∀ b, (S b).card ≤ 2)
    (hSapprox : ∀ b, pMaxAt s lam (root3 T) (child3 ω b) - ε ≤
      scoreAt s lam (root3 T) (S b) (child3 ω b))
    (a : Fin 3) (A : Finset (Leaf3 (l + 1))) (hA : A.card ≤ 2) :
    let B0 := embedChildLeaves 0 (S 0) ∪ embedChildLeaves 1 (S 1) ∪ embedChildLeaves 2 (S 2)
    scoreAt s lam (fun u => outTriple T u a) A ω ≤
      scoreAt s lam (fun u => outTriple T u a) (A ∩ B0) ω + (3 * ε + δ) := by
  intro B0
  classical
  let A' := A ∩ B0
  let C := A \ B0
  have hA'_sub : A' ⊆ B0 := Finset.inter_subset_right
  have hdisAC : Disjoint A' C := disjoint_left.mpr fun x hmem_left hmem_right =>
    (Finset.mem_sdiff.mp hmem_right).2 (Finset.mem_inter.mp hmem_left).2
  have hAeq : A' ∪ C = A := by ext x; by_cases hx : x ∈ B0 <;> simp [A', C, hx]
  have hA'_le : A'.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hA
  have hC_le : C.card ≤ 2 := (Finset.card_le_card Finset.sdiff_subset).trans hA
  have hB0_le : B0.card ≤ 6 := by
    have hinj (b : Fin 3) : (embedChildLeaves b (S b)).card = (S b).card :=
      Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    calc B0.card ≤ (embedChildLeaves 0 (S 0) ∪ embedChildLeaves 1 (S 1)).card +
          (embedChildLeaves 2 (S 2)).card := Finset.card_union_le _ _
      _ ≤ (embedChildLeaves 0 (S 0)).card + (embedChildLeaves 1 (S 1)).card +
          (embedChildLeaves 2 (S 2)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 + 2 + 2 := by rw [hinj 0, hinj 1, hinj 2]; have := hScard 0; have := hScard 1
                          have := hScard 2; omega
      _ = 6 := by norm_num
  have hclip_sub := (Finset.mem_filter.mp hgood).2.2.1 a A'
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'_le⟩) B0
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0_le⟩) C
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_le⟩) hA'_sub
  dsimp only at hclip_sub
  -- Convert `(u, leafSub A', leafSub C)` into `(u, leafSub A)` and `(M0, leafSub B0, leafSub C)`
  -- into `(M0, leafSub (B0 ∪ C))`.
  have hH_uAC : hN s (unif3 α (l + 1)) (fun u => (outTriple T u a, leafSub A' u, leafSub C u)) ω =
      hN s (unif3 α (l + 1)) (fun u => (outTriple T u a, leafSub A u)) ω := by
    have hbox : fibreAt (fun u => (outTriple T u a, leafSub A' u, leafSub C u)) ω =
        fibreAt (fun u => (outTriple T u a, leafSub A u)) ω := by
      ext u
      simp only [mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
      constructor
      · rintro ⟨hmem_left, hmem_right, hthird⟩
        refine ⟨hmem_left, fun j hj => ?_⟩
        rw [← hAeq] at hj
        rcases Finset.mem_union.mp hj with hj1 | hj2
        · exact hmem_right j hj1
        · exact hthird j hj2
      · rintro ⟨hmem_left, hmem_right⟩
        exact ⟨hmem_left, fun j hj => hmem_right j (Finset.inter_subset_left hj),
          fun j hj => hmem_right j (Finset.sdiff_subset hj)⟩
    unfold hN surprisal fibreMass; rw [hbox]
  have hH_MBC : hN s (unif3 α (l + 1)) (fun u => (inTriple T u, leafSub B0 u, leafSub C u)) ω =
      hN s (unif3 α (l + 1)) (fun u => (inTriple T u, leafSub (B0 ∪ C) u)) ω := by
    have hbox : fibreAt (fun u => (inTriple T u, leafSub B0 u, leafSub C u)) ω =
        fibreAt (fun u => (inTriple T u, leafSub (B0 ∪ C) u)) ω := by
      ext u
      simp only [mem_fibreAt, Prod.mk.injEq, leafSub_eq_iff]
      constructor
      · rintro ⟨hmem_left, hmem_right, hthird⟩
        exact ⟨hmem_left, fun j hj => by
          rcases Finset.mem_union.mp hj with h | h
          · exact hmem_right j h
          · exact hthird j h⟩
      · rintro ⟨hmem_left, hmem_right⟩
        exact ⟨hmem_left, fun j hj => hmem_right j (Finset.mem_union_left _ hj),
          fun j hj => hmem_right j (Finset.mem_union_right _ hj)⟩
    unfold hN surprisal fibreMass; rw [hbox]
  rw [hH_uAC, hH_MBC] at hclip_sub
  -- Express `hN(leafSub J)` as `|J| * log_s |α|`.
  have hH_leaf (J : Finset (Leaf3 (l + 1))) :
      hN s (unif3 α (l + 1)) (leafSub J) ω =
        (J.card : ℝ) * (Real.log (Fintype.card α : ℝ) / Real.log s) := by
    unfold hN surprisal
    rw [fibreMass_unif3_leafSub hne J ω, Real.log_pow, Real.log_inv]
    ring
  have hcard_A : (A.card : ℝ) = (A'.card : ℝ) + (C.card : ℝ) := by
    have := Finset.card_union_of_disjoint hdisAC
    rw [hAeq] at this; exact_mod_cast this
  have hdisBC : Disjoint B0 C :=
    disjoint_left.mpr fun j hjB hjC => (Finset.mem_sdiff.mp hjC).2 hjB
  have hcard_BC : ((B0 ∪ C).card : ℝ) = (B0.card : ℝ) + (C.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdisBC
  -- Hence `iN(u; A) - iN(u; A') ≤ iN(M0; B0 ∪ C) - iN(M0; B0) + δ`.
  have hi_diff : iN s (unif3 α (l + 1)) (fun u => outTriple T u a) (leafSub A) ω -
      iN s (unif3 α (l + 1)) (fun u => outTriple T u a) (leafSub A') ω ≤
      iN s (unif3 α (l + 1)) (inTriple T) (leafSub (B0 ∪ C)) ω -
      iN s (unif3 α (l + 1)) (inTriple T) (leafSub B0) ω + δ := by
    rw [iN_eq_hN, iN_eq_hN, iN_eq_hN, iN_eq_hN,
      hH_leaf A, hH_leaf A', hH_leaf (B0 ∪ C), hH_leaf B0, hcard_A, hcard_BC]
    linarith
  -- Decompose `iN(M0; B0 ∪ C) - iN(M0; B0)` across the 3 children using `iN_inTriple_leafSub`.
  have hresB (b : Fin 3) : restrictChildLeaves b B0 = S b := by
    ext j
    rw [mem_restrictChildLeaves]
    let x : Leaf3 (l + 1) := (b, j)
    change x ∈ embedChildLeaves 0 (S 0) ∪ embedChildLeaves 1 (S 1) ∪
      embedChildLeaves 2 (S 2) ↔ j ∈ S b
    rw [Finset.mem_union, Finset.mem_union, mem_embedChildLeaves, mem_embedChildLeaves,
      mem_embedChildLeaves]
    fin_cases b <;> simp [x]
  have hresBC (b : Fin 3) :
      restrictChildLeaves b (B0 ∪ C) = S b ∪ restrictChildLeaves b C := by
    ext j
    rw [mem_restrictChildLeaves]
    let x : Leaf3 (l + 1) := (b, j)
    change x ∈ B0 ∪ C ↔ j ∈ S b ∪ restrictChildLeaves b C
    rw [Finset.mem_union (s := B0), Finset.mem_union (s := S b), ← hresB b]
    exact Iff.or (mem_restrictChildLeaves b B0 j).symm (mem_restrictChildLeaves b C j).symm
  have hdis_child (b : Fin 3) : Disjoint (S b) (restrictChildLeaves b C) :=
    disjoint_left.mpr fun j hjS hjC => by
      have hB0_mem : ((b, j) : Leaf3 (l + 1)) ∈ B0 := by
        rw [← hresB b] at hjS; exact (mem_restrictChildLeaves b B0 j).mp hjS
      have hC_mem : ((b, j) : Leaf3 (l + 1)) ∈ C := (mem_restrictChildLeaves b C j).mp hjC
      exact disjoint_left.mp hdisBC hB0_mem hC_mem
  have hchild_le (b : Fin 3) :
      iN s (unif3 α l) (root3 T) (leafSub (restrictChildLeaves b (B0 ∪ C))) (child3 ω b) -
      iN s (unif3 α l) (root3 T) (leafSub (restrictChildLeaves b B0)) (child3 ω b) ≤
        lam * ((restrictChildLeaves b C).card : ℝ) + ε := by
    rw [hresBC b, hresB b]
    have hmem_left := scoreAt_le_pMaxAt s lam (root3 T) (S b ∪
      restrictChildLeaves b C) (child3 ω b)
    have hSapproxSpec := hSapprox b
    have hcard_u : ((S b ∪ restrictChildLeaves b C).card : ℝ) =
        ((S b).card : ℝ) + ((restrictChildLeaves b C).card : ℝ) := by
      exact_mod_cast Finset.card_union_of_disjoint (hdis_child b)
    unfold scoreAt at hmem_left hSapproxSpec
    rw [hcard_u] at hmem_left
    linarith
  have hM0_diff : iN s (unif3 α (l + 1)) (inTriple T) (leafSub (B0 ∪ C)) ω -
      iN s (unif3 α (l + 1)) (inTriple T) (leafSub B0) ω ≤ lam * (C.card : ℝ) + 3 * ε := by
    rw [iN_inTriple_leafSub hne T s (B0 ∪ C) ω, iN_inTriple_leafSub hne T s B0 ω,
      Fin.sum_univ_three, Fin.sum_univ_three]
    have hCsum : ((restrictChildLeaves 0 C).card : ℝ) + ((restrictChildLeaves 1 C).card : ℝ) +
        ((restrictChildLeaves 2 C).card : ℝ) = (C.card : ℝ) := by
      exact_mod_cast card_restrictChildLeaves_sum C
    rw [← hCsum]
    linarith [hchild_le 0, hchild_le 1, hchild_le 2]
  unfold scoreAt
  rw [hcard_A]
  linarith

/-- Two-output subadditivity on `goodEvent3`: for any `a ≠ b` and `A₁, A₂` of size `≤ 2`,
`iN(u_a; A₁) + iN(u_b; A₂) ≤ iN(M0; A₁ ∪ A₂) + 2 δ`. -/
lemma pair_subadd_on_good (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → α)) {l : ℕ} {s δ : ℝ}
    (ω : Tree3 α (l + 1)) (hgood : ω ∈ goodEvent3 T E_3 l s δ)
    {a b : Fin 3} (hab : a ≠ b) (A₁ A₂ : Finset (Leaf3 (l + 1)))
    (hA₁ : A₁.card ≤ 2) (hA₂ : A₂.card ≤ 2) :
    iN s (unif3 α (l + 1)) (fun u => outTriple T u a) (leafSub A₁) ω +
      iN s (unif3 α (l + 1)) (fun u => outTriple T u b) (leafSub A₂) ω ≤
      iN s (unif3 α (l + 1)) (inTriple T) (leafSub (A₁ ∪ A₂)) ω + 2 * δ := by
  classical
  have hfilter := (Finset.mem_filter.mp hgood).2.2.2.1 a b A₁
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₁⟩) A₂
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₂⟩)
  have hU_le : (A₁ ∪ A₂).card ≤ 4 := (Finset.card_union_le A₁ A₂).trans (by omega)
  have hfilter' := (Finset.mem_filter.mp hgood).2.2.2.2.1 a b (A₁ ∪ A₂)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_le⟩)
  dsimp only at hfilter hfilter'
  have hH_u (c : Fin 3) : hN s (unif3 α (l + 1)) (fun u => outTriple T u c) ω =
      Real.log (Fintype.card α : ℝ) / Real.log s := by
    unfold hN surprisal; rw [fibreMass_unif3_outAt hne T hTeq c ω, Real.log_inv, neg_neg]
  have hH_pair : hN s (unif3 α (l + 1)) (fun u => (outTriple T u a, outTriple T u b)) ω =
      2 * (Real.log (Fintype.card α : ℝ) / Real.log s) := by
    unfold hN surprisal; rw [fibreMass_unif3_outPair hne T hab ω, Real.log_pow, Real.log_inv]; ring
  have hH_leaf (J : Finset (Leaf3 (l + 1))) :
      hN s (unif3 α (l + 1)) (leafSub J) ω =
        (J.card : ℝ) * (Real.log (Fintype.card α : ℝ) / Real.log s) := by
    unfold hN surprisal; rw [fibreMass_unif3_leafSub hne J ω, Real.log_pow, Real.log_inv]; ring
  have hcard : ((A₁ ∪ A₂).card : ℝ) + ((A₁ ∩ A₂).card : ℝ) =
      (A₁.card : ℝ) + (A₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A₁ A₂
  rw [iN_eq_hN, iN_eq_hN, iN_eq_hN, hH_u a, hH_u b, hH_leaf A₁, hH_leaf A₂,
    hH_leaf (A₁ ∪ A₂)]
  rw [hH_leaf (A₁ ∩ A₂)] at hfilter
  rw [hH_pair] at hfilter'
  have hcard_m := congrArg (· * (Real.log (Fintype.card α : ℝ) / Real.log s)) hcard
  linarith [hfilter, hfilter', hcard_m]

/-- Three-output subadditivity with multiplicity penalty on `goodEvent3`: `∑_a scoreAt(u_a,
A_a) + lam * (∑_a |A_a| - |A₀ ∪ A₁ ∪ A₂|) ≤ ∑_b pMaxAt(x_b) + 2 δ`. -/
lemma triple_subadd_on_good (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → α)) {l : ℕ} {s lam δ : ℝ}
    (ω : Tree3 α (l + 1)) (hgood : ω ∈ goodEvent3 T E_3 l s δ)
    (A : Fin 3 → Finset (Leaf3 (l + 1))) (hA : ∀ a, (A a).card ≤ 2) :
    (∑ a : Fin 3, scoreAt s lam (fun u => outTriple T u a) (A a) ω) +
      lam * (((A 0).card + (A 1).card + (A 2).card : ℝ) - ((A 0 ∪ A 1 ∪ A 2).card : ℝ)) ≤
      (∑ b : Fin 3, pMaxAt s lam (root3 T) (child3 ω b)) + 2 * δ := by
  classical
  have hfilter := (Finset.mem_filter.mp hgood).2.2.2.1 0 1 (A 0)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA 0⟩) (A 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA 1⟩)
  have hfilter' := (Finset.mem_filter.mp hgood).2.2.2.2.2.1 (A 0)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA 0⟩) (A 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA 1⟩) (A 2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA 2⟩)
  dsimp only at hfilter hfilter'
  have hH_u (c : Fin 3) : hN s (unif3 α (l + 1)) (fun u => outTriple T u c) ω =
      Real.log (Fintype.card α : ℝ) / Real.log s := by
    unfold hN surprisal; rw [fibreMass_unif3_outAt hne T hTeq c ω, Real.log_inv, neg_neg]
  have hH_M0 : hN s (unif3 α (l + 1)) (inTriple T) ω =
      3 * (Real.log (Fintype.card α : ℝ) / Real.log s) := by
    have hbox : fibreAt (inTriple T) ω = fibreAt (outTriple T) ω := by
      ext u; simp [fibreAt, outTriple]
    unfold hN surprisal fibreMass; rw [hbox]
    change -Real.log (fibreMass (unif3 α (l + 1)) (outTriple T) ω) / Real.log s = _
    rw [fibreMass_unif3_outTriple hne T ω, Real.log_pow, Real.log_inv]; ring
  have hH_leaf (J : Finset (Leaf3 (l + 1))) :
      hN s (unif3 α (l + 1)) (leafSub J) ω =
        (J.card : ℝ) * (Real.log (Fintype.card α : ℝ) / Real.log s) := by
    unfold hN surprisal; rw [fibreMass_unif3_leafSub hne J ω, Real.log_pow, Real.log_inv]; ring
  have hc01 : ((A 0 ∪ A 1).card : ℝ) + ((A 0 ∩ A 1).card : ℝ) =
      ((A 0).card : ℝ) + ((A 1).card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter (A 0) (A 1)
  have hc012 : ((A 0 ∪ A 1 ∪ A 2).card : ℝ) + (((A 0 ∪ A 1) ∩ A 2).card : ℝ) =
      ((A 0 ∪ A 1).card : ℝ) + ((A 2).card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter (A 0 ∪ A 1) (A 2)
  have hi_sum : (∑ a : Fin 3, iN s (unif3 α (l + 1)) (fun u =>
      outTriple T u a) (leafSub (A a)) ω) ≤
      iN s (unif3 α (l + 1)) (inTriple T) (leafSub (A 0 ∪ A 1 ∪ A 2)) ω + 2 * δ := by
    rw [Fin.sum_univ_three, iN_eq_hN, iN_eq_hN, iN_eq_hN, iN_eq_hN,
      hH_u 0, hH_u 1, hH_u 2, hH_M0,
      hH_leaf (A 0), hH_leaf (A 1), hH_leaf (A 2), hH_leaf (A 0 ∪ A 1 ∪ A 2)]
    rw [hH_leaf (A 0 ∩ A 1)] at hfilter
    rw [hH_leaf ((A 0 ∪ A 1) ∩ A 2)] at hfilter'
    have hcm1 := congrArg (· * (Real.log (Fintype.card α : ℝ) / Real.log s)) hc01
    have hcm2 := congrArg (· * (Real.log (Fintype.card α : ℝ) / Real.log s)) hc012
    linarith [hfilter, hfilter', hcm1, hcm2]
  have hM0_le : iN s (unif3 α (l + 1)) (inTriple T) (leafSub (A 0 ∪ A 1 ∪ A 2)) ω -
      lam * ((A 0 ∪ A 1 ∪ A 2).card : ℝ) ≤
      ∑ b : Fin 3, pMaxAt s lam (root3 T) (child3 ω b) := by
    rw [iN_inTriple_leafSub hne T s (A 0 ∪ A 1 ∪ A 2) ω, Fin.sum_univ_three,
      Fin.sum_univ_three]
    have hcs : ((restrictChildLeaves 0 (A 0 ∪ A 1 ∪ A 2)).card : ℝ) +
        ((restrictChildLeaves 1 (A 0 ∪ A 1 ∪ A 2)).card : ℝ) +
        ((restrictChildLeaves 2 (A 0 ∪ A 1 ∪ A 2)).card : ℝ) =
        ((A 0 ∪ A 1 ∪ A 2).card : ℝ) := by
      exact_mod_cast card_restrictChildLeaves_sum (A 0 ∪ A 1 ∪ A 2)
    have hlam_zero := scoreAt_le_pMaxAt s lam (root3 T) (restrictChildLeaves 0 (A 0 ∪
      A 1 ∪ A 2))
      (child3 ω 0)
    have hmem_filter_left' := scoreAt_le_pMaxAt s lam (root3 T) (restrictChildLeaves 1 (A 0 ∪
      A 1 ∪ A 2))
      (child3 ω 1)
    have hmem_filter_right' := scoreAt_le_pMaxAt s lam (root3 T) (restrictChildLeaves 2 (A 0 ∪
      A 1 ∪ A 2))
      (child3 ω 2)
    unfold scoreAt at hlam_zero hmem_filter_left' hmem_filter_right'
    rw [← hcs]
    linarith
  rw [Fin.sum_univ_three]
  unfold scoreAt
  rw [Fin.sum_univ_three] at hi_sum
  linarith

end SubadditivityAndGoodEvent

end TripleSums
