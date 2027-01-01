/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.ExceptionalMass

/-!
We bound the effect of resampling a leaf or a negative label on the clipped score. (Section 5
of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section BinaryTreeParameters

/-- Upper bound on the number of leaves of an alphabet with exponent `a`. -/
noncomputable def leafLimit (a : ℝ) : ℕ := Nat.floor ((a + 0.02) / 0.8)

/-- Number of bijections `k = 2^(m₁ + m₂) + 1`. -/
noncomputable def tree2K (a₁ a₂ : ℝ) : ℕ := 2 ^ (leafLimit a₁ + leafLimit a₂) + 1

/-- Horizon height `L = 20 * k * ⌈a₁ + a₂ + 2⌉`. -/
noncomputable def tree2Height (a₁ a₂ : ℝ) : ℕ :=
  20 * tree2K a₁ a₂ * Nat.ceil (a₁ + a₂ + 2)

/-- Density exponent `ε_L = 1 / (10^5 * k * (2^L + 1))`. -/
noncomputable def tree2Eps (a₁ a₂ : ℝ) : ℝ :=
  (1 : ℝ) / (10 ^ 5 * (tree2K a₁ a₂ : ℝ) * ((2 ^ tree2Height a₁ a₂ + 1 : ℕ) : ℝ))

/-- Resampling constant `C₀ = (16 * k^2 * 2^(2^L))^3`. -/
noncomputable def tree2C0 (a₁ a₂ : ℝ) : ℝ :=
  ((16 * (tree2K a₁ a₂) ^ 2 * 2 ^ (2 ^ tree2Height a₁ a₂) : ℕ) : ℝ) ^ 3

lemma tree2K_ge_two (a₁ a₂ : ℝ) : 2 ≤ tree2K a₁ a₂ := by
  unfold tree2K; have := Nat.one_le_pow (leafLimit a₁ + leafLimit a₂) 2 (by decide); omega

lemma tree2Height_pos {a₁ a₂ : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) : 1 ≤
    tree2Height a₁ a₂ := by
  unfold tree2Height
  have hk := tree2K_ge_two a₁ a₂
  have hc : 1 ≤ Nat.ceil (a₁ + a₂ + 2) := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (by linarith)).ne'
  nlinarith

lemma tree2Eps_pos (a₁ a₂ : ℝ) : 0 < tree2Eps a₁ a₂ := by
  unfold tree2Eps
  have hk : (0 : ℝ) < (tree2K a₁ a₂ : ℝ) := by
      exact_mod_cast (by have := tree2K_ge_two a₁ a₂; omega : 0 < tree2K a₁ a₂)
  positivity

lemma tree2C0_ge_one (a₁ a₂ : ℝ) : 1 ≤ tree2C0 a₁ a₂ := by
  unfold tree2C0
  have htree2K_one : 1 ≤ 16 * (tree2K a₁ a₂) ^ 2 * 2 ^ (2 ^ tree2Height a₁ a₂) := by
    have hk := tree2K_ge_two a₁ a₂
    have hp := Nat.one_le_pow (2 ^ tree2Height a₁ a₂) 2 (by decide)
    nlinarith
  have h1R : (1 : ℝ) ≤
      ((16 * (tree2K a₁ a₂) ^ 2 * 2 ^ (2 ^ tree2Height a₁ a₂) : ℕ) : ℝ) := by
    exact_mod_cast htree2K_one
  exact one_le_pow₀ h1R

end BinaryTreeParameters

section ScoresAndClipping

variable {G : Type*} [DecidableEq G]

/-- Penalized mutual-information score on `ValidTree2`: `iK(root; X_J) - 0.8 * |J|`. -/
noncomputable def scoreTree2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) (j : Bool) (l : ℕ) (σ : Shape2 k l)
    (J : Finset (Leaf2 l)) (t : ↥(ValidTree2 hEsub π j l σ)) : ℝ :=
  iK K (nuTree hEsub π j l σ) (fun u => root2 hEsub π u.val) (fun u => leafSub2 J u.val) t -
    (0.8 : ℝ) * (J.card : ℝ)

/-- Pointwise maximum score on `ValidTree2`. -/
noncomputable def pMaxTree2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) (j : Bool) (l : ℕ) (σ : Shape2 k l)
    (t : ↥(ValidTree2 hEsub π j l σ)) : ℝ :=
  (Finset.univ : Finset (Finset (Leaf2 l))).sup' Finset.univ_nonempty
    fun J => scoreTree2 hEsub π K j l σ J t

/-- Chosen exact maximizer of `scoreTree2`. -/
noncomputable def exactMaxTree2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) (j : Bool) (l : ℕ) (σ : Shape2 k l)
    (t : ↥(ValidTree2 hEsub π j l σ)) : Finset (Leaf2 l) :=
  Classical.choose
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun J : Finset (Leaf2 l) => scoreTree2 hEsub π K j l σ J t))

lemma scoreTree2_le_pMaxTree2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) (j : Bool) (l : ℕ) (σ : Shape2 k l)
    (J : Finset (Leaf2 l)) (t : ↥(ValidTree2 hEsub π j l σ)) :
    scoreTree2 hEsub π K j l σ J t ≤ pMaxTree2 hEsub π K j l σ t :=
  Finset.le_sup' (fun J => scoreTree2 hEsub π K j l σ J t) (Finset.mem_univ J)

lemma scoreTree2_exactMax {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) (j : Bool) (l : ℕ) (σ : Shape2 k l)
    (t : ↥(ValidTree2 hEsub π j l σ)) :
    scoreTree2 hEsub π K j l σ (exactMaxTree2 hEsub π K j l σ t) t =
      pMaxTree2 hEsub π K j l σ t :=
  (Classical.choose_spec
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun J : Finset (Leaf2 l) => scoreTree2 hEsub π K j l σ J t))).2.symm

lemma scoreTree2_empty {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    (K : ℕ) (j : Bool) (l : ℕ) (σ : Shape2 k l) (t : ↥(ValidTree2 hEsub π j l σ)) :
    scoreTree2 hEsub π K j l σ ∅ t = 0 := by
  classical
  unfold scoreTree2
  rw [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, iK_eq_hK]
  have hboxE : fibreAt (fun u : ↥(ValidTree2 hEsub π j l σ) => leafSub2 ∅ u.val) t =
      Finset.univ := by
    ext u; simp only [mem_fibreAt, Finset.mem_univ, iff_true]
    funext ⟨idx, hidx⟩; exact absurd hidx (Finset.notMem_empty _)
  have hboxP : fibreAt (fun u : ↥(ValidTree2 hEsub π j l σ) =>
      (root2 hEsub π u.val, leafSub2 ∅ u.val)) t =
      fibreAt (fun u : ↥(ValidTree2 hEsub π j l σ) => root2 hEsub π u.val) t := by
    ext u; simp only [mem_fibreAt, Prod.mk.injEq, and_iff_left_iff_imp]
    intro _; funext ⟨idx, hidx⟩; exact absurd hidx (Finset.notMem_empty _)
  have hhK_eq : hK K (nuTree hEsub π j l σ) (fun u => leafSub2 ∅ u.val) t = 0 := by
    unfold hK surprisal fibreMass
    rw [hboxE, nuTree_sum hEne hEsub hk π j l σ, Real.log_one, neg_zero, zero_div]
  have hp : hK K (nuTree hEsub π j l σ) (fun u => (root2 hEsub π u.val, leafSub2 ∅ u.val)) t =
      hK K (nuTree hEsub π j l σ) (fun u => root2 hEsub π u.val) t := by
    unfold hK surprisal fibreMass; rw [hboxP]
  rw [hhK_eq, hp]; ring

lemma pMaxTree2_nonneg {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    (K : ℕ) (j : Bool) (l : ℕ) (σ : Shape2 k l) (t : ↥(ValidTree2 hEsub π j l σ)) :
    0 ≤ pMaxTree2 hEsub π K j l σ t := by
  rw [← scoreTree2_empty hEne hEsub hk π K j l σ t]
  exact scoreTree2_le_pMaxTree2 hEsub π K j l σ ∅ t

lemma iK_le_hK_fst {Ω β γ : Type*} [Fintype Ω] [DecidableEq β] [DecidableEq γ] {K :
    ℕ} (hK2 : 2 ≤ K)
    {ν : Ω → ℝ} (hν : ∀ w, 0 < ν w) (f : Ω → β) (g : Ω → γ) (w : Ω) :
    iK K ν f g w ≤ hK K ν f w := by
  classical
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hsub : fibreAt (fun u => (f u, g u)) w ⊆ fibreAt g w := fun u hu =>
    (mem_fibreAt g w u).mpr (Prod.mk.inj ((mem_fibreAt (fun u => (f u, g u)) w u).mp hu)).2
  have hv_le : fibreMass ν (fun u => (f u, g u)) w ≤ fibreMass ν g w :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => (hν u).le
  have hv_pos : 0 < fibreMass ν (fun u => (f u, g u)) w := fibreMass_pos hν _ w
  have hsurp : surprisal ν g w ≤ surprisal ν (fun u => (f u, g u)) w := by
    unfold surprisal; linarith [Real.log_le_log hv_pos hv_le]
  rw [iK_eq_hK]; unfold hK
  have : surprisal ν g w / Real.log (K : ℝ) ≤
      surprisal ν (fun u => (f u, g u)) w / Real.log (K : ℝ) :=
    div_le_div_of_nonneg_right hsurp hlogK.le
  linarith

lemma pMaxTree2_le_hK_root {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'')
    {K : ℕ} (hK2 : 2 ≤ K) (j : Bool) (l : ℕ) (σ : Shape2 k l)
    (t : ↥(ValidTree2 hEsub π j l σ)) :
    pMaxTree2 hEsub π K j l σ t ≤
      hK K (nuTree hEsub π j l σ) (fun u => root2 hEsub π u.val) t := by
  rw [← scoreTree2_exactMax hEsub π K j l σ t]
  unfold scoreTree2
  have hi := iK_le_hK_fst hK2 (nuTree_pos hEne hEsub hk π j l σ)
    (fun u => root2 hEsub π u.val) (fun u => leafSub2 (exactMaxTree2 hEsub π K j l σ t) u.val) t
  have hnn : (0 : ℝ) ≤ (0.8 : ℝ) * ((exactMaxTree2 hEsub π K j l σ t).card : ℝ) := by
      positivity
  linarith

/-- Top-level score `scoreTop2` for output `(b, i)` on `ValidPair2`. -/
noncomputable def scoreTop2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (b : Bool) (i : Fin k) (J : Finset (Leaf2 (l + 1)))
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : ℝ :=
  iK K (nuTop hEsub π l σ₁ σ₂) (outAtTop hEsub π b i) (leafPair2 J) p -
    (0.8 : ℝ) * (J.card : ℝ)

/-- Exact identity `scoreTop2 b i J p = scoreTree2 b (l + 1) (i, σ₁,
  σ₂) J (pairToNode i b p)`.
-/
lemma scoreTop2_eq_scoreTree2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k →
      Equiv.Perm ↥E'') (K : ℕ) {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (b : Bool) (i : Fin k) (J : Finset (Leaf2 (l + 1)))
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    scoreTop2 hEsub π K b i J p =
      scoreTree2 hEsub π K b (l + 1) (i, σ₁,
        σ₂) J (pairToNode hEsub π l σ₁ σ₂ i b p) := by
  classical
  let e := pairToNode hEsub π l σ₁ σ₂ i b
  have hleft : fibreMass (nuTop hEsub π l σ₁ σ₂) (outAtTop hEsub π b i) p =
      fibreMass (nuTree hEsub π b (l + 1) (i, σ₁, σ₂))
        (fun u => root2 hEsub π u.val) (e p) := by
    have hf : outAtTop hEsub π b i = fun q => root2 hEsub π (e q).val :=
      funext fun q => outAtTop_eq_root2_pairToNode hEsub π b i q
    rw [hf]; exact fibreMass_top_eq_fibreMass_node hEsub hk π i b (fun u => root2 hEsub π u.val) p
  have hleaf_box : ∀ q, leafPair2 J q = leafPair2 J p ↔
      leafSub2 J (e q).val = leafSub2 J (e p).val := by
    intro q
    rw [leafSub2_eq_iff]
    constructor
    · intro h x hmem
      have hleft := congrFun h ⟨x, hmem⟩
      rcases x with ⟨c, idx⟩
      cases b <;> cases c <;> exact hleft
    · intro h
      funext ⟨x, hmem⟩
      have hleft := h x hmem
      rcases x with ⟨c, idx⟩
      cases b <;> cases c <;> exact hleft
  have hright : fibreMass (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p =
      fibreMass (nuTree hEsub π b (l + 1) (i, σ₁, σ₂))
        (fun u => leafSub2 J u.val) (e p) := by
    have heq : fibreMass (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p =
        fibreMass (nuTop hEsub π l σ₁ σ₂) (fun q => leafSub2 J (e q).val) p := by
      unfold fibreMass; congr 1; ext q; simp only [mem_fibreAt, hleaf_box]
    rw [heq]
    exact fibreMass_top_eq_fibreMass_node hEsub hk π i b (fun u => leafSub2 J u.val) p
  have hthird : fibreMass (nuTop hEsub π l σ₁ σ₂) (fun q =>
      (outAtTop hEsub π b i q, leafPair2 J q)) p =
      fibreMass (nuTree hEsub π b (l + 1) (i, σ₁, σ₂))
        (fun u => (root2 hEsub π u.val, leafSub2 J u.val)) (e p) := by
    have heq : fibreMass (nuTop hEsub π l σ₁ σ₂) (fun q =>
        (outAtTop hEsub π b i q, leafPair2 J q)) p =
        fibreMass (nuTop hEsub π l σ₁ σ₂) (fun q =>
          (root2 hEsub π (e q).val, leafSub2 J (e q).val)) p := by
      unfold fibreMass; congr 1; ext q
      simp only [mem_fibreAt, Prod.mk.injEq, hleaf_box]
      rw [outAtTop_eq_root2_pairToNode hEsub π b i q, outAtTop_eq_root2_pairToNode hEsub π b i p]
    rw [heq]
    exact fibreMass_top_eq_fibreMass_node hEsub hk π i b
      (fun u => (root2 hEsub π u.val, leafSub2 J u.val)) p
  unfold scoreTop2 scoreTree2 iK pointwiseInfo surprisal
  rw [hleft, hright, hthird]

/-- Top-level maximum score `pMaxTop2 b i p = pMaxTree2 b (l + 1) (i, σ₁, σ₂) (pairToNode i b
p)`. -/
noncomputable def pMaxTop2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (b : Bool) (i : Fin k) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : ℝ :=
  pMaxTree2 hEsub π K b (l + 1) (i, σ₁, σ₂) (pairToNode hEsub π l σ₁ σ₂ i b p)

/-- Chosen exact maximizer for `pMaxTop2 b i p`. -/
noncomputable def exactMaxTop2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (b : Bool) (i : Fin k) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : Finset (Leaf2 (l + 1)) :=
  exactMaxTree2 hEsub π K b (l + 1) (i, σ₁, σ₂) (pairToNode hEsub π l σ₁ σ₂ i b p)

/-- Top-level score loss for bijection `i : Fin k`. -/
noncomputable def lossTop2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (i : Fin k) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : ℝ :=
  pMaxTree2 hEsub π K false l σ₁ (fstValid hEsub π p) +
    pMaxTree2 hEsub π K true l σ₂ (sndValid hEsub π p) -
    pMaxTop2 hEsub π K false i p - pMaxTop2 hEsub π K true i p

/-- Clipped maximizer `exactMaxTop2 b i p ∩ (S₁ ⊔ S₂)`. -/
noncomputable def clippedMaxTop2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (b : Bool) (i : Fin k) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : Finset (Leaf2 (l + 1)) :=
  let B₀ := embedLeaf2 false (exactMaxTree2 hEsub π K false l σ₁ (fstValid hEsub π p)) ∪
    embedLeaf2 true (exactMaxTree2 hEsub π K true l σ₂ (sndValid hEsub π p))
  exactMaxTop2 hEsub π K b i p ∩ B₀

/-- Unconditional lower bound on `lossTop2` using `mu2 ≥ |E''|⁻¹ ≥ (|W₁| |W₂|)⁻¹`. -/
lemma lossTop2_ge_uncond {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    {K : ℕ} (hK2 : 2 ≤ K) {a₁ a₂ : ℝ}
    (hW₁_le : (W₁.card : ℝ) ≤ (K : ℝ) ^ (a₁ + 0.01))
    (hW₂_le : (W₂.card : ℝ) ≤ (K : ℝ) ^ (a₂ + 0.01))
    (i : Fin k) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    -(2 * (a₁ + a₂ + 0.02)) ≤ lossTop2 hEsub π K i p := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have hW1pos : (0 : ℝ) < (W₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)
  have hW2pos : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)
  have hE_le : (E''.card : ℝ) ≤ (K : ℝ) ^ (a₁ + a₂ + 0.02) := by
    have hcardE_le : (E''.card : ℝ) ≤ (W₁.card : ℝ) * (W₂.card : ℝ) := by
      exact_mod_cast (by simpa [Finset.card_product] using Finset.card_le_card hEsub :
        E''.card ≤ W₁.card * W₂.card)
    calc (E''.card : ℝ) ≤ (W₁.card : ℝ) * (W₂.card : ℝ) := hcardE_le
      _ ≤ (K : ℝ) ^ (a₁ + 0.01) * (K : ℝ) ^ (a₂ + 0.01) :=
          mul_le_mul hW₁_le hW₂_le hW2pos.le (by positivity)
      _ = (K : ℝ) ^ ((a₁ + 0.01) + (a₂ + 0.01)) := (Real.rpow_add hKpos _ _).symm
      _ = (K : ℝ) ^ (a₁ + a₂ + 0.02) := by ring_nf
  have hroot_ub : ∀ b : Bool, pMaxTop2 hEsub π K b i p ≤ a₁ + a₂ + 0.02 := by
    intro b
    have hle := pMaxTree2_le_hK_root hEne hEsub hk π hK2 b (l + 1) (i, σ₁, σ₂)
      (pairToNode hEsub π l σ₁ σ₂ i b p)
    refine hle.trans ?_
    unfold hK surprisal
    rw [fibreMass_tree_root hEne hEsub hk π b (l + 1) (i, σ₁, σ₂),
      ← outAtTop_eq_root2_pairToNode hEsub π b i p]
    have hdeg1 : (1 : ℝ) ≤ (deg2 E'' b (outAtTop hEsub π b i p) : ℝ) := by
      have hpos : 0 < deg2 E'' b (outAtTop hEsub π b i p) := by
        have hmem : ((outAtTop hEsub π false i p).val, (outAtTop hEsub π true i p).val) ∈ E'' :=
          (outPairTop hEsub π i p).prop
        cases b
        · exact (deg2_pos_of_mem hmem).1
        · exact (deg2_pos_of_mem hmem).2
      exact_mod_cast hpos
    have hmu_ge : (E''.card : ℝ)⁻¹ ≤ mu2 E'' b (outAtTop hEsub π b i p) := by
      unfold mu2; rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hdeg1 hEpos.le
    have hlog_ge : -Real.log (E''.card : ℝ) ≤ Real.log (mu2 E'' b (outAtTop hEsub π b i p)) :=
        by
      rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr hEpos) hmu_ge
    have hlogE : Real.log (E''.card : ℝ) ≤ (a₁ + a₂ + 0.02) * Real.log (K : ℝ) := by
      have h := Real.log_le_log hEpos hE_le
      rwa [Real.log_rpow hKpos] at h
    rw [div_le_iff₀ hlogK]; linarith
  have hnn1 := pMaxTree2_nonneg hEne hEsub hk π K false l σ₁ (fstValid hEsub π p)
  have hnn2 := pMaxTree2_nonneg hEne hEsub hk π K true l σ₂ (sndValid hEsub π p)
  unfold lossTop2; linarith [hroot_ub false, hroot_ub true]

/-- Maximizer cardinality bound `≤ leafLimit a₁` / `≤ leafLimit a₂` whenever `deg2 ≥
  θ |E''| /
|W_b|`. -/
lemma exactMaxTree2_card_le {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ : Shape2 k l}
    {K : ℕ} (hK2 : 2 ≤ K) {a₁ a₂ θ : ℝ} (hθ : 0 < θ)
    (hW₁_le : (W₁.card : ℝ) ≤ (K : ℝ) ^ (a₁ + 0.01))
    (hW₂_le : (W₂.card : ℝ) ≤ (K : ℝ) ^ (a₂ + 0.01))
    (hθ_lb : (K : ℝ) ^ (-(0.005 : ℝ)) ≤ θ)
    (j : Bool) (t : ↥(ValidTree2 hEsub π j l σ))
    (hdeg : θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ j).card : ℝ) ≤
      (deg2 E'' j (root2 hEsub π t.val) : ℝ)) :
    (exactMaxTree2 hEsub π K j l σ t).card ≤ if j then leafLimit a₂ else leafLimit a₁ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have hWpos : (0 : ℝ) < ((binaryAlphabet W₁ W₂ j).card : ℝ) := by
    cases j
    · exact Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)
    · exact Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)
  have hmu_ge : θ *
      ((binaryAlphabet W₁ W₂ j).card : ℝ)⁻¹ ≤ mu2 E'' j (root2 hEsub π t.val) :=
      by
    unfold mu2; rw [le_div_iff₀ hEpos]
    calc θ * ((binaryAlphabet W₁ W₂ j).card : ℝ)⁻¹ * (E''.card : ℝ)
        = θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ j).card : ℝ) := by ring
      _ ≤ (deg2 E'' j (root2 hEsub π t.val) : ℝ) := hdeg
  have ha_ub : hK K (nuTree hEsub π j l σ) (fun u => root2 hEsub π u.val) t ≤
      (if j then a₂ else a₁) + 0.015 := by
    unfold hK surprisal
    rw [fibreMass_tree_root hEne hEsub hk π j l σ]
    have hlog_ge := Real.log_le_log (mul_pos hθ (inv_pos.mpr hWpos)) hmu_ge
    rw [Real.log_mul hθ.ne' (inv_pos.mpr hWpos).ne', Real.log_inv] at hlog_ge
    have hlogθ : -(0.005 : ℝ) * Real.log (K : ℝ) ≤ Real.log θ := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hKpos _) hθ_lb
      rwa [Real.log_rpow hKpos] at this
    have hlogW : Real.log ((binaryAlphabet W₁ W₂ j).card : ℝ) ≤
        ((if j then a₂ else a₁) + 0.01) * Real.log (K : ℝ) := by
      cases j
      · have := Real.log_le_log hWpos hW₁_le; rwa [Real.log_rpow hKpos] at this
      · have := Real.log_le_log hWpos hW₂_le; rwa [Real.log_rpow hKpos] at this
    rw [div_le_iff₀ hlogK]; linarith
  have hscore_nn : 0 ≤ scoreTree2 hEsub π K j l σ (exactMaxTree2 hEsub π K j l σ t) t := by
    rw [scoreTree2_exactMax]; exact pMaxTree2_nonneg hEne hEsub hk π K j l σ t
  have hi_le := iK_le_hK_fst hK2 (nuTree_pos hEne hEsub hk π j l σ)
    (fun u => root2 hEsub π u.val) (fun u => leafSub2 (exactMaxTree2 hEsub π K j l σ t) u.val) t
  unfold scoreTree2 at hscore_nn
  have hcard_lt : ((exactMaxTree2 hEsub π K j l σ t).card : ℝ) <
      (((if j then leafLimit a₂ else leafLimit a₁) : ℕ) : ℝ) + 1 := by
    have hfl : ((if j then a₂ else a₁) + 0.02) / 0.8 <
        (((if j then leafLimit a₂ else leafLimit a₁) : ℕ) : ℝ) + 1 := by
      cases j
      · exact Nat.lt_floor_add_one _
      · exact Nat.lt_floor_add_one _
    have hle_div : ((exactMaxTree2 hEsub π K j l σ t).card : ℝ) ≤
        ((if j then a₂ else a₁) + 0.02) / 0.8 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.8)]
      linarith [hscore_nn, hi_le, ha_ub]
    exact lt_of_le_of_lt hle_div hfl
  have hnat_lt : (exactMaxTree2 hEsub π K j l σ t).card <
      (if j then leafLimit a₂ else leafLimit a₁) + 1 := by
    exact_mod_cast hcard_lt
  omega

private lemma hK_leafPair2_embed_false {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hEne : E''.Nonempty) (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k)
    (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (J₁ : Finset (Leaf2 l)) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 (embedLeaf2 false J₁)) p =
      hK K (nuTree hEsub π false l σ₁) (fun t₁ =>
        leafSub2 J₁ t₁.val) (fstValid hEsub π p) := by
  classical
  have hemp : embedLeaf2 true (∅ : Finset (Leaf2 l)) = ∅ := by ext x; simp [mem_embedLeaf2]
  have hrf : restrictLeaf2 false (embedLeaf2 false J₁) = J₁ := by
    rw [← Finset.union_empty (embedLeaf2 false J₁), ← hemp]
    exact restrictLeaf2_embed_union false J₁ ∅
  have hrt : restrictLeaf2 true (embedLeaf2 false J₁) = ∅ := by
    rw [← Finset.union_empty (embedLeaf2 false J₁), ← hemp]
    exact restrictLeaf2_embed_union true J₁ ∅
  have hvol : fibreMass (nuTop hEsub π l σ₁ σ₂) (leafPair2 (embedLeaf2 false J₁)) p =
      fibreMass (nuTree hEsub π false l σ₁) (fun t₁ =>
        leafSub2 J₁ t₁.val) (fstValid hEsub π p) := by
    have heq : fibreMass (nuTop hEsub π l σ₁ σ₂) (leafPair2 (embedLeaf2 false J₁)) p =
        fibreMass (nuTop hEsub π l σ₁ σ₂)
          (fun q : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
            leafSub2 J₁ (fstValid hEsub π q).val) p := by
      unfold fibreMass; congr 1; ext q
      simp only [mem_fibreAt, leafPair2_eq_iff, leafSub2_eq_iff, hrf, hrt]
      simp [fstValid]
    rw [heq]
    exact fibreMass_top_fst hEne hEsub hk π (fun t₁ => leafSub2 J₁ t₁.val) p
  unfold hK surprisal; rw [hvol]

private lemma hK_leafPair2_embed_true {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hEne : E''.Nonempty) (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k)
    (π : Fin k → Equiv.Perm ↥E'') (K : ℕ) {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (J₂ : Finset (Leaf2 l)) (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) :
    hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 (embedLeaf2 true J₂)) p =
      hK K (nuTree hEsub π true l σ₂) (fun t₂ =>
        leafSub2 J₂ t₂.val) (sndValid hEsub π p) := by
  classical
  have hemp : embedLeaf2 false (∅ : Finset (Leaf2 l)) = ∅ := by ext x; simp [mem_embedLeaf2]
  have hrf : restrictLeaf2 false (embedLeaf2 true J₂) = ∅ := by
    rw [← Finset.empty_union (embedLeaf2 true J₂), ← hemp]
    exact restrictLeaf2_embed_union false ∅ J₂
  have hrt : restrictLeaf2 true (embedLeaf2 true J₂) = J₂ := by
    rw [← Finset.empty_union (embedLeaf2 true J₂), ← hemp]
    exact restrictLeaf2_embed_union true ∅ J₂
  have hvol : fibreMass (nuTop hEsub π l σ₁ σ₂) (leafPair2 (embedLeaf2 true J₂)) p =
      fibreMass (nuTree hEsub π true l σ₂) (fun t₂ =>
        leafSub2 J₂ t₂.val) (sndValid hEsub π p) := by
    have heq : fibreMass (nuTop hEsub π l σ₁ σ₂) (leafPair2 (embedLeaf2 true J₂)) p =
        fibreMass (nuTop hEsub π l σ₁ σ₂)
          (fun q : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
            leafSub2 J₂ (sndValid hEsub π q).val) p := by
      unfold fibreMass; congr 1; ext q
      simp only [mem_fibreAt, leafPair2_eq_iff, leafSub2_eq_iff, hrf, hrt]
      simp [sndValid]
    rw [heq]
    exact fibreMass_top_snd hEne hEsub hk π (fun t₂ => leafSub2 J₂ t₂.val) p
  unfold hK surprisal; rw [hvol]

/-- Clipping inequality on `goodTop2`: clipping `A` to `B₀ =
  S₁ ⊔ S₂` loses at most `4 * η_leaf
+ δ`. -/
lemma clip2_score_ge {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hEne : E''.Nonempty) (hEsub : E'' ⊆ W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    {K : ℕ} {θ δ η : ℝ}
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (hgood : p ∈ goodTop2 hEsub π l σ₁ σ₂ K θ δ)
    (hη_ge : ∀ J : Finset (Leaf2 (l + 1)),
      leafRefLog W₁ W₂ K J - η ≤ hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ∧
      hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ≤ leafRefLog W₁ W₂ K J + η)
    (b : Bool) (i : Fin k) (A : Finset (Leaf2 (l + 1))) :
    let B₀ := embedLeaf2 false (exactMaxTree2 hEsub π K false l σ₁ (fstValid hEsub π p)) ∪
      embedLeaf2 true (exactMaxTree2 hEsub π K true l σ₂ (sndValid hEsub π p))
    scoreTop2 hEsub π K b i A p - (6 * η + δ) ≤ scoreTop2 hEsub π K b i (A ∩ B₀) p := by
  classical
  intro B₀
  let ν := nuTop hEsub π l σ₁ σ₂
  let M0 := inPairTop hEsub π (l := l) (σ₁ := σ₁) (σ₂ := σ₂)
  let outAt := outAtTop hEsub π b i (l := l) (σ₁ := σ₁) (σ₂ := σ₂)
  let S₁ := exactMaxTree2 hEsub π K false l σ₁ (fstValid hEsub π p)
  let S₂ := exactMaxTree2 hEsub π K true l σ₂ (sndValid hEsub π p)
  let A' := A ∩ B₀
  let C := A \ B₀
  have hA_eq : A = A' ∪ C := by ext x; dsimp only [A', C]; simp; tauto
  have hdisAC : Disjoint A' C := disjoint_left.mpr fun x hleft hright =>
    (Finset.mem_sdiff.mp hright).2 (Finset.mem_inter.mp hleft).2
  have hdisBC : Disjoint B₀ C := disjoint_left.mpr fun x hxB hxC =>
      (Finset.mem_sdiff.mp hxC).2 hxB
  have hsubmod := (Finset.mem_filter.mp hgood).2.2.2.2.1 b i A' B₀ C Finset.inter_subset_right
  -- Replace `(outAt, A', C)` by `(outAt, A)` and `(M0, B₀, C)` by `(M0, B₀ ∪ C)`.
  have hboxA : fibreAt (fun q => (outAt q, leafPair2 A' q, leafPair2 C q)) p =
      fibreAt (fun q => (outAt q, leafPair2 A q)) p := by
    ext q; simp only [mem_fibreAt, Prod.mk.injEq]
    constructor
    · rintro ⟨ho, hleft, hright⟩; refine ⟨ho, funext fun ⟨x, hx⟩ => ?_⟩
      have hx' : x ∈ A' ∪ C := hA_eq ▸ hx
      rcases Finset.mem_union.mp hx' with h | h
      · exact congrFun hleft ⟨x, h⟩
      · exact congrFun hright ⟨x, h⟩
    · rintro ⟨ho, h⟩
      exact ⟨ho, funext fun ⟨x, hx⟩ =>
        congrFun h ⟨x, hA_eq.symm ▸ Finset.mem_union_left C hx⟩,
        funext fun ⟨x, hx⟩ => congrFun h ⟨x, hA_eq.symm ▸ Finset.mem_union_right A' hx⟩⟩
  have hboxBC : fibreAt (fun q => (M0 q, leafPair2 B₀ q, leafPair2 C q)) p =
      fibreAt (fun q => (M0 q, leafPair2 (B₀ ∪ C) q)) p := by
    ext q; simp only [mem_fibreAt, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, hleft, hright⟩; refine ⟨hm, funext fun ⟨x, hx⟩ => ?_⟩
      rcases Finset.mem_union.mp hx with h | h
      · exact congrFun hleft ⟨x, h⟩
      · exact congrFun hright ⟨x, h⟩
    · rintro ⟨hm, h⟩
      exact ⟨hm, funext fun ⟨x, hx⟩ => congrFun h ⟨x, Finset.mem_union_left _ hx⟩,
        funext fun ⟨x, hx⟩ => congrFun h ⟨x, Finset.mem_union_right _ hx⟩⟩
  have hhA : hK K ν (fun q => (outAt q, leafPair2 A' q, leafPair2 C q)) p =
      hK K ν (fun q => (outAt q, leafPair2 A q)) p := by unfold hK surprisal fibreMass; rw [hboxA]
  have hhBC : hK K ν (fun q => (M0 q, leafPair2 B₀ q, leafPair2 C q)) p =
      hK K ν (fun q => (M0 q, leafPair2 (B₀ ∪ C) q)) p :=
        by unfold hK surprisal fibreMass; rw [hboxBC]
  rw [hhA, hhBC] at hsubmod
  -- Express `hK(M0, B₀ ∪ C) - hK(M0, B₀)` via conditional independence.
  have hci_BC := hK_top_cond_leaves_eq hEne hEsub hk π K (B₀ ∪ C) p
  have hci_B0 := hK_top_cond_leaves_eq hEne hEsub hk π K B₀ p
  have hresB0_f : restrictLeaf2 false B₀ = S₁ := by
      simpa [B₀] using restrictLeaf2_embed_union false S₁ S₂
  have hresB0_t : restrictLeaf2 true B₀ = S₂ := by
      simpa [B₀] using restrictLeaf2_embed_union true S₁ S₂
  let C₁ := restrictLeaf2 false C
  let C₂ := restrictLeaf2 true C
  have hresBC_f : restrictLeaf2 false (B₀ ∪ C) = S₁ ∪ C₁ := by
    rw [restrictLeaf2_union, hresB0_f]
  have hresBC_t : restrictLeaf2 true (B₀ ∪ C) = S₂ ∪ C₂ := by
    rw [restrictLeaf2_union, hresB0_t]
  have hdis1 : Disjoint S₁ C₁ := disjoint_left.mpr fun idx hleft hright => by
    have ha : ((false, idx) : Leaf2 (l + 1)) ∈ B₀ := by
      rw [← hresB0_f] at hleft; exact (mem_restrictLeaf2 false B₀ idx).mp hleft
    exact disjoint_left.mp hdisBC ha ((mem_restrictLeaf2 false C idx).mp hright)
  have hdis2 : Disjoint S₂ C₂ := disjoint_left.mpr fun idx hleft hright => by
    have ha : ((true, idx) : Leaf2 (l + 1)) ∈ B₀ := by
      rw [← hresB0_t] at hleft; exact (mem_restrictLeaf2 true B₀ idx).mp hleft
    exact disjoint_left.mp hdisBC ha ((mem_restrictLeaf2 true C idx).mp hright)
  -- Leaf-surprisal matching between `nuTop` and `nuTree`.
  have hleaf1_eq : ∀ J₁ : Finset (Leaf2 l),
      hK K (nuTree hEsub π false l σ₁) (fun t₁ =>
        leafSub2 J₁ t₁.val) (fstValid hEsub π p) =
        hK K ν (leafPair2 (embedLeaf2 false J₁)) p :=
    fun J₁ => (hK_leafPair2_embed_false hEne hEsub hk π K J₁ p).symm
  have hleaf2_eq : ∀ J₂ : Finset (Leaf2 l),
      hK K (nuTree hEsub π true l σ₂) (fun t₂ =>
        leafSub2 J₂ t₂.val) (sndValid hEsub π p) =
        hK K ν (leafPair2 (embedLeaf2 true J₂)) p :=
    fun J₂ => (hK_leafPair2_embed_true hEne hEsub hk π K J₂ p).symm
  -- Reference-log additivity.
  have href_union : ∀ X Y : Finset (Leaf2 (l + 1)), Disjoint X Y →
      leafRefLog W₁ W₂ K (X ∪ Y) = leafRefLog W₁ W₂ K X + leafRefLog W₁ W₂ K Y := by
    intro X Y hdis; unfold leafRefLog; rw [Finset.sum_union hdis, add_div]
  have href_A : leafRefLog W₁ W₂ K A = leafRefLog W₁ W₂ K A' + leafRefLog W₁ W₂ K C :=
      by
    rw [hA_eq]; exact href_union A' C hdisAC
  have href_C : leafRefLog W₁ W₂ K C =
      leafRefLog W₁ W₂ K (embedLeaf2 false C₁) +
        leafRefLog W₁ W₂ K (embedLeaf2 true C₂) := by
    conv_lhs => rw [eq_embedLeaf2_union_restrictLeaf2 C]
    exact href_union _ _ (disjoint_embedLeaf2 C₁ C₂)
  have hdis_emb1 : Disjoint (embedLeaf2 false S₁) (embedLeaf2 false C₁) :=
    disjoint_left.mpr fun x hleft hright => by
      have ha := (mem_embedLeaf2 false S₁ x).mp hleft
      have hb := (mem_embedLeaf2 false C₁ x).mp hright
      exact disjoint_left.mp hdis1 ha.2 hb.2
  have hdis_emb2 : Disjoint (embedLeaf2 true S₂) (embedLeaf2 true C₂) :=
    disjoint_left.mpr fun x hleft hright => by
      have ha := (mem_embedLeaf2 true S₂ x).mp hleft
      have hb := (mem_embedLeaf2 true C₂ x).mp hright
      exact disjoint_left.mp hdis2 ha.2 hb.2
  have hemb_u1 : embedLeaf2 false (S₁ ∪ C₁) =
      embedLeaf2 false S₁ ∪ embedLeaf2 false C₁ := by
    ext x; simp [mem_embedLeaf2, and_or_left]
  have hemb_u2 : embedLeaf2 true (S₂ ∪ C₂) = embedLeaf2 true S₂ ∪ embedLeaf2 true C₂ :=
      by
    ext x; simp [mem_embedLeaf2, and_or_left]
  have href_SC1 : leafRefLog W₁ W₂ K (embedLeaf2 false (S₁ ∪ C₁)) =
      leafRefLog W₁ W₂ K (embedLeaf2 false S₁) +
        leafRefLog W₁ W₂ K (embedLeaf2 false C₁) := by
    rw [hemb_u1]; exact href_union _ _ hdis_emb1
  have href_SC2 : leafRefLog W₁ W₂ K (embedLeaf2 true (S₂ ∪ C₂)) =
      leafRefLog W₁ W₂ K (embedLeaf2 true S₂) +
        leafRefLog W₁ W₂ K (embedLeaf2 true C₂) := by
    rw [hemb_u2]; exact href_union _ _ hdis_emb2
  -- Maximality of `S₁` and `S₂`.
  have hmax1 : scoreTree2 hEsub π K false l σ₁ (S₁ ∪ C₁) (fstValid hEsub π p) ≤
      scoreTree2 hEsub π K false l σ₁ S₁ (fstValid hEsub π p) := by
    rw [scoreTree2_exactMax]; exact scoreTree2_le_pMaxTree2 ..
  have hmax2 : scoreTree2 hEsub π K true l σ₂ (S₂ ∪ C₂) (sndValid hEsub π p) ≤
      scoreTree2 hEsub π K true l σ₂ S₂ (sndValid hEsub π p) := by
    rw [scoreTree2_exactMax]; exact scoreTree2_le_pMaxTree2 ..
  have hcard1 : ((S₁ ∪ C₁).card : ℝ) = (S₁.card : ℝ) + (C₁.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdis1
  have hcard2 : ((S₂ ∪ C₂).card : ℝ) = (S₂.card : ℝ) + (C₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdis2
  have hcardC : (C₁.card : ℝ) + (C₂.card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast card_restrictLeaf2_sum C
  have hcardA : (A.card : ℝ) = (A'.card : ℝ) + (C.card : ℝ) := by
    have := Finset.card_union_of_disjoint hdisAC; rw [← hA_eq] at this; exact_mod_cast this
  unfold scoreTree2 at hmax1 hmax2
  rw [iK_eq_hK, iK_eq_hK, hcard1, hleaf1_eq (S₁ ∪ C₁), hleaf1_eq S₁] at hmax1
  rw [iK_eq_hK, iK_eq_hK, hcard2, hleaf2_eq (S₂ ∪ C₂), hleaf2_eq S₂] at hmax2
  rw [hresBC_f, hresBC_t] at hci_BC
  rw [hresB0_f, hresB0_t] at hci_B0
  unfold scoreTop2
  rw [iK_eq_hK, iK_eq_hK]
  have hA_ub := (hη_ge A).2
  have hA'_lb := (hη_ge A').1
  have hSC1_lb := (hη_ge (embedLeaf2 false (S₁ ∪ C₁))).1
  have hS1_ub := (hη_ge (embedLeaf2 false S₁)).2
  have hSC2_lb := (hη_ge (embedLeaf2 true (S₂ ∪ C₂))).1
  have hS2_ub := (hη_ge (embedLeaf2 true S₂)).2
  dsimp only [ν, M0, outAt, A'] at hsubmod hci_BC hci_B0 hleaf1_eq hleaf2_eq hmax1 hmax2
  dsimp only [ν, M0, outAt, A'] at href_A hcardA hA'_lb
  linarith [hsubmod, hci_BC, hci_B0, hmax1, hmax2, href_A, href_C, href_SC1, href_SC2,
    hcardC, hcardA, hA_ub, hA'_lb, hSC1_lb, hS1_ub, hSC2_lb, hS2_ub]

/-- Two-output subadditivity on `goodTop2`. -/
lemma two_output_subadd2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    {K : ℕ} (hK2 : 2 ≤ K) {θ δ η ε : ℝ} (hθ : 0 < θ)
    (hρ_lb : (K : ℝ) ^ (-ε) ≤ (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)))
    (hθ_lb : (K : ℝ) ^ (-ε) ≤ θ)
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (hgood : p ∈ goodTop2 hEsub π l σ₁ σ₂ K θ δ)
    (hη_ge : ∀ J : Finset (Leaf2 (l + 1)),
      leafRefLog W₁ W₂ K J - η ≤ hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ∧
      hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ≤ leafRefLog W₁ W₂ K J + η)
    (i : Fin k) (A₁ A₂ : Finset (Leaf2 (l + 1))) :
    scoreTop2 hEsub π K false i A₁ p + scoreTop2 hEsub π K true i A₂ p +
      (0.8 : ℝ) * ((A₁ ∩ A₂).card : ℝ) ≤
      pMaxTree2 hEsub π K false l σ₁ (fstValid hEsub π p) +
        pMaxTree2 hEsub π K true l σ₂ (sndValid hEsub π p) +
        (4 * η + 2 * δ + 3 * ε) := by
  classical
  let ν := nuTop hEsub π l σ₁ σ₂
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have hW1pos : (0 : ℝ) < (W₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)
  have hW2pos : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)
  have hmem := (Finset.mem_filter.mp hgood).2
  have hsub2 := hmem.2.2.2.2.1 i A₁ A₂
  let U := A₁ ∪ A₂
  let J₁ := restrictLeaf2 false U
  let J₂ := restrictLeaf2 true U
  have hsub3 := hmem.2.2.2.2.2.1 J₁ J₂
  have hUeq : U = embedLeaf2 false J₁ ∪ embedLeaf2 true J₂ :=
      eq_embedLeaf2_union_restrictLeaf2 U
  rw [← hUeq] at hsub3
  have hci := hK_top_cond_leaves_eq hEne hEsub hk π K U p
  -- Bound `hK(out1 i) + hK(out2 i) - hK(inPair) ≤ 3 * ε`.
  have hdeg1 := hmem.2.1 false i
  have hdeg2 := hmem.2.1 true i
  have hmu1 : θ * (W₁.card : ℝ)⁻¹ ≤ mu2 E'' false (outAtTop hEsub π false i p) := by
    unfold mu2; rw [le_div_iff₀ hEpos]
    calc θ * (W₁.card : ℝ)⁻¹ * (E''.card : ℝ) =
        θ * (E''.card : ℝ) / (W₁.card : ℝ) := by ring
      _ ≤ _ := by simpa [binaryAlphabet] using hdeg1
  have hmu2 : θ * (W₂.card : ℝ)⁻¹ ≤ mu2 E'' true (outAtTop hEsub π true i p) := by
    unfold mu2; rw [le_div_iff₀ hEpos]
    calc θ * (W₂.card : ℝ)⁻¹ * (E''.card : ℝ) =
        θ * (E''.card : ℝ) / (W₂.card : ℝ) := by ring
      _ ≤ _ := by simpa [binaryAlphabet] using hdeg2
  have hroot_pair : hK K ν (outAtTop hEsub π false i) p + hK K ν (outAtTop hEsub π true i) p -
      hK K ν (inPairTop hEsub π) p ≤ 3 * ε := by
    unfold hK surprisal
    rw [fibreMass_top_outAt hEne hEsub hk π false i p,
      fibreMass_top_outAt hEne hEsub hk π true i p,
      fibreMass_top_inPair hEne hEsub hk π p, Real.log_inv]
    have hlog1 := Real.log_le_log (mul_pos hθ (inv_pos.mpr hW1pos)) hmu1
    have hlog2 := Real.log_le_log (mul_pos hθ (inv_pos.mpr hW2pos)) hmu2
    rw [Real.log_mul hθ.ne' (inv_pos.mpr hW1pos).ne', Real.log_inv] at hlog1
    rw [Real.log_mul hθ.ne' (inv_pos.mpr hW2pos).ne', Real.log_inv] at hlog2
    have hlogθ : -ε * Real.log (K : ℝ) ≤ Real.log θ := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hKpos _) hθ_lb
      rwa [Real.log_rpow hKpos] at this
    have hlogρ : -ε * Real.log (K : ℝ) ≤
        Real.log (E''.card : ℝ) - Real.log (W₁.card : ℝ) - Real.log (W₂.card : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hKpos _) hρ_lb
      rw [Real.log_rpow hKpos, Real.log_div hEpos.ne' (mul_pos hW1pos hW2pos).ne',
        Real.log_mul hW1pos.ne' hW2pos.ne'] at h
      linarith
    rw [show -Real.log (mu2 E'' false (outAtTop hEsub π false i p)) / Real.log (K : ℝ) +
          -Real.log (mu2 E'' true (outAtTop hEsub π true i p)) / Real.log (K : ℝ) -
          -(-Real.log (E''.card : ℝ)) / Real.log (K : ℝ) =
        (-Real.log (mu2 E'' false (outAtTop hEsub π false i p)) -
          Real.log (mu2 E'' true (outAtTop hEsub π true i p)) - Real.log (E''.card : ℝ)) /
          Real.log (K : ℝ) by ring, div_le_iff₀ hlogK]
    linarith
  -- Leaf marginal equalities for `J₁, J₂`.
  have hleaf1 : hK K ν (leafPair2 (embedLeaf2 false J₁)) p =
      hK K (nuTree hEsub π false l σ₁) (fun t₁ =>
        leafSub2 J₁ t₁.val) (fstValid hEsub π p) :=
    hK_leafPair2_embed_false hEne hEsub hk π K J₁ p
  have hleaf2 : hK K ν (leafPair2 (embedLeaf2 true J₂)) p =
      hK K (nuTree hEsub π true l σ₂) (fun t₂ =>
        leafSub2 J₂ t₂.val) (sndValid hEsub π p) :=
    hK_leafPair2_embed_true hEne hEsub hk π K J₂ p
  have href_inc : leafRefLog W₁ W₂ K A₁ + leafRefLog W₁ W₂ K A₂ =
      leafRefLog W₁ W₂ K U + leafRefLog W₁ W₂ K (A₁ ∩ A₂) := by
    unfold leafRefLog; rw [← add_div, ← add_div, Finset.sum_union_inter]
  have hcard_inc : (A₁.card : ℝ) + (A₂.card : ℝ) =
      (U.card : ℝ) + ((A₁ ∩ A₂).card : ℝ) := by
    exact_mod_cast (Finset.card_union_add_card_inter A₁ A₂).symm
  have hcard_U : (J₁.card : ℝ) + (J₂.card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast card_restrictLeaf2_sum U
  have hp1 := scoreTree2_le_pMaxTree2 hEsub π K false l σ₁ J₁ (fstValid hEsub π p)
  have hp2 := scoreTree2_le_pMaxTree2 hEsub π K true l σ₂ J₂ (sndValid hEsub π p)
  unfold scoreTree2 at hp1 hp2
  rw [iK_eq_hK] at hp1 hp2
  unfold scoreTop2
  rw [iK_eq_hK, iK_eq_hK]
  have hK_unit : hK K ν (fun _ => ()) p = 0 := by
    unfold hK surprisal fibreMass fibreAt
    have : (Finset.univ.filter fun _ : ↥(ValidPair2 hEsub π l σ₁ σ₂) => () = ()) =
        Finset.univ := by
      ext q; simp
    rw [this, nuTop_sum hEne hEsub hk π l σ₁ σ₂, Real.log_one]; ring
  have hA1_ub := (hη_ge A₁).2
  have hA2_ub := (hη_ge A₂).2
  have hU_lb := (hη_ge U).1
  have hI_lb := (hη_ge (A₁ ∩ A₂)).1
  dsimp only [ν] at hroot_pair hleaf1 hleaf2 hK_unit
  linarith [hsub2, hsub3, hci, hroot_pair, hleaf1, hleaf2, hK_unit, href_inc, hcard_inc, hcard_U,
    hp1, hp2, hA1_ub, hA2_ub, hU_lb, hI_lb]

/-- Symmetric conditional-surprisal gap bound on `goodTop2` when `lossTop2 i < 0.11`: `hK(Q |
out1 i) - hK(Q | out1 i₁, out1 i₂) ≤ 0.12`. -/
lemma conditional_surprisal_difference_le {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    {K : ℕ} (hK2 : 2 ≤ K) {θ δ η ε : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hρ_lb : (K : ℝ) ^ (-ε) ≤ (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)))
    (hθ_lb : (K : ℝ) ^ (-ε) ≤ θ)
    (hsmall : 20 * η + 6 * δ + 4 * ε ≤ 0.01)
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (hgood : p ∈ goodTop2 hEsub π l σ₁ σ₂ K θ δ)
    (hη_ge : ∀ J : Finset (Leaf2 (l + 1)),
      leafRefLog W₁ W₂ K J - η ≤ hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ∧
      hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ≤ leafRefLog W₁ W₂ K J + η)
    (i₁ i₂ i : Fin k)
    (hloss : lossTop2 hEsub π K i p < 0.11)
    (S : Finset (Leaf2 (l + 1))) (hS : clippedMaxTop2 hEsub π K false i p = S) :
    let ν := nuTop hEsub π l σ₁ σ₂
    (hK K ν (fun q => (outAtTop hEsub π false i q, leafPair2 S q)) p -
      hK K ν (outAtTop hEsub π false i) p) -
    (hK K ν (fun q =>
      (outAtTop hEsub π false i₁ q, outAtTop hEsub π false i₂ q, leafPair2 S q)) p -
      hK K ν (fun q => (outAtTop hEsub π false i₁ q, outAtTop hEsub π false i₂ q)) p) ≤
        0.12 := by
  classical
  intro ν
  have hmem := (Finset.mem_filter.mp hgood).2
  let M0 := inPairTop hEsub π (l := l) (σ₁ := σ₁) (σ₂ := σ₂)
  let A₂ := clippedMaxTop2 hEsub π K true i p
  -- 1. Clipping bounds for `S = clippedMaxTop2 false i p` and `A₂ = clippedMaxTop2 true i p`.
  have hclip1 : pMaxTop2 hEsub π K false i p - (6 * η + δ) ≤
      scoreTop2 hEsub π K false i S p := by
    rw [← hS]
    have hEneSpec := clip2_score_ge hEne hEsub hk π p hgood hη_ge false i
      (exactMaxTop2 hEsub π K false i p)
    have heq : scoreTop2 hEsub π K false i (exactMaxTop2 hEsub π K false i p) p =
        pMaxTop2 hEsub π K false i p := by
      rw [scoreTop2_eq_scoreTree2 hEsub hk π K false i]
      exact scoreTree2_exactMax ..
    simpa [clippedMaxTop2, heq] using hEneSpec
  have hclip2 : pMaxTop2 hEsub π K true i p - (6 * η + δ) ≤
      scoreTop2 hEsub π K true i A₂ p := by
    have hEneSpec := clip2_score_ge hEne hEsub hk π p hgood hη_ge true i
      (exactMaxTop2 hEsub π K true i p)
    have heq : scoreTop2 hEsub π K true i (exactMaxTop2 hEsub π K true i p) p =
        pMaxTop2 hEsub π K true i p := by
      rw [scoreTop2_eq_scoreTree2 hEsub hk π K true i]
      exact scoreTree2_exactMax ..
    simpa [A₂, clippedMaxTop2, heq] using hEneSpec
  -- 2. Disjointness of `S` and `A₂` via `two_output_subadd2` and `hloss < 0.11`.
  have hη0 : 0 ≤ η := by linarith [(hη_ge ∅).1, (hη_ge ∅).2]
  have hε0 : 0 ≤ ε := by
    have hKgt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
    have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos hKgt1
    have hK_le : (K : ℝ) ^ (-ε) ≤ 1 := hθ_lb.trans hθ1
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hK_le
    rw [Real.log_rpow (by linarith), Real.log_one] at hlog
    nlinarith only [hlog, hlogK]
  have hδ0 : 0 ≤ δ := by
    have hmemSpec := (hmem.2.2.1 ∅).1
    have hK0 : hK K ν (leafPair2 (∅ : Finset (Leaf2 (l + 1)))) p = 0 := by
      unfold hK surprisal fibreMass fibreAt
      have heq : (Finset.univ.filter fun q : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
          leafPair2 (∅ : Finset (Leaf2 (l + 1))) q = leafPair2 ∅ p) = Finset.univ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        funext ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)
      rw [heq, nuTop_sum hEne hEsub hk π l σ₁ σ₂, Real.log_one]; ring
    have href0 : leafRefLog W₁ W₂ K (∅ : Finset (Leaf2 (l + 1))) = 0 := by
      unfold leafRefLog; simp
    dsimp only [ν] at hK0; linarith [hmemSpec, hK0, href0]
  have hsub2 :=
      two_output_subadd2 hW₁ hW₂ hEne hEsub hk π hK2 hθ hρ_lb hθ_lb p hgood hη_ge i S A₂
  have hdisj : Disjoint S A₂ := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hcard1 : (1 : ℝ) ≤ ((S ∩ A₂).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    unfold lossTop2 at hloss
    linarith [hsub2, hclip1, hclip2, hloss, hsmall, hcard1, hη0, hε0, hδ0]
  -- 3. Submodularity (S4) gives `hK(Q | M0) ≤ hK(Q | u₁, u₂) + δ`.
  have hS4 := hmem.2.2.2.2.2.2.1 i₁ i₂ S
  -- 4. Submodularity (S5) gives `hK(M0, S ∪ A₂) + hK(out2 i) ≤ hK(out2 i, A₂) + hK(M0, S) +
  -- δ`.
  have hS5 := hmem.2.2.2.2.2.2.2 i S A₂
  -- 5. Upper bound `iK(M0; S ∪ A₂) - 0.8 |S ∪ A₂| ≤ pMax1 + pMax2 + δ`.
  let U := S ∪ A₂
  let J₁ := restrictLeaf2 false U
  let J₂ := restrictLeaf2 true U
  have hS3 := hmem.2.2.2.2.2.1 J₁ J₂
  rw [← eq_embedLeaf2_union_restrictLeaf2 U] at hS3
  have hK_unit : hK K ν (fun _ => ()) p = 0 := by
    unfold hK surprisal fibreMass fibreAt
    have : (Finset.univ.filter fun _ : ↥(ValidPair2 hEsub π l σ₁ σ₂) => () = ()) =
        Finset.univ := by
      ext q; simp
    rw [this, nuTop_sum hEne hEsub hk π l σ₁ σ₂, Real.log_one]; ring
  have hci := hK_top_cond_leaves_eq hEne hEsub hk π K U p
  have hleaf1 : hK K ν (leafPair2 (embedLeaf2 false J₁)) p =
      hK K (nuTree hEsub π false l σ₁) (fun t₁ =>
        leafSub2 J₁ t₁.val) (fstValid hEsub π p) :=
    hK_leafPair2_embed_false hEne hEsub hk π K J₁ p
  have hleaf2 : hK K ν (leafPair2 (embedLeaf2 true J₂)) p =
      hK K (nuTree hEsub π true l σ₂) (fun t₂ =>
        leafSub2 J₂ t₂.val) (sndValid hEsub π p) :=
    hK_leafPair2_embed_true hEne hEsub hk π K J₂ p
  have hp1 := scoreTree2_le_pMaxTree2 hEsub π K false l σ₁ J₁ (fstValid hEsub π p)
  have hp2 := scoreTree2_le_pMaxTree2 hEsub π K true l σ₂ J₂ (sndValid hEsub π p)
  unfold scoreTree2 at hp1 hp2
  rw [iK_eq_hK] at hp1 hp2
  have hcard_U : (J₁.card : ℝ) + (J₂.card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast card_restrictLeaf2_sum U
  have hcard_SA : (U.card : ℝ) = (S.card : ℝ) + (A₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdisj
  have href_U : leafRefLog W₁ W₂ K U = leafRefLog W₁ W₂ K S + leafRefLog W₁ W₂ K A₂ :=
      by
    unfold leafRefLog; rw [Finset.sum_union hdisj, add_div]
  have href_J : leafRefLog W₁ W₂ K U =
      leafRefLog W₁ W₂ K (embedLeaf2 false J₁) +
        leafRefLog W₁ W₂ K (embedLeaf2 true J₂) := by
    conv_lhs => rw [eq_embedLeaf2_union_restrictLeaf2 U]
    unfold leafRefLog; rw [Finset.sum_union (disjoint_embedLeaf2 J₁ J₂), add_div]
  have hS_ub := (hη_ge S).2
  have hA2_ub := (hη_ge A₂).2
  have hJ1_lb := (hη_ge (embedLeaf2 false J₁)).1
  have hJ2_lb := (hη_ge (embedLeaf2 true J₂)).1
  unfold scoreTop2 at hclip1 hclip2
  rw [iK_eq_hK] at hclip1 hclip2
  unfold lossTop2 at hloss
  dsimp only [ν, M0, U, J₁, J₂] at hS4 hS5 hci hleaf1 hleaf2 hp1 hp2 hcard_U hcard_SA href_U
  dsimp only [ν, M0, U, J₁, J₂] at href_J hJ1_lb hJ2_lb ⊢
  linarith [hS4, hS5, hci, hleaf1, hleaf2, hp1, hp2, hcard_U, hcard_SA, href_U, href_J,
    hS_ub, hA2_ub, hJ1_lb, hJ2_lb, hclip1, hclip2, hloss, hsmall, hη0, hε0, hδ0]

/-- Upper bound on the conditional probability of `(N_{v, J₂} = a₂ ∧ F)` given `outAtTop false
i = u₀`, for any event `F` contained in `goodDegPair`. -/
lemma prob_neg2_and_goodDeg_le {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (i : Fin k) (F : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (hF_deg : ∀ p ∈ F, goodDegPair hEsub π θ p)
    (u₀ : ↥(binaryAlphabet W₁ W₂ false))
    (hu₀_deg : θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ false).card : ℝ) ≤
      (deg2 E'' false u₀ : ℝ))
    (J₂ : Finset (Neg2 (l + 1)))
    (a₂ : (idx : ↥J₂) → ↥(binaryAlphabet W₁ W₂ (negType2 false idx.val))) :
    let ρ : ℝ := (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ))
    (∑ p ∈ F.filter (fun p => outAtTop hEsub π false i p = u₀ ∧
        ∀ idx : ↥J₂, neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i false p).val idx.val =
          a₂ idx),
      nuTop hEsub π l σ₁ σ₂ p) / mu2 E'' false u₀ ≤
    θ⁻¹ * (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
      ∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹ := by
  classical
  intro ρ
  have hW1pos : (0 : ℝ) < (W₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)
  have hW2pos : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have hρpos : 0 < ρ := div_pos hEpos (mul_pos hW1pos hW2pos)
  let S_filt := F.filter fun p => outAtTop hEsub π false i p = u₀ ∧
    ∀ idx : ↥J₂, neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i false p).val idx.val =
      a₂ idx
  -- 1. Pointwise bound on `nuTop p` for `p ∈ S_filt` via `prob2Cond_bounds_on_goodDeg2`.
  have hp_ub : ∀ p ∈ S_filt,
      nuTop hEsub π l σ₁ σ₂ p ≤
        (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
        ∏ idx : Leaf2 (l + 1),
          ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹ := by
    intro p hp
    have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
    have hgp := hF_deg p hpF
    have hu : outAtTop hEsub π false i p = u₀ := (Finset.mem_filter.mp hp).2.1
    let t := pairToNode hEsub π l σ₁ σ₂ i false p
    have htv : valid2 hEsub π t.val := (mem_validTree2.mp t.prop).2
    have htg : goodDeg2 hEsub π θ t.val := by
      refine ⟨?_, hgp.1, hgp.2⟩
      have hrt : root2 hEsub π t.val = u₀ := by
        rw [← outAtTop_eq_root2_pairToNode hEsub π false i p, hu]
      change root2 hEsub π (RawTree2.node i p.val.1 p.val.2) = u₀ at hrt
      rw [hrt]; exact hu₀_deg
    rw [nuTop_eq_nuTree hEsub hk π l σ₁ σ₂ i false p]
    exact (prob2Cond_bounds_on_goodDeg2 hW₁ hW₂ hEne hEsub hk π hθ hθ1 t.val htv htg).2
  -- 2. Cardinality of `S_filt` via `valid2_inj_of_shape_root_neg`.
  have hcard_le : (S_filt.card : ℝ) ≤
      ∏ idx ∈ Finset.univ \ J₂,
        ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ) := by
    let T_rest := (idx : ↥(Finset.univ \ J₂)) →
      ↥(binaryAlphabet W₁ W₂ (negType2 false idx.val))
    let φ (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : T_rest :=
      fun idx => neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i false p).val idx.val
    have hinj : Set.InjOn φ (S_filt : Set ↥(ValidPair2 hEsub π l σ₁ σ₂)) := by
      intro p₁ hp₁ p₂ hp₂ hφ
      let t₁ := pairToNode hEsub π l σ₁ σ₂ i false p₁
      let t₂ := pairToNode hEsub π l σ₁ σ₂ i false p₂
      have ht1m := mem_validTree2.mp t₁.prop
      have ht2m := mem_validTree2.mp t₂.prop
      have hr1 : root2 hEsub π t₁.val = u₀ := by
        rw [← outAtTop_eq_root2_pairToNode]; exact (Finset.mem_filter.mp hp₁).2.1
      have hr2 : root2 hEsub π t₂.val = u₀ := by
        rw [← outAtTop_eq_root2_pairToNode]; exact (Finset.mem_filter.mp hp₂).2.1
      have ht_eq : t₁.val = t₂.val :=
        valid2_inj_of_shape_root_neg hEsub π ht1m.2 ht2m.2 (ht1m.1.trans ht2m.1.symm)
          (hr1.trans hr2.symm) fun idx => by
            by_cases hJ : idx ∈ J₂
            · exact ((Finset.mem_filter.mp hp₁).2.2 ⟨idx, hJ⟩).trans
                ((Finset.mem_filter.mp hp₂).2.2 ⟨idx, hJ⟩).symm
            · exact congrFun hφ ⟨idx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hJ⟩⟩
      exact (pairToNode hEsub π l σ₁ σ₂ i false).injective (Subtype.ext ht_eq)
    have hle : S_filt.card ≤ Fintype.card T_rest := by
      simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_univ (S_filt.image φ)
    have hcardT : Fintype.card T_rest =
        ∏ idx ∈ Finset.univ \ J₂, (binaryAlphabet W₁ W₂ (negType2 false idx)).card := by
      dsimp only [T_rest]; rw [Fintype.card_pi, Finset.univ_eq_attach]
      simp_rw [Fintype.card_coe]
      exact Finset.prod_attach (Finset.univ \ J₂)
        (fun idx => (binaryAlphabet W₁ W₂ (negType2 false idx)).card)
    exact_mod_cast hle.trans_eq hcardT
  -- 3. Combine with `prod_card_leaf2_eq_root_neg2` and `mu2 false u₀ ≥ θ / |W₁|`.
  have hprod_id :
      (∏ idx ∈ Finset.univ \ J₂,
        ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)) *
      (∏ idx : Leaf2 (l + 1),
        ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) =
      (W₁.card : ℝ)⁻¹ * ∏ idx ∈
        J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹ := by
    have hpos_neg : ∀ idx : Neg2 (l + 1),
        (0 : ℝ) < ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ) := fun idx => by
      cases h : negType2 false idx
      · exact hW1pos
      · exact hW2pos
    have hleaf_inv :
        (∏ idx : Leaf2 (l + 1),
          ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) =
        (W₁.card : ℝ)⁻¹ * ∏ idx : Neg2 (l + 1),
          ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹ := by
      have hleft :
          (∏ idx : Leaf2 (l + 1), ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) =
          (W₁.card : ℝ) * ∏ idx : Neg2 (l + 1),
            ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ) := by
        exact_mod_cast prod_card_leaf2_eq_root_neg2 W₁ W₂ (l + 1) false
      have hcongr := congrArg (fun x : ℝ => x⁻¹) hleft
      simpa only [Finset.prod_inv_distrib, mul_inv] using hcongr
    have hpart : (∏ idx : Neg2 (l + 1),
        ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹) =
        (∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹) *
        (∏ idx ∈
          Finset.univ \ J₂,
            ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ J₂)]
    have hcancel : (∏ idx ∈
        Finset.univ \ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)) *
        (∏ idx ∈ Finset.univ \ J₂,
          ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹) =
          1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun idx _ => mul_inv_cancel₀ (hpos_neg idx).ne'
    rw [hleaf_inv, hpart]
    calc _ =
        (W₁.card : ℝ)⁻¹ *
        (∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹) *
          ((∏ idx ∈ Finset.univ \ J₂,
            ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)) *
           (∏ idx ∈
             Finset.univ \ J₂,
               ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹)) :=
             by ring
      _ = _ := by rw [hcancel, mul_one]
  have hmu_ge : θ * (W₁.card : ℝ)⁻¹ ≤ mu2 E'' false u₀ := by
    unfold mu2; rw [le_div_iff₀ hEpos]
    calc θ * (W₁.card : ℝ)⁻¹ * (E''.card : ℝ) =
        θ * (E''.card : ℝ) / (W₁.card : ℝ) := by ring
      _ ≤ _ := by simpa [binaryAlphabet] using hu₀_deg
  have hmu_pos : 0 < mu2 E'' false u₀ := lt_of_lt_of_le (by positivity) hmu_ge
  have hsum_ub : ∑ p ∈ S_filt, nuTop hEsub π l σ₁ σ₂ p ≤
      (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) * (W₁.card : ℝ)⁻¹ *
      ∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹ := by
    calc ∑ p ∈ S_filt, nuTop hEsub π l σ₁ σ₂ p
        ≤ ∑ _p ∈ S_filt, ((ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
            ∏ idx : Leaf2 (l + 1),
              ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) :=
          Finset.sum_le_sum hp_ub
      _ = (S_filt.card : ℝ) * ((ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
            ∏ idx : Leaf2 (l + 1),
              ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) :=
              by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∏ idx ∈ Finset.univ \ J₂,
        ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)) *
            ((ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
            ∏ idx : Leaf2 (l + 1),
              ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hcard_le
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
      _ = (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
            ((∏ idx ∈ Finset.univ \ J₂,
              ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)) *
             (∏ idx : Leaf2 (l + 1),
               ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹)) := by ring
      _ = _ := by rw [hprod_id]; ring
  have hinv_le : (mu2 E'' false u₀)⁻¹ ≤ θ⁻¹ * (W₁.card : ℝ) := by
    have hleft := (inv_le_inv₀ hmu_pos (mul_pos hθ (inv_pos.mpr hW1pos))).mpr hmu_ge
    rwa [mul_inv, inv_inv] at hleft
  rw [div_eq_mul_inv]
  calc (∑ p ∈ S_filt, nuTop hEsub π l σ₁ σ₂ p) * (mu2 E'' false u₀)⁻¹
      ≤ ((ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) * (W₁.card : ℝ)⁻¹ *
          ∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹) *
          (θ⁻¹ * (W₁.card : ℝ)) :=
        mul_le_mul hsum_ub hinv_le (inv_nonneg.mpr hmu_pos.le)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
    _ = θ⁻¹ * (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
          ((W₁.card : ℝ)⁻¹ * (W₁.card : ℝ)) *
          ∏ idx ∈ J₂,
            ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹ := by ring
    _ = _ := by rw [inv_mul_cancel₀ hW1pos.ne', mul_one]

lemma resample_leaf_core {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    {K : ℕ} (hK2 : 2 ≤ K) {θ δ η ε c₁ : ℝ} (hθ1 : θ ≤ 1)
    (hθ_lb : (K : ℝ) ^ (-ε) ≤
      θ) (hsmall : 20 * η + 6 * δ + 4 * ε ≤ 0.01) (hc₁_pos : 0 < c₁)
    (S J₁ : Finset (Leaf2 (l + 1))) (hJ1_disjS : Disjoint J₁ S)
    (F : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (hF_sub : F ⊆ goodTop2 hEsub π l σ₁ σ₂ K θ δ)
    (hη_ge : ∀ p ∈ F, ∀ J : Finset (Leaf2 (l + 1)),
      leafRefLog W₁ W₂ K J - η ≤ hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ∧
      hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ≤ leafRefLog W₁ W₂ K J + η)
    (q : (idx : ↥S) → ↥(binaryAlphabet W₁ W₂ (leafType2 false idx.val)))
    (i_l : Fin k) (u_l : ↥(binaryAlphabet W₁ W₂ false))
    (box_l : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂)) (W_l : ℝ)
    (p_q : ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (P_leaf : ↥(ValidPair2 hEsub π l σ₁ σ₂) → Prop) [DecidablePred P_leaf]
    (hP_det : ∀ w₁ w₂, P_leaf w₁ → P_leaf w₂ →
      ∀ idx : ↥J₁, leafPair2 J₁ w₁ idx = leafPair2 J₁ w₂ idx)
    (hbox_spec : ∀ w ∈ box_l, w ∈ F ∧ outAtTop hEsub π false i_l w = u_l ∧
      leafPair2 S w = q)
    (hclip_S : ∀ w ∈ F, clippedMaxTop2 hEsub π K false i_l w = S)
    (hpqu : outAtTop hEsub π false i_l p_q = u_l) (hpqq : leafPair2 S p_q = q)
    (hWl_ge : c₁ * fibreMass (nuTop hEsub π l σ₁ σ₂) (fun w =>
      (outAtTop hEsub π false i_l w, leafPair2 S w)) p_q ≤ W_l) :
    (∑ w ∈ box_l.filter P_leaf, nuTop hEsub π l σ₁ σ₂ w) / W_l ≤
      c₁⁻¹ * (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) /
        ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) := by
  classical
  let ν := nuTop hEsub π l σ₁ σ₂
  have hν_pos := nuTop_pos hEne hEsub hk π l σ₁ σ₂
  have hν_nn : ∀ p, 0 ≤ ν p := fun p => (hν_pos p).le
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hW1pos : (0 : ℝ) < (W₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)
  have hW2pos : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)
  have hprodJ1_pos : 0 < ∏ idx ∈ J₁,
      ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) :=
    Finset.prod_pos fun idx _ =>
      by cases h : leafType2 false idx <;> simp [binaryAlphabet, hW1pos, hW2pos]
  by_cases hne : (box_l.filter P_leaf).Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    have hw₀_b := (Finset.mem_filter.mp hw₀).1
    have hw₀_p := (Finset.mem_filter.mp hw₀).2
    obtain ⟨hw₀F, hw₀u, hw₀q⟩ := hbox_spec w₀ hw₀_b
    have hη0 : 0 ≤ η := by linarith [(hη_ge w₀ hw₀F ∅).1, (hη_ge w₀ hw₀F ∅).2]
    have hε0 : 0 ≤ ε := by
      have hK_le : (K : ℝ) ^ (-ε) ≤ 1 := hθ_lb.trans hθ1
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hKpos _) hK_le
      rw [Real.log_rpow hKpos, Real.log_one] at hlog; nlinarith only [hlog, hlogK]
    have hδ0 : 0 ≤ δ := by
      have hfilter := ((Finset.mem_filter.mp (hF_sub hw₀F)).2.2.2.1 ∅).1
      have hK0 : hK K ν (leafPair2 (∅ : Finset (Leaf2 (l + 1)))) w₀ = 0 := by
        unfold hK surprisal fibreMass fibreAt
        have heq : (Finset.univ.filter fun q' : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
            leafPair2 (∅ : Finset (Leaf2 (l + 1))) q' = leafPair2 ∅ w₀) = Finset.univ := by
          ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          funext ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)
        rw [heq, nuTop_sum hEne hEsub hk π l σ₁ σ₂, Real.log_one]; ring
      have href0 : leafRefLog W₁ W₂ K (∅ : Finset (Leaf2 (l + 1))) = 0 := by
          unfold leafRefLog; simp
      dsimp only [ν] at hK0; linarith [hfilter, hK0, href0]
    have hsub_box : box_l.filter P_leaf ⊆
        fibreAt (fun w => (outAtTop hEsub π false i_l w, leafPair2 (S ∪ J₁) w)) w₀ := by
      intro w hw
      obtain ⟨_, hwu, hwq⟩ := hbox_spec w (Finset.mem_filter.mp hw).1
      have hwp := (Finset.mem_filter.mp hw).2
      refine (mem_fibreAt (fun w =>
        (outAtTop hEsub π false i_l w, leafPair2 (S ∪ J₁) w)) w₀ w).mpr
        (Prod.ext (hwu.trans hw₀u.symm) (funext fun ⟨idx, hidx⟩ => ?_))
      rcases Finset.mem_union.mp hidx with hS | hIndex
      · exact congrFun (hwq.trans hw₀q.symm) ⟨idx, hS⟩
      · exact hP_det w w₀ hwp hw₀_p ⟨idx, hIndex⟩
    have hvol_eq : fibreMass ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 S w)) p_q =
        fibreMass ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 S w)) w₀ := by
      unfold fibreMass; congr 1; ext w
      rw [mem_fibreAt, mem_fibreAt, Prod.mk.injEq, Prod.mk.injEq, hpqu, hw₀u, hpqq, hw₀q]
    have hclip_w₀ : scoreTop2 hEsub π K false i_l (S ∪ J₁) w₀ ≤
        scoreTop2 hEsub π K false i_l S w₀ + (6 * η + δ) := by
      have hmax : scoreTop2 hEsub π K false i_l (S ∪ J₁) w₀ ≤
          pMaxTop2 hEsub π K false i_l w₀ := by
        rw [scoreTop2_eq_scoreTree2 hEsub hk π K false i_l]; exact scoreTree2_le_pMaxTree2 ..
      have hclip := clip2_score_ge hEne hEsub hk π w₀ (hF_sub hw₀F)
        (hη_ge w₀ hw₀F) false i_l (exactMaxTop2 hEsub π K false i_l w₀)
      have heq_m : scoreTop2 hEsub π K false i_l (exactMaxTop2 hEsub π K false i_l w₀) w₀ =
          pMaxTop2 hEsub π K false i_l w₀ := by
        rw [scoreTop2_eq_scoreTree2 hEsub hk π K false i_l]; exact scoreTree2_exactMax ..
      have hclS : clippedMaxTop2 hEsub π K false i_l w₀ = S := hclip_S w₀ hw₀F
      dsimp only [clippedMaxTop2] at hclS
      have hclip' : pMaxTop2 hEsub π K false i_l w₀ - (6 * η + δ) ≤
          scoreTop2 hEsub π K false i_l S w₀ := by
        dsimp only at hclip; rw [heq_m, hclS] at hclip; exact hclip
      linarith
    have hcard_SJ : ((S ∪ J₁).card : ℝ) = (S.card : ℝ) + (J₁.card : ℝ) := by
      exact_mod_cast Finset.card_union_of_disjoint hJ1_disjS.symm
    have href_SJ : leafRefLog W₁ W₂ K (S ∪ J₁) =
        leafRefLog W₁ W₂ K S + leafRefLog W₁ W₂ K J₁ := by
      unfold leafRefLog; rw [Finset.sum_union hJ1_disjS.symm, add_div]
    have hSJ_lb := (hη_ge w₀ hw₀F (S ∪ J₁)).1
    have hS_ub := (hη_ge w₀ hw₀F S).2
    unfold scoreTop2 at hclip_w₀
    rw [iK_eq_hK, iK_eq_hK, hcard_SJ] at hclip_w₀
    have hdiff_h : leafRefLog W₁ W₂ K J₁ - ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) ≤
        hK K ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 (S ∪ J₁) w)) w₀ -
        hK K ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 S w)) w₀ := by
      dsimp only [ν] at hclip_w₀ ⊢
      linarith [hclip_w₀, href_SJ, hSJ_lb, hS_ub, hsmall, hη0, hδ0, hε0]
    have hv_SJ :=
        fibreMass_pos hν_pos
          (fun w => (outAtTop hEsub π false i_l w, leafPair2 (S ∪ J₁) w)) w₀
    have hv_S :=
      fibreMass_pos hν_pos (fun w => (outAtTop hEsub π false i_l w, leafPair2 S w)) w₀
    have hratio : fibreMass ν (fun w =>
        (outAtTop hEsub π false i_l w, leafPair2 (S ∪ J₁) w)) w₀ /
        fibreMass ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 S w)) w₀ ≤
        (K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) /
          ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) := by
      have hlog_prod : Real.log (∏ idx ∈
          J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) =
          ∑ idx ∈ J₁, Real.log
            ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) :=
        Real.log_prod fun idx _ => by
          cases h : leafType2 false idx <;> simp [binaryAlphabet, hW1pos.ne', hW2pos.ne']
      rw [← Real.log_le_log_iff (div_pos hv_SJ hv_S)
        (div_pos (Real.rpow_pos_of_pos hKpos _) hprodJ1_pos),
        Real.log_div hv_SJ.ne' hv_S.ne',
        Real.log_div (Real.rpow_pos_of_pos hKpos _).ne' hprodJ1_pos.ne',
        Real.log_rpow hKpos, hlog_prod]
      unfold hK surprisal leafRefLog at hdiff_h
      have hmul := mul_le_mul_of_nonneg_right hdiff_h hlogK.le
      have hcardJ₁_mem : ((∑ idx ∈ J₁, Real.log ((binaryAlphabet W₁ W₂ (leafType2
        false idx)).card : ℝ)) /
          Real.log (K : ℝ) -
          (0.8 * (J₁.card : ℝ) + 0.01)) * Real.log (K : ℝ) =
          (∑ idx ∈ J₁, Real.log
            ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) -
          (0.8 * (J₁.card : ℝ) + 0.01) * Real.log (K : ℝ) := by field_simp [hlogK.ne']
      have hlog :
          (-Real.log (fibreMass ν (fun w =>
          (outAtTop hEsub π false i_l w, leafPair2 (S ∪ J₁) w)) w₀) / Real.log (K : ℝ) -
          -Real.log (fibreMass ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 S w)) w₀) /
            Real.log (K : ℝ)) * Real.log (K : ℝ) =
          Real.log (fibreMass ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 S w)) w₀) -
          Real.log (fibreMass ν (fun w =>
            (outAtTop hEsub π false i_l w, leafPair2 (S ∪ J₁) w)) w₀) := by
        field_simp [hlogK.ne']; ring
      rw [hcardJ₁_mem, hlog] at hmul; linarith
    have hnum_le : ∑ w ∈ box_l.filter P_leaf, ν w ≤
        fibreMass ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 (S ∪ J₁) w)) w₀ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ => hν_nn _
    have hWl_ge' : c₁ * fibreMass ν
        (fun w => (outAtTop hEsub π false i_l w, leafPair2 S w)) w₀ ≤
        W_l := by
      rwa [← hvol_eq]
    calc (∑ w ∈ box_l.filter P_leaf, ν w) / W_l
        ≤ fibreMass ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 (S ∪ J₁) w)) w₀ /
            (c₁ * fibreMass ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 S w)) w₀) :=
          div_le_div₀ hv_SJ.le hnum_le (mul_pos hc₁_pos hv_S) hWl_ge'
      _ = c₁⁻¹ *
          (fibreMass ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 (S ∪ J₁) w)) w₀ /
            fibreMass ν (fun w => (outAtTop hEsub π false i_l w, leafPair2 S w)) w₀) :=
              by field_simp
      _ ≤ c₁⁻¹ * ((K : ℝ) ^ ((0.8 : ℝ) * (J₁.card : ℝ) + 0.01) /
            ∏ idx ∈ J₁, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hc₁_pos.le)
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, zero_div]
    exact div_nonneg (by positivity) hprodJ1_pos.le

lemma resample_neg_sum_core {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    {K : ℕ} (hK2 : 2 ≤ K) {θ δ η ε c₁ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hρ_lb : (K : ℝ) ^ (-ε) ≤ (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)))
    (hθ_lb : (K : ℝ) ^ (-ε) ≤ θ) (hsmall : 20 * η + 6 * δ + 4 * ε ≤ 0.01)
    (hneg_fac : θ⁻¹ * ((E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)) * θ)⁻¹ ^
      (3 * 2 ^ (l + 1) - 2) ≤ (K : ℝ) ^ (0.01 : ℝ))
    (hc₁_pos : 0 < c₁) (i₁ i₂ : Fin k) (S : Finset (Leaf2 (l + 1)))
    (F : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (hF_sub : F ⊆ goodTop2 hEsub π l σ₁ σ₂ K θ δ)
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
    (Z_uv : ℝ) (hZ_ge : c₁ * fibreMass (nuTop hEsub π l σ₁ σ₂)
      (fun w => (outAtTop hEsub π false i₁ w, outAtTop hEsub π false i₂ w)) p₀ ≤ Z_uv)
    (Q_supp : Finset ((idx : ↥S) → ↥(binaryAlphabet W₁ W₂ (leafType2 false idx.val))))
    (hQ_p₀ : leafPair2 S p₀ ∈ Q_supp)
    (qWeight : ((idx : ↥S) → ↥(binaryAlphabet W₁ W₂ (leafType2 false idx.val))) → ℝ)
    (hqW_def : ∀ q, qWeight q =
      (∑ w ∈ A_uv.filter (fun w => leafPair2 S w = q), nuTop hEsub π l σ₁ σ₂ w) / Z_uv)
    (J₂ : Finset (Neg2 (l + 1))) (P_neg : ↥(ValidPair2 hEsub π l σ₁ σ₂) →
      Prop) [DecidablePred P_neg]
    (i_n : Fin k) (hi_n : i_n = i₁ ∨ i_n = i₂)
    (u_n : ↥(binaryAlphabet W₁ W₂ false))
    (box_n : ((idx : ↥S) → ↥(binaryAlphabet W₁ W₂ (leafType2 false idx.val))) →
      Finset ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (W_n : ((idx : ↥S) → ↥(binaryAlphabet W₁ W₂ (leafType2 false idx.val))) → ℝ)
    (hbox_n : ∀ q ∈ Q_supp, box_n q = F.filter fun w =>
      outAtTop hEsub π false i_n w = u_n ∧ leafPair2 S w = q)
    (hWn_ge : ∀ q ∈ Q_supp, ∃ p_q ∈ A_uv, leafPair2 S p_q = q ∧
      outAtTop hEsub π false i_n p_q = u_n ∧
      c₁ * fibreMass (nuTop hEsub π l σ₁ σ₂) (fun w =>
        (outAtTop hEsub π false i_n w, leafPair2 S w)) p_q ≤ W_n q)
    (ha2 : ∃ a₂ : (idx : ↥J₂) → ↥(binaryAlphabet W₁ W₂ (negType2 false idx.val)),
      ∀ w, P_neg w → ∀ idx : ↥J₂,
        neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i_n false w).val idx.val = a₂ idx) :
    ∑ q ∈
      Q_supp,
      qWeight q * ((∑ w ∈ (box_n q).filter P_neg, nuTop hEsub π l σ₁ σ₂ w) / W_n q) ≤
      c₁⁻¹ ^ 2 * (K : ℝ) ^ (0.13 : ℝ) /
        ∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ) := by
  classical
  obtain ⟨a₂, ha₂⟩ := ha2
  let ν := nuTop hEsub π l σ₁ σ₂
  have hν_pos := nuTop_pos hEne hEsub hk π l σ₁ σ₂
  have hν_nn : ∀ p, 0 ≤ ν p := fun p => (hν_pos p).le
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hZ_pos : 0 < Z_uv := lt_of_lt_of_le (mul_pos hc₁_pos (fibreMass_pos hν_pos _ p₀)) hZ_ge
  let uFn := outAtTop hEsub π false i₁ (l := l) (σ₁ := σ₁) (σ₂ := σ₂)
  let vFn := outAtTop hEsub π false i₂ (l := l) (σ₁ := σ₁) (σ₂ := σ₂)
  let qFn := leafPair2 (hEsub := hEsub) (π := π) (σ₁ := σ₁) (σ₂ := σ₂) S
  have hq_ratio : ∀ q ∈ Q_supp,
      qWeight q / W_n q ≤ c₁⁻¹ ^ 2 * (K : ℝ) ^ (0.12 : ℝ) / mu2 E'' false u_n := by
    intro q hq
    obtain ⟨p_q, hpqA, hpqq, hpqu, hWn_q⟩ := hWn_ge q hq
    obtain ⟨hpqF, hpq_u1, hpq_u2⟩ := hA_spec p_q hpqA
    have hvol_uv_eq : fibreMass ν (fun w => (uFn w, vFn w)) p_q = fibreMass ν (fun w =>
        (uFn w, vFn w)) p₀ := by
      unfold fibreMass; congr 1; ext w; dsimp only [uFn, vFn]
      rw [mem_fibreAt, mem_fibreAt, Prod.mk.injEq, Prod.mk.injEq, hpq_u1, hpq_u2]
    have hqnum_le : ∑ w ∈ A_uv.filter (fun w => qFn w = q), ν w ≤
        fibreMass ν (fun w => (uFn w, vFn w, qFn w)) p_q := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => hν_nn _
      obtain ⟨hwA, hwq⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, hwu1, hwu2⟩ := hA_spec w hwA
      exact (mem_fibreAt ..).mpr (Prod.ext (hwu1.trans hpq_u1.symm)
        (Prod.ext (hwu2.trans hpq_u2.symm) (hwq.trans hpqq.symm)))
    have hgap :=
      conditional_surprisal_difference_le hW₁ hW₂ hEne hEsub hk π hK2 hθ hθ1 hρ_lb hθ_lb
      hsmall p_q (hF_sub hpqF) (hη_ge p_q hpqF) i₁ i₂ i_n
      (by
        rcases hi_n with rfl | rfl
        · exact hF_loss1 p_q hpqF
        · exact hF_loss2 p_q hpqF)
      S (by
        rcases hi_n with rfl | rfl
        · exact hF_clip1 p_q hpqF
        · exact hF_clip2 p_q hpqF)
    have hv_uvQ := fibreMass_pos hν_pos (fun w => (uFn w, vFn w, qFn w)) p_q
    have hv_uv := fibreMass_pos hν_pos (fun w => (uFn w, vFn w)) p_q
    have hv_nQ := fibreMass_pos hν_pos (fun w => (outAtTop hEsub π false i_n w, qFn w)) p_q
    have hv_n : fibreMass ν (outAtTop hEsub π false i_n) p_q = mu2 E'' false u_n := by
      rw [← hpqu]; exact fibreMass_top_outAt hEne hEsub hk π false i_n p_q
    have hmu_pos : 0 < mu2 E'' false u_n := by rw [← hv_n]; exact fibreMass_pos hν_pos _ p_q
    have hvol_ratio : fibreMass ν (fun w => (uFn w, vFn w, qFn w)) p_q /
        (fibreMass ν (fun w => (uFn w, vFn w)) p_q *
          fibreMass ν (fun w => (outAtTop hEsub π false i_n w, qFn w)) p_q) ≤
        (K : ℝ) ^ (0.12 : ℝ) / mu2 E'' false u_n := by
      rw [← Real.log_le_log_iff (div_pos hv_uvQ (mul_pos hv_uv hv_nQ))
          (div_pos (Real.rpow_pos_of_pos hKpos _) hmu_pos),
        Real.log_div hv_uvQ.ne' (mul_pos hv_uv hv_nQ).ne',
        Real.log_mul hv_uv.ne' hv_nQ.ne',
        Real.log_div (Real.rpow_pos_of_pos hKpos _).ne' hmu_pos.ne',
        Real.log_rpow hKpos]
      dsimp only at hgap
      unfold hK surprisal at hgap
      dsimp only [ν, uFn, vFn, qFn] at hv_n ⊢
      rw [hv_n] at hgap
      have hmul := mul_le_mul_of_nonneg_right hgap hlogK.le
      have hleft :
          ((-Real.log (fibreMass ν (fun w => (outAtTop hEsub π false i_n w, qFn w)) p_q) /
          Real.log (K : ℝ) -
          -Real.log (mu2 E'' false u_n) / Real.log (K : ℝ)) -
          (-Real.log (fibreMass ν (fun w => (uFn w, vFn w, qFn w)) p_q) / Real.log (K : ℝ) -
          -Real.log (fibreMass ν (fun w => (uFn w, vFn w)) p_q) / Real.log (K : ℝ))) *
            Real.log (K : ℝ) =
          Real.log (fibreMass ν (fun w => (uFn w, vFn w, qFn w)) p_q) -
          Real.log (fibreMass ν (fun w => (uFn w, vFn w)) p_q) -
          Real.log (fibreMass ν (fun w => (outAtTop hEsub π false i_n w, qFn w)) p_q) +
          Real.log (mu2 E'' false u_n) := by field_simp [hlogK.ne']; ring
      rw [hleft] at hmul; linarith
    have hZ_ge' : c₁ * fibreMass ν (fun w => (uFn w, vFn w)) p_q ≤ Z_uv := by
        rw [hvol_uv_eq]; exact hZ_ge
    rw [hqW_def q, div_div]
    calc (∑ w ∈ A_uv.filter (fun w => qFn w = q), ν w) / (Z_uv * W_n q)
        ≤ fibreMass ν (fun w => (uFn w, vFn w, qFn w)) p_q /
            ((c₁ * fibreMass ν (fun w => (uFn w, vFn w)) p_q) *
             (c₁ * fibreMass ν (fun w => (outAtTop hEsub π false i_n w, qFn w)) p_q)) :=
          div_le_div₀ hv_uvQ.le hqnum_le
            (mul_pos (mul_pos hc₁_pos hv_uv) (mul_pos hc₁_pos hv_nQ))
            (mul_le_mul hZ_ge' hWn_q (mul_pos hc₁_pos hv_nQ).le hZ_pos.le)
      _ = c₁⁻¹ ^ 2 * (fibreMass ν (fun w => (uFn w, vFn w, qFn w)) p_q /
            (fibreMass ν (fun w => (uFn w, vFn w)) p_q *
             fibreMass ν (fun w => (outAtTop hEsub π false i_n w, qFn w)) p_q)) := by field_simp
      _ ≤ c₁⁻¹ ^ 2 * ((K : ℝ) ^ (0.12 : ℝ) / mu2 E'' false u_n) :=
          mul_le_mul_of_nonneg_left hvol_ratio (by positivity)
      _ = _ := by ring
  have hsum_disj : ∑ q ∈ Q_supp, ∑ w ∈ (box_n q).filter P_neg, ν w ≤
      ∑ w ∈ F.filter (fun w => outAtTop hEsub π false i_n w = u_n ∧
        ∀ idx : ↥J₂,
          neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i_n false w).val idx.val = a₂ idx),
        ν w := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => hν_nn _
      obtain ⟨q, hq, hwb⟩ := Finset.mem_biUnion.mp hw
      rw [hbox_n q hq] at hwb
      obtain ⟨hw1, hwn⟩ := Finset.mem_filter.mp hwb
      obtain ⟨hwF, hwu, _⟩ := Finset.mem_filter.mp hw1
      exact Finset.mem_filter.mpr ⟨hwF, hwu, ha₂ w hwn⟩
    · intro q₁ hq₁ q₂ hq₂ hne
      exact disjoint_left.mpr fun w hleft hright => by
        dsimp only at hleft hright
        rw [hbox_n q₁ hq₁] at hleft; rw [hbox_n q₂ hq₂] at hright
        exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp hleft).1).2.2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hright).1).2.2)
  have hu_n_deg : θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ false).card : ℝ) ≤
      (deg2 E'' false u_n : ℝ) := by
    obtain ⟨p_q, hpqA, _, hpqu, _⟩ := hWn_ge (leafPair2 S p₀) hQ_p₀
    rw [← hpqu]; exact (Finset.mem_filter.mp (hF_sub (hA_spec p_q hpqA).1)).2.2.1 false i_n
  have hprob_neg := prob_neg2_and_goodDeg_le hW₁ hW₂ hEne hEsub hk π hθ hθ1 i_n F
    (fun p hp => (Finset.mem_filter.mp (hF_sub hp)).2.1) u_n hu_n_deg J₂ a₂
  have hmu_pos : 0 < mu2 E'' false u_n := by
    have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
    unfold mu2
    exact div_pos (lt_of_lt_of_le (by positivity) hu_n_deg) hEpos
  calc ∑ q ∈ Q_supp, qWeight q * ((∑ w ∈ (box_n q).filter P_neg, ν w) / W_n q)
      = ∑ q ∈ Q_supp, (qWeight q / W_n q) * (∑ w ∈ (box_n q).filter P_neg, ν w) :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ q ∈ Q_supp, (c₁⁻¹ ^ 2 * (K : ℝ) ^ (0.12 : ℝ) / mu2 E'' false u_n) *
          (∑ w ∈ (box_n q).filter P_neg, ν w) :=
        Finset.sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_right (hq_ratio q hq) (Finset.sum_nonneg fun _ _ => hν_nn _)
    _ = c₁⁻¹ ^ 2 * (K : ℝ) ^ (0.12 : ℝ) *
          ((∑ q ∈ Q_supp, ∑ w ∈ (box_n q).filter P_neg, ν w) / mu2 E'' false u_n) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ c₁⁻¹ ^ 2 * (K : ℝ) ^ (0.12 : ℝ) *
          ((∑ w ∈ F.filter (fun w => outAtTop hEsub π false i_n w = u_n ∧
            ∀ idx : ↥J₂,
              neg2 hEsub π (pairToNode hEsub π l σ₁ σ₂ i_n false w).val idx.val = a₂ idx),
            ν w) / mu2 E'' false u_n) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_disj hmu_pos.le) (by positivity)
    _ ≤ c₁⁻¹ ^ 2 * (K : ℝ) ^ (0.12 : ℝ) *
          ((K : ℝ) ^ (0.01 : ℝ) *
            ∏ idx ∈ J₂,
              ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (hprob_neg.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hneg_fac (Finset.prod_nonneg fun _ _ => by positivity)
    _ = c₁⁻¹ ^ 2 * (K : ℝ) ^ (0.13 : ℝ) /
          ∏ idx ∈ J₂, ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ) := by
        rw [Finset.prod_inv_distrib, div_eq_mul_inv]
        have hKadd : (K : ℝ) ^ (0.12 : ℝ) * (K : ℝ) ^ (0.01 : ℝ) =
            (K : ℝ) ^ (0.13 : ℝ) := by
          rw [← Real.rpow_add hKpos]; norm_num
        calc c₁⁻¹ ^ 2 * (K : ℝ) ^ (0.12 : ℝ) *
              ((K : ℝ) ^ (0.01 : ℝ) *
                (∏ idx ∈ J₂,
                  ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ))⁻¹)
            = c₁⁻¹ ^ 2 * ((K : ℝ) ^ (0.12 : ℝ) * (K : ℝ) ^ (0.01 : ℝ)) *
              (∏ idx ∈ J₂,
                ((binaryAlphabet W₁ W₂ (negType2 false idx)).card : ℝ))⁻¹ := by
                ring
          _ = _ := by rw [hKadd]

end ScoresAndClipping

end TripleSums
