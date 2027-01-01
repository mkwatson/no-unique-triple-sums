/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Subadditivity

/-!
We select consecutive levels of a ternary tree with small total loss and bound the probability
of a bad window. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section RecursiveMaximizersAndTelescoping

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `S₃`-symmetrized regular event on `Tree3 α (l + 1)`. -/
noncomputable def goodEvent3Sym (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (l : ℕ) (s δ : ℝ) : Finset (Tree3 α (l + 1)) :=
  open scoped Classical in
  Finset.univ.filter fun ω =>
    ∀ σ : Equiv.Perm (Fin 3), permNode3 σ ω ∈ goodEvent3 T E_3 l s δ

lemma goodEvent3Sym_subset (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (l : ℕ) (s δ : ℝ) :
    goodEvent3Sym T E_3 l s δ ⊆ goodEvent3 T E_3 l s δ := by
  intro ω hω
  have hfilter := (Finset.mem_filter.mp hω).2 (Equiv.refl _)
  have hid : permNode3 (Equiv.refl (Fin 3)) ω = ω := by cases ω; rfl
  rwa [hid] at hfilter

omit [Fintype α] [DecidableEq α] in
lemma permNode3_mul {l : ℕ} (σ τ : Equiv.Perm (Fin 3)) (ω : Tree3 α (l + 1)) :
    permNode3 σ (permNode3 τ ω) = permNode3 (σ * τ) ω := by
  cases ω
  apply (nodeEquiv l).injective
  funext i
  simp [nodeEquiv, child3_permNode3]
  rfl

lemma goodEvent3Sym_perm (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (l : ℕ) (s δ : ℝ) (σ : Equiv.Perm (Fin 3)) (ω : Tree3 α (l + 1)) :
    permNode3 σ ω ∈ goodEvent3Sym T E_3 l s δ ↔ ω ∈ goodEvent3Sym T E_3 l s δ := by
  simp only [goodEvent3Sym, Finset.mem_filter, Finset.mem_univ, true_and, permNode3_mul]
  constructor
  · intro h τ
    have := h (τ * σ⁻¹)
    simpa [mul_assoc] using this
  · intro h τ; exact h (τ * σ)

lemma goodEvent3Sym_compl_mass_le (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (E_3 : Finset (Fin 3 → α)) (l : ℕ) (s δ : ℝ) (hs : 1 < s) :
    ∑ ω ∈ Finset.univ \ goodEvent3Sym T E_3 l s δ, unif3 α (l + 1) ω ≤
      6 * (((Finset.univ \ E_3).card : ℝ) / ((Fintype.card α : ℝ) ^ 3) +
        (goodEvent3QuadCount l : ℝ) * Real.exp (-(δ * Real.log s))) := by
  classical
  let B := Finset.univ \ goodEvent3 T E_3 l s δ
  have hcov : Finset.univ \ goodEvent3Sym T E_3 l s δ ⊆
      (Finset.univ : Finset (Equiv.Perm (Fin 3))).biUnion fun σ =>
        B.map (permNode3 σ).symm.toEmbedding := by
    intro ω hω
    have hnot : ω ∉ goodEvent3Sym T E_3 l s δ := (Finset.mem_sdiff.mp hω).2
    simp only [goodEvent3Sym, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    obtain ⟨σ, hσ⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_map.mpr
      ⟨permNode3 σ ω, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hσ⟩, ?_⟩⟩
    exact (permNode3 σ).symm_apply_apply ω
  have hmap_mass (σ : Equiv.Perm (Fin 3)) :
      ∑ ω ∈ B.map (permNode3 σ).symm.toEmbedding, unif3 α (l + 1) ω =
        ∑ ω ∈ B, unif3 α (l + 1) ω := by
    rw [Finset.sum_map]; rfl
  have hnn : ∀ ω, 0 ≤ unif3 α (l + 1) ω := fun ω => (unif3_pos hne (l + 1) ω).le
  calc ∑ ω ∈ Finset.univ \ goodEvent3Sym T E_3 l s δ, unif3 α (l + 1) ω
      ≤ ∑ ω ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))).biUnion
          (fun σ => B.map (permNode3 σ).symm.toEmbedding), unif3 α (l + 1) ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ => hnn ω
    _ ≤ ∑ σ : Equiv.Perm (Fin 3),
          ∑ ω ∈ B.map (permNode3 σ).symm.toEmbedding, unif3 α (l + 1) ω :=
        sum_biUnion_le_of_nonneg hnn
    _ = 6 * ∑ ω ∈ B, unif3 α (l + 1) ω := by
        simp_rw [hmap_mass]
        rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Equiv.Perm (Fin 3)) =
          6 by decide,
          nsmul_eq_mul]; norm_num
    _ ≤ 6 * (((Finset.univ \ E_3).card : ℝ) / ((Fintype.card α : ℝ) ^ 3) +
          (goodEvent3QuadCount l : ℝ) * Real.exp (-(δ * Real.log s))) :=
        mul_le_mul_of_nonneg_left (goodEvent3_compl_mass_le hne T E_3 l s δ hs) (by norm_num)

/-- Leaf-index permutation `(i, j) ↦ (σ i, j)` corresponding to `permNode3 σ`. -/
def permLeaf3 {l : ℕ} (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Leaf3 (l + 1)) :=
  Equiv.prodCongr σ (Equiv.refl (Leaf3 l))

lemma scoreAt_permNode3 (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    {l : ℕ} (s lam : ℝ) (σ : Equiv.Perm (Fin 3)) (a : Fin 3)
    (J : Finset (Leaf3 (l + 1))) (ω : Tree3 α (l + 1)) :
    scoreAt s lam (fun u => outTriple T u a) (J.map (permLeaf3 σ).toEmbedding) (permNode3 σ ω) =
      scoreAt s lam (fun u => outTriple T u (σ.symm a)) J ω := by
  let e := permNode3 (α := α) (l := l) σ
  let eL := permLeaf3 (l := l) σ
  unfold scoreAt
  rw [Finset.card_map]
  congr 1
  unfold iN pointwiseInfo surprisal
  have hν : ∀ u, unif3 α (l + 1) (e u) = unif3 α (l + 1) u := fun _ => rfl
  have hout : (fun u => outTriple T u a) ∘ e = fun u => outTriple T u (σ.symm a) := by
    funext u; exact outTriple_permNode3 T hTeq σ u a
  have hleft : fibreMass (unif3 α (l + 1)) (fun u => outTriple T u a) (e ω) =
      fibreMass (unif3 α (l + 1)) (fun u => outTriple T u (σ.symm a)) ω := by
    rw [fibreMass_equiv e _ _ hν _ ω, hout]
  have hleaf_eq : ∀ u v : Tree3 α (l + 1),
      leafSub (J.map eL.toEmbedding) (e u) = leafSub (J.map eL.toEmbedding) (e v) ↔
        leafSub J u = leafSub J v := by
    intro u v
    rw [leafSub_eq_iff, leafSub_eq_iff]
    constructor
    · intro h ⟨i, j⟩ hij
      have h' := h (σ i, j) (Finset.mem_map.mpr ⟨(i, j), hij, rfl⟩)
      simpa [e, leafAt_permNode3] using h'
    · intro h ⟨i, j⟩ hij
      obtain ⟨⟨i', j'⟩, hij', heq⟩ := Finset.mem_map.mp hij
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simpa [e, leafAt_permNode3] using h (i', j') hij'
  have hright : fibreMass (unif3 α (l + 1)) (leafSub (J.map eL.toEmbedding)) (e ω) =
      fibreMass (unif3 α (l + 1)) (leafSub J) ω := by
    rw [fibreMass_equiv e _ _ hν _ ω]
    unfold fibreMass; congr 1; ext u; simp only [mem_fibreAt, Function.comp, hleaf_eq]
  have hthird : fibreMass (unif3 α (l + 1))
        (fun u => (outTriple T u a, leafSub (J.map eL.toEmbedding) u)) (e ω) =
      fibreMass (unif3 α (l + 1)) (fun u => (outTriple T u (σ.symm a), leafSub J u)) ω := by
    rw [fibreMass_equiv e _ _ hν _ ω]
    unfold fibreMass; congr 1; ext u
    simp only [mem_fibreAt, Function.comp, Prod.mk.injEq, hleaf_eq]
    rw [outTriple_permNode3 T hTeq σ u a, outTriple_permNode3 T hTeq σ ω a]
  rw [hleft, hright, hthird]

lemma pMaxAt_permNode3 (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    {l : ℕ} (s lam : ℝ) (σ : Equiv.Perm (Fin 3)) (a : Fin 3) (ω : Tree3 α (l + 1)) :
    pMaxAt s lam (fun u => outTriple T u a) (permNode3 σ ω) =
      pMaxAt s lam (fun u => outTriple T u (σ.symm a)) ω := by
  let eL := permLeaf3 (l := l) σ
  unfold pMaxAt
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun K _ => ?_
    let J := K.map eL.symm.toEmbedding
    have hK : J.map eL.toEmbedding = K := by ext x; simp [J]
    rw [← hK, scoreAt_permNode3 T hTeq s lam σ a J ω]
    exact Finset.le_sup' (fun J' => scoreAt s lam (fun u => outTriple T u (σ.symm a)) J' ω)
      (Finset.mem_univ J)
  · refine Finset.sup'_le _ _ fun J _ => ?_
    rw [← scoreAt_permNode3 T hTeq s lam σ a J ω]
    exact Finset.le_sup' (fun K => scoreAt s lam (fun u => outTriple T u a) K (permNode3 σ ω))
      (Finset.mem_univ _)

/-- Score loss at height `l + 1`: `∑_b p_l(x_b) - ∑_a p_{l+1}(u_a)`. -/
noncomputable def loss3 (T : Equiv.Perm (Fin 3 → α)) (s lam : ℝ) {l : ℕ}
    (ω : Tree3 α (l + 1)) : ℝ :=
  (∑ b : Fin 3, pMaxAt s lam (root3 T) (child3 ω b)) -
    (∑ a : Fin 3, pMaxAt s lam (fun u => outTriple T u a) ω)

lemma loss3_permNode3 (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    {l : ℕ} (s lam : ℝ) (σ : Equiv.Perm (Fin 3)) (ω : Tree3 α (l + 1)) :
    loss3 T s lam (permNode3 σ ω) = loss3 T s lam ω := by
  unfold loss3
  have hleft : ∑ b : Fin 3, pMaxAt s lam (root3 T) (child3 (permNode3 σ ω) b) =
      ∑ b : Fin 3, pMaxAt s lam (root3 T) (child3 ω b) := by
    simp_rw [child3_permNode3]
    exact Equiv.sum_comp σ.symm (fun b => pMaxAt s lam (root3 T) (child3 ω b))
  have hright : ∑ a : Fin 3, pMaxAt s lam (fun u => outTriple T u a) (permNode3 σ ω) =
      ∑ a : Fin 3, pMaxAt s lam (fun u => outTriple T u a) ω := by
    simp_rw [pMaxAt_permNode3 T hTeq s lam σ _ ω]
    exact Equiv.sum_comp σ.symm (fun a => pMaxAt s lam (fun u => outTriple T u a) ω)
  rw [hleft, hright]

/-- Recursive approximate maximizer `S_l(ω)` of `pMaxAt s lam (root3 T) ω`. -/
noncomputable def chosenMax (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) : ∀ l : ℕ, Tree3 α l → Finset (Leaf3 l)
  | 0, ω => exactMaxAt s lam (root3 T) ω
  | l + 1, ω =>
    open scoped Classical in
    let S (b : Fin 3) := chosenMax T E_3 s lam δ l (child3 ω b)
    let B0 := embedChildLeaves 0 (S 0) ∪ embedChildLeaves 1 (S 1) ∪ embedChildLeaves 2 (S 2)
    let A0 := exactMaxAt s lam (root3 T) ω ∩ B0
    if ω ∈ goodEvent3Sym T E_3 l s δ ∧ loss3 T s lam ω < 1 / 10
    then A0 else exactMaxAt s lam (root3 T) ω

/-- Equivariant clipped maximizer `A'_a(ω)` for output `a : Fin 3` at height `l + 1`, pulled
back from `chosenMax ... (l + 1) (permNode3 (shiftFin3 a) ω)` so its expected cardinality is
identically `expD3 (l + 1)` with zero tie-breaking error. -/
noncomputable def clippedMax (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (l : ℕ) (a : Fin 3) (ω : Tree3 α (l + 1)) : Finset (Leaf3 (l + 1)) :=
  (chosenMax T E_3 s lam δ (l + 1) (permNode3 (shiftFin3 a) ω)).map
    (permLeaf3 (shiftFin3 a)).symm.toEmbedding

/-- Union of the three children's chosen maximizers embedded into `Leaf3 (l + 1)`. -/
noncomputable def childrenUnion (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (l : ℕ) (ω : Tree3 α (l + 1)) : Finset (Leaf3 (l + 1)) :=
  embedChildLeaves 0 (chosenMax T E_3 s lam δ l (child3 ω 0)) ∪
  embedChildLeaves 1 (chosenMax T E_3 s lam δ l (child3 ω 1)) ∪
  embedChildLeaves 2 (chosenMax T E_3 s lam δ l (child3 ω 2))

lemma card_childrenUnion (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (l : ℕ) (ω : Tree3 α (l + 1)) :
    (childrenUnion T E_3 s lam δ l ω).card =
      ∑ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card := by
  let S (b : Fin 3) := chosenMax T E_3 s lam δ l (child3 ω b)
  have hd01 : Disjoint (embedChildLeaves 0 (S 0)) (embedChildLeaves 1 (S 1)) :=
    disjoint_left.mpr fun x hzero hleft => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hzero
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hleft
      have hfst := congrArg Prod.fst h
      simp at hfst
  have hd012 : Disjoint (embedChildLeaves 0 (S 0) ∪ embedChildLeaves 1 (S 1))
      (embedChildLeaves 2 (S 2)) :=
    disjoint_left.mpr fun x hzeroOne hright => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hright
      rcases Finset.mem_union.mp hzeroOne with hzero | hleft
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hzero
        have hfst := congrArg Prod.fst h
        simp at hfst
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hleft
        have hfst := congrArg Prod.fst h
        simp at hfst
  have hinj (b : Fin 3) : (embedChildLeaves b (S b)).card = (S b).card :=
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  unfold childrenUnion
  rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
    hinj 0, hinj 1, hinj 2, Fin.sum_univ_three]

lemma childrenUnion_permNode3 (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (l : ℕ) (σ : Equiv.Perm (Fin 3)) (ω : Tree3 α (l + 1)) :
    childrenUnion T E_3 s lam δ l (permNode3 σ ω) =
      (childrenUnion T E_3 s lam δ l ω).map (permLeaf3 σ).toEmbedding := by
  have hmem_cu : ∀ (ω' : Tree3 α (l + 1)) (x : Leaf3 (l + 1)),
      x ∈ childrenUnion T E_3 s lam δ l ω' ↔
        x.2 ∈ chosenMax T E_3 s lam δ l (child3 ω' x.1) := by
    intro ω' x
    unfold childrenUnion
    have hunion := (Finset.mem_union (a := x)
      (s := embedChildLeaves 0 (chosenMax T E_3 s lam δ l (child3 ω' 0)) ∪
            embedChildLeaves 1 (chosenMax T E_3 s lam δ l (child3 ω' 1)))
      (t := embedChildLeaves 2 (chosenMax T E_3 s lam δ l (child3 ω' 2)))).trans
      (or_congr (Finset.mem_union (a := x)) Iff.rfl)
    refine hunion.trans ?_
    rw [mem_embedChildLeaves, mem_embedChildLeaves, mem_embedChildLeaves]
    rcases x with ⟨i, j⟩
    fin_cases i <;> simp
  refine Finset.ext fun x => ?_
  rw [hmem_cu, child3_permNode3, Finset.mem_map]
  constructor
  · intro hj
    refine ⟨((σ.symm x.1, x.2) : Leaf3 (l + 1)), ?_, ?_⟩
    · exact (hmem_cu ω (σ.symm x.1, x.2)).mpr hj
    · rcases x with ⟨i, j⟩
      change (σ (σ.symm i), j) = (i, j)
      simp
  · rintro ⟨y, hy, hmap⟩
    rcases x with ⟨i, j⟩
    rcases y with ⟨k, j'⟩
    change (σ k, j') = (i, j) at hmap
    obtain ⟨hki, rfl⟩ := Prod.mk.inj hmap
    have hk : σ.symm i = k := by rw [← hki, Equiv.symm_apply_apply]
    dsimp only
    rw [hk]
    exact (hmem_cu ω (k, j')).mp hy

/-- Unconditional size bound `|(chosenMax ... l ω)| ≤ 2` and approximation gap `≤ 4^l * δ`. -/
lemma chosenMax_spec (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (E_3 : Finset (Fin 3 → α)) {s lam δ : ℝ} (hs : 1 < s) (hlam : 2 < 3 * lam)
    (hδ : 0 ≤ δ) (hcard : (Fintype.card α : ℝ) ≤ s ^ 2) :
    ∀ (l : ℕ) (ω : Tree3 α l),
      (chosenMax T E_3 s lam δ l ω).card ≤ 2 ∧
      pMaxAt s lam (root3 T) ω - (4 : ℝ) ^ l * δ ≤
        scoreAt s lam (root3 T) (chosenMax T E_3 s lam δ l ω) ω := by
  intro l
  induction l with
  | zero =>
    intro ω
    refine ⟨maximizer_card_le_two hne s lam hs hlam hcard (root3 T)
        (fibreMass_unif3_root3 hne T 0) ω _ (scoreAt_exactMaxAt s lam (root3 T) ω), ?_⟩
    rw [chosenMax, scoreAt_exactMaxAt]
    have : (0 : ℝ) ≤ (4 : ℝ) ^ 0 * δ := by positivity
    linarith
  | succ l ih =>
    intro ω
    classical
    unfold chosenMax
    split_ifs with hcond
    · let S (b : Fin 3) := chosenMax T E_3 s lam δ l (child3 ω b)
      have hA_card : (exactMaxAt s lam (root3 T) ω).card ≤ 2 :=
        maximizer_card_le_two hne s lam hs hlam hcard (root3 T)
          (fibreMass_unif3_root3 hne T (l + 1)) ω _ (scoreAt_exactMaxAt s lam (root3 T) ω)
      refine ⟨(Finset.card_le_card Finset.inter_subset_left).trans hA_card, ?_⟩
      have hclip := clip_score_ge hne T E_3 ω (goodEvent3Sym_subset T E_3 l s δ hcond.1) S
        (fun b => (ih (child3 ω b)).1) (fun b => (ih (child3 ω b)).2)
        0 (exactMaxAt s lam (root3 T) ω) hA_card
      have hroot_eq : (fun u : Tree3 α (l + 1) => outTriple T u 0) = root3 T :=
        funext fun u => (root3_eq_outTriple_zero T u).symm
      rw [hroot_eq, scoreAt_exactMaxAt] at hclip
      have hpow : 3 * ((4 : ℝ) ^ l * δ) + δ ≤ (4 : ℝ) ^ (l + 1) * δ := by
        rw [pow_succ']
        have hl_one : (1 : ℝ) ≤ (4 : ℝ) ^ l := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    · refine ⟨maximizer_card_le_two hne s lam hs hlam hcard (root3 T)
          (fibreMass_unif3_root3 hne T (l + 1)) ω _ (scoreAt_exactMaxAt s lam (root3 T) ω), ?_⟩
      rw [scoreAt_exactMaxAt]
      have : (0 : ℝ) ≤ (4 : ℝ) ^ (l + 1) * δ := by positivity
      linarith

/-- Approximation and subset properties of `clippedMax ... a ω`. -/
lemma clippedMax_spec (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → α)) {s lam δ : ℝ} (hs : 1 < s) (hlam : 2 < 3 * lam)
    (hδ : 0 ≤ δ) (hcard : (Fintype.card α : ℝ) ≤ s ^ 2)
    (l : ℕ) (a : Fin 3) (ω : Tree3 α (l + 1)) :
    (clippedMax T E_3 s lam δ l a ω).card ≤ 2 ∧
    pMaxAt s lam (fun u => outTriple T u a) ω - (4 : ℝ) ^ (l + 1) * δ ≤
      scoreAt s lam (fun u => outTriple T u a) (clippedMax T E_3 s lam δ l a ω) ω ∧
    (ω ∈ goodEvent3Sym T E_3 l s δ ∧ loss3 T s lam ω < 1 / 10 →
      clippedMax T E_3 s lam δ l a ω ⊆ childrenUnion T E_3 s lam δ l ω) := by
  let σ := shiftFin3 a
  let eL := permLeaf3 (l := l) σ
  have hsp := chosenMax_spec hne T E_3 hs hlam hδ hcard (l + 1) (permNode3 σ ω)
  have hroot_eq : (fun u : Tree3 α (l + 1) => outTriple T u 0) = root3 T :=
    funext fun u => (root3_eq_outTriple_zero T u).symm
  have hmap_back : (clippedMax T E_3 s lam δ l a ω).map eL.toEmbedding =
      chosenMax T E_3 s lam δ (l + 1) (permNode3 σ ω) := by
    ext x; simp [clippedMax, eL, σ]
  have hscore_eq : scoreAt s lam (fun u => outTriple T u a)
      (clippedMax T E_3 s lam δ l a ω) ω =
      scoreAt s lam (root3 T) (chosenMax T E_3 s lam δ (l + 1) (permNode3 σ ω))
        (permNode3 σ ω) := by
    have hTeqSpec := scoreAt_permNode3 T hTeq s lam σ 0 (clippedMax T E_3 s lam δ l a ω) ω
    rw [hmap_back, hroot_eq, shiftFin3_symm_zero] at hTeqSpec
    exact hTeqSpec.symm
  have hpmax_eq : pMaxAt s lam (fun u => outTriple T u a) ω =
      pMaxAt s lam (root3 T) (permNode3 σ ω) := by
    have hTeqSpec := pMaxAt_permNode3 T hTeq s lam σ 0 ω
    rw [hroot_eq, shiftFin3_symm_zero] at hTeqSpec
    exact hTeqSpec.symm
  refine ⟨by rw [clippedMax, Finset.card_map]; exact hsp.1,
    by rw [hpmax_eq, hscore_eq]; exact hsp.2, fun hcond => ?_⟩
  have hcond' : permNode3 σ ω ∈ goodEvent3Sym T E_3 l s δ ∧
      loss3 T s lam (permNode3 σ ω) < 1 / 10 :=
    ⟨(goodEvent3Sym_perm T E_3 l s δ σ ω).mpr hcond.1,
      by rw [loss3_permNode3 T hTeq s lam σ ω]; exact hcond.2⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  have hyB : y ∈ childrenUnion T E_3 s lam δ l (permNode3 σ ω) := by
    unfold chosenMax at hy
    rw [ite_eq_left hcond'] at hy
    exact (Finset.mem_inter.mp hy).2
  rw [childrenUnion_permNode3] at hyB
  obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hyB
  have hzx : eL.symm y = z := by
    have : eL z = y := hzy
    rw [← this, eL.symm_apply_apply]
  change eL.symm y ∈ childrenUnion T E_3 s lam δ l ω
  rw [hzx]
  exact hz

/-- Expected global score `P_l = E[p_l(root_l)]` under `unif3 α l`. -/
noncomputable def expP3 (T : Equiv.Perm (Fin 3 → α)) (s lam : ℝ) (l : ℕ) : ℝ :=
  ∑ ω : Tree3 α l, unif3 α l ω * pMaxAt s lam (root3 T) ω

/-- Expected chosen maximizer size `D_l = E[|S_l|]` under `unif3 α l`. -/
noncomputable def expD3 (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (l : ℕ) : ℝ :=
  ∑ ω : Tree3 α l, unif3 α l ω * ((chosenMax T E_3 s lam δ l ω).card : ℝ)

/-- By `S₃`-equivariance of `T`, `pMaxAt` for `outTriple T · a` has the exact same expectation
as `pMaxAt` for `root3 T`. -/
lemma sum_pMaxAt_outAt_eq (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (s lam : ℝ) (l : ℕ) (a : Fin 3) :
    ∑ ω : Tree3 α (l + 1), unif3 α (l + 1) ω * pMaxAt s lam (fun u => outTriple T u a) ω =
      expP3 T s lam (l + 1) := by
  let σ := shiftFin3 a
  let e := permNode3 (α := α) (l := l) σ
  have hroot_eq : (fun u : Tree3 α (l + 1) => outTriple T u 0) = root3 T :=
    funext fun u => (root3_eq_outTriple_zero T u).symm
  have hpoint : ∀ ω : Tree3 α (l + 1),
      pMaxAt s lam (fun u => outTriple T u a) ω = pMaxAt s lam (root3 T) (e ω) := fun ω => by
    have hTeqSpec := pMaxAt_permNode3 T hTeq s lam σ 0 ω
    rw [hroot_eq, shiftFin3_symm_zero] at hTeqSpec
    exact hTeqSpec.symm
  unfold expP3
  rw [← Equiv.sum_comp e (fun ω => unif3 α (l + 1) ω * pMaxAt s lam (root3 T) ω)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [hpoint ω]; rfl

/-- Exact equivariance of `clippedMax` cardinality expectation: `E[|A'_a|] = D_{l+1}`. -/
lemma sum_card_clippedMax_eq (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (l : ℕ) (a : Fin 3) :
    ∑ ω : Tree3 α (l + 1), unif3 α (l + 1) ω *
        ((clippedMax T E_3 s lam δ l a ω).card : ℝ) =
      expD3 T E_3 s lam δ (l + 1) := by
  let e := permNode3 (α := α) (l := l) (shiftFin3 a)
  unfold expD3
  rw [← Equiv.sum_comp e (fun ω => unif3 α (l + 1) ω *
    ((chosenMax T E_3 s lam δ (l + 1) ω).card : ℝ))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [clippedMax, Finset.card_map]
  rfl

private lemma sum_triple_prod {β : Type*} [Fintype β] (f g h : β → ℝ) :
    (∑ x : β, f x) * ((∑ y : β, g y) * (∑ z : β, h z)) =
      ∑ x : β, ∑ y : β, ∑ z : β, f x * (g y * h z) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

/-- Marginal expectation of child `b`'s `pMaxAt` equals `expP3 T s lam l`. -/
lemma sum_pMaxAt_child_eq (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (s lam : ℝ) (l : ℕ) (b : Fin 3) :
    ∑ ω : Tree3 α (l + 1), unif3 α (l + 1) ω * pMaxAt s lam (root3 T) (child3 ω b) =
      expP3 T s lam l := by
  let e : Tree3 α l × (Tree3 α l × Tree3 α l) ≃ Tree3 α (l + 1) :=
    { toFun := fun p => .node p.1 p.2.1 p.2.2
      invFun := fun t => (child3 t 0, (child3 t 1, child3 t 2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun t => by cases t; rfl }
  have hν : ∀ p, unif3 α (l + 1) (e p) =
      unif3 α l p.1 * (unif3 α l p.2.1 * unif3 α l p.2.2) := by
    intro p; unfold unif3
    rw [card_tree3, card_tree3, pow_succ', ← mul_inv, ← mul_inv, ← Nat.cast_mul,
      ← Nat.cast_mul, ← pow_add, ← pow_add]; ring_nf
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsum := unif3_sum hne l
  unfold expP3
  fin_cases b
  · simp_rw [hν]; dsimp only [e, child3]
    calc ∑ x : Tree3 α l, ∑ y : Tree3 α l, ∑ z : Tree3 α l,
          unif3 α l x * (unif3 α l y * unif3 α l z) * pMaxAt s lam (root3 T) x
        = (∑ x : Tree3 α l, unif3 α l x * pMaxAt s lam (root3 T) x) *
            ((∑ y : Tree3 α l, unif3 α l y) * (∑ z : Tree3 α l, unif3 α l z)) := by
          rw [sum_triple_prod]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [hsum, mul_one, mul_one]
  · simp_rw [hν]; dsimp only [e, child3]
    calc ∑ x : Tree3 α l, ∑ y : Tree3 α l, ∑ z : Tree3 α l,
          unif3 α l x * (unif3 α l y * unif3 α l z) * pMaxAt s lam (root3 T) y
        = (∑ x : Tree3 α l, unif3 α l x) *
            ((∑ y : Tree3 α l, unif3 α l y * pMaxAt s lam (root3 T) y) *
              (∑ z : Tree3 α l, unif3 α l z)) := by
          rw [sum_triple_prod]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [hsum, one_mul, mul_one]
  · simp_rw [hν]; dsimp only [e, child3]
    calc ∑ x : Tree3 α l, ∑ y : Tree3 α l, ∑ z : Tree3 α l,
          unif3 α l x * (unif3 α l y * unif3 α l z) * pMaxAt s lam (root3 T) z
        = (∑ x : Tree3 α l, unif3 α l x) * ((∑ y : Tree3 α l, unif3 α l y) *
            (∑ z : Tree3 α l, unif3 α l z * pMaxAt s lam (root3 T) z)) := by
          rw [sum_triple_prod]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [hsum, one_mul, one_mul]

/-- Exact same marginal expectation identity for `chosenMax` size `D_l`. -/
lemma sum_card_chosenMax_child_eq (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (E_3 : Finset (Fin 3 → α)) (s lam δ : ℝ) (l : ℕ) (b : Fin 3) :
    ∑ ω : Tree3 α (l + 1), unif3 α (l + 1) ω *
        ((chosenMax T E_3 s lam δ l (child3 ω b)).card : ℝ) =
      expD3 T E_3 s lam δ l := by
  let e : Tree3 α l × (Tree3 α l × Tree3 α l) ≃ Tree3 α (l + 1) :=
    { toFun := fun p => .node p.1 p.2.1 p.2.2
      invFun := fun t => (child3 t 0, (child3 t 1, child3 t 2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun t => by cases t; rfl }
  have hν : ∀ p, unif3 α (l + 1) (e p) =
      unif3 α l p.1 * (unif3 α l p.2.1 * unif3 α l p.2.2) := by
    intro p; unfold unif3
    rw [card_tree3, card_tree3, pow_succ', ← mul_inv, ← mul_inv, ← Nat.cast_mul,
      ← Nat.cast_mul, ← pow_add, ← pow_add]; ring_nf
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsum := unif3_sum hne l
  unfold expD3
  fin_cases b
  · simp_rw [hν]; dsimp only [e, child3]
    calc ∑ x : Tree3 α l, ∑ y : Tree3 α l, ∑ z : Tree3 α l,
          unif3 α l x * (unif3 α l y * unif3 α l z) * ((chosenMax T E_3 s lam δ l x).card : ℝ)
        = (∑ x : Tree3 α l, unif3 α l x * ((chosenMax T E_3 s lam δ l x).card : ℝ)) *
            ((∑ y : Tree3 α l, unif3 α l y) * (∑ z : Tree3 α l, unif3 α l z)) := by
          rw [sum_triple_prod]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [hsum, mul_one, mul_one]
  · simp_rw [hν]; dsimp only [e, child3]
    calc ∑ x : Tree3 α l, ∑ y : Tree3 α l, ∑ z : Tree3 α l,
          unif3 α l x * (unif3 α l y * unif3 α l z) * ((chosenMax T E_3 s lam δ l y).card : ℝ)
        = (∑ x : Tree3 α l, unif3 α l x) *
            ((∑ y : Tree3 α l, unif3 α l y * ((chosenMax T E_3 s lam δ l y).card : ℝ)) *
              (∑ z : Tree3 α l, unif3 α l z)) := by
          rw [sum_triple_prod]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [hsum, one_mul, mul_one]
  · simp_rw [hν]; dsimp only [e, child3]
    calc ∑ x : Tree3 α l, ∑ y : Tree3 α l, ∑ z : Tree3 α l,
          unif3 α l x * (unif3 α l y * unif3 α l z) * ((chosenMax T E_3 s lam δ l z).card : ℝ)
        = (∑ x : Tree3 α l, unif3 α l x) * ((∑ y : Tree3 α l, unif3 α l y) *
            (∑ z : Tree3 α l, unif3 α l z * ((chosenMax T E_3 s lam δ l z).card : ℝ))) := by
          rw [sum_triple_prod]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [hsum, one_mul, one_mul]

/-- Exact expected loss identity `E[loss3] = 3 * (P_l - P_{l+1})`. -/
lemma exp_loss3_eq (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (s lam : ℝ) (l : ℕ) :
    ∑ ω : Tree3 α (l + 1), unif3 α (l + 1) ω * loss3 T s lam ω =
      3 * (expP3 T s lam l - expP3 T s lam (l + 1)) := by
  have hleft : ∑ ω : Tree3 α (l + 1), unif3 α (l + 1) ω * loss3 T s lam ω =
      (∑ b : Fin 3, ∑ ω : Tree3 α (l + 1),
        unif3 α (l + 1) ω * pMaxAt s lam (root3 T) (child3 ω b)) -
      (∑ a : Fin 3, ∑ ω : Tree3 α (l + 1),
        unif3 α (l + 1) ω * pMaxAt s lam (fun u => outTriple T u a) ω) := by
    unfold loss3
    simp_rw [mul_sub, Finset.mul_sum]
    rw [Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_comm
  rw [hleft]
  simp_rw [sum_pMaxAt_child_eq hne T s lam l, sum_pMaxAt_outAt_eq T hTeq s lam l]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  ring

private lemma loss3_union_le {β : Type*} [DecidableEq β]
    (A' : Fin 3 → Finset β) (B : Finset β) {loss_v lam d1 d2 : ℝ}
    (hlam9 : 9 / 10 < lam) (hd12 : d1 ≤ d2) (hd2 : d2 < 1 / 10)
    (hmain : lam * (((A' 0).card + (A' 1).card + (A' 2).card : ℝ) -
        ((A' 0 ∪ A' 1 ∪ A' 2).card : ℝ)) ≤ loss_v + d1)
    (hsubB : loss_v < 1 / 10 → A' 0 ∪ A' 1 ∪ A' 2 ⊆ B) :
    -d2 ≤ loss_v ∧
      (loss_v < 1 / 10 →
        (A' 0).card + (A' 1).card + (A' 2).card = (A' 0 ∪ A' 1 ∪ A' 2).card ∧
        (A' 0).card + (A' 1).card + (A' 2).card ≤ B.card ∧
        Disjoint (A' 0) (A' 1) ∧ Disjoint (A' 0) (A' 2) ∧ Disjoint (A' 1) (A' 2)) := by
  have hU_le : (A' 0 ∪ A' 1 ∪ A' 2).card ≤ (A' 0).card + (A' 1).card + (A' 2).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hmult_nn : (0 : ℝ) ≤ ((A' 0).card + (A' 1).card + (A' 2).card : ℝ) -
      ((A' 0 ∪ A' 1 ∪ A' 2).card : ℝ) := by
    have : ((A' 0 ∪ A' 1 ∪ A' 2).card : ℝ) ≤
        ((A' 0).card + (A' 1).card + (A' 2).card : ℝ) := by
      exact_mod_cast hU_le
    linarith
  refine ⟨by have : 0 ≤ lam * (((A' 0).card + (A' 1).card + (A' 2).card : ℝ) -
      ((A' 0 ∪ A' 1 ∪ A' 2).card : ℝ)) := mul_nonneg (by linarith) hmult_nn; linarith,
    fun hlt => ?_⟩
  have heq_card : (A' 0).card + (A' 1).card + (A' 2).card = (A' 0 ∪ A' 1 ∪ A' 2).card := by
    by_contra hne_c
    have hge1 : (1 : ℝ) ≤ ((A' 0).card + (A' 1).card + (A' 2).card : ℝ) -
        ((A' 0 ∪ A' 1 ∪ A' 2).card : ℝ) := by
      have hlt_n : (A' 0 ∪ A' 1 ∪ A' 2).card + 1 ≤ (A' 0).card + (A' 1).card + (A' 2).card :=
          by
        omega
      have hlt_r : ((A' 0 ∪ A' 1 ∪ A' 2).card : ℝ) + 1 ≤
          ((A' 0).card + (A' 1).card + (A' 2).card : ℝ) := by exact_mod_cast hlt_n
      linarith
    have hlam_ge : lam ≤ lam * (((A' 0).card + (A' 1).card + (A' 2).card : ℝ) -
        ((A' 0 ∪ A' 1 ∪ A' 2).card : ℝ)) := by
      simpa using mul_le_mul_of_nonneg_left hge1 (by linarith : (0 : ℝ) ≤ lam)
    linarith
  have hleB : (A' 0).card + (A' 1).card + (A' 2).card ≤ B.card :=
    heq_card ▸ Finset.card_le_card (hsubB hlt)
  have h01_inter : (A' 0 ∩ A' 1).card = 0 := by
    have hleft := Finset.card_union_add_card_inter (A' 0) (A' 1)
    have hright := Finset.card_union_le (A' 0 ∪ A' 1) (A' 2)
    omega
  have h012_inter : ((A' 0 ∪ A' 1) ∩ A' 2).card = 0 := by
    have hleft := Finset.card_union_le (A' 0) (A' 1)
    have hright := Finset.card_union_add_card_inter (A' 0 ∪ A' 1) (A' 2)
    omega
  have hd01 : Disjoint (A' 0) (A' 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h01_inter)
  have hd012 : Disjoint (A' 0 ∪ A' 1) (A' 2) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h012_inter)
  exact ⟨heq_card, hleB, hd01, hd012.mono_left Finset.subset_union_left,
    hd012.mono_left Finset.subset_union_right⟩

/-- On `goodEvent3Sym`, `loss3 ≥ -(15 * 4^l * δ)` and when `loss3 < 1/10` the equivariant
clipped maximizers `A'_0, A'_1, A'_2` are pairwise disjoint subsets of `childrenUnion`. -/
lemma loss3_and_disjoint_on_good (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → α)) {l : ℕ} {s lam δ : ℝ}
    (hs : 1 <
      s) (hlam9 : 9 / 10 < lam) (hδ : 0 ≤ δ) (hδ_small : 15 * (4 : ℝ) ^ l * δ < 1 / 10)
    (hcard : (Fintype.card α : ℝ) ≤ s ^ 2)
    (ω : Tree3 α (l + 1)) (hgood : ω ∈ goodEvent3Sym T E_3 l s δ) :
    let A' (a : Fin 3) := clippedMax T E_3 s lam δ l a ω;
    -(15 * (4 : ℝ) ^ l * δ) ≤ loss3 T s lam ω ∧
      (loss3 T s lam ω < 1 / 10 →
        (A' 0).card + (A' 1).card + (A' 2).card = (A' 0 ∪ A' 1 ∪ A' 2).card ∧
        (A' 0).card + (A' 1).card + (A' 2).card ≤
          (childrenUnion T E_3 s lam δ l ω).card ∧
        Disjoint (A' 0) (A' 1) ∧ Disjoint (A' 0) (A' 2) ∧ Disjoint (A' 1) (A' 2)) := by
  intro A'
  have hlam3 : 2 < 3 * lam := by linarith
  have hsp (a : Fin 3) := clippedMax_spec hne T hTeq E_3 hs hlam3 hδ hcard l a ω
  have hsub := triple_subadd_on_good (lam := lam) hne T hTeq E_3 ω
    (goodEvent3Sym_subset T E_3 l s δ hgood) A' (fun a => (hsp a).1)
  have h1pow : (1 : ℝ) ≤ (4 : ℝ) ^ l := one_le_pow₀ (by norm_num)
  have hmain_alg : ∀ (p0 p1 p2 s0 s1 s2 q0 q1 q2 d csum cU : ℝ),
      p0 - d ≤ s0 → p1 - d ≤ s1 → p2 - d ≤ s2 →
      (s0 + s1 + s2) + lam * (csum - cU) ≤ (q0 + q1 + q2) + 2 * δ →
      lam * (csum - cU) ≤ ((q0 + q1 + q2) - (p0 + p1 + p2)) + (3 * d + 2 * δ) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hzero hleft hright hthird; linarith
  have hmain : lam * (((A' 0).card + (A' 1).card + (A' 2).card : ℝ) -
      ((A' 0 ∪ A' 1 ∪ A' 2).card : ℝ)) ≤
      loss3 T s lam ω + (3 * ((4 : ℝ) ^ (l + 1) * δ) + 2 * δ) := by
    unfold loss3
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsub
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    exact hmain_alg _ _ _ _ _ _ _ _ _ _ _ _ (hsp 0).2.1 (hsp 1).2.1 (hsp 2).2.1 hsub
  have herr_le : 3 * ((4 : ℝ) ^ (l + 1) * δ) + 2 * δ ≤ 15 * (4 : ℝ) ^ l * δ := by
    rw [pow_succ']; nlinarith only [h1pow, hδ]
  exact loss3_union_le A' (childrenUnion T E_3 s lam δ l ω) hlam9 herr_le hδ_small hmain
    fun hlt => Finset.union_subset
      (Finset.union_subset ((hsp 0).2.2 ⟨hgood, hlt⟩) ((hsp 1).2.2 ⟨hgood, hlt⟩))
      ((hsp 2).2.2 ⟨hgood, hlt⟩)

/-- Clean partition event at level `l`: `goodEvent3Sym`, `loss3 < 1/10`, and zero cardinality
drop `|A' 0| + |A' 1| + |A' 2| = |S 0| + |S 1| + |S 2|`. -/
noncomputable def exactPartEvent3 (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (l : ℕ) : Finset (Tree3 α (l + 1)) :=
  open scoped Classical in
  Finset.univ.filter fun ω =>
    ω ∈ goodEvent3Sym T E_3 l s δ ∧ loss3 T s lam ω < 1 / 10 ∧
      (∑ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card) =
        (∑ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card)

/-- Failure probability `b'_l = Pr(univ \ exactPartEvent3 l)`. -/
noncomputable def badProb3 (T : Equiv.Perm (Fin 3 → α)) (E_3 : Finset (Fin 3 → α))
    (s lam δ : ℝ) (l : ℕ) : ℝ :=
  ∑ ω ∈ Finset.univ \ exactPartEvent3 T E_3 s lam δ l, unif3 α (l + 1) ω

/-- Per-level telescoping bound for `badProb3 l`. -/
lemma badProb3_le (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → α)) {s lam δ : ℝ}
    (hs : 1 < s) (hlam9 : 9 / 10 < lam) (hδ : 0 ≤ δ) (hcard : (Fintype.card α : ℝ) ≤ s ^ 2)
    (l : ℕ) (hδ_small : 15 * (4 : ℝ) ^ l * δ < 1 / 10) :
    let η_g := ∑ ω ∈ Finset.univ \ goodEvent3Sym T E_3 l s δ, unif3 α (l + 1) ω
    badProb3 T E_3 s lam δ l ≤
      210 * (expP3 T s lam l - expP3 T s lam (l + 1)) +
      3 * (expD3 T E_3 s lam δ l - expD3 T E_3 s lam δ (l + 1)) +
      1050 * (4 : ℝ) ^ l * δ + 427 * η_g := by
  classical
  intro η_g
  let ν := unif3 α (l + 1)
  have hν_nn : ∀ ω, 0 ≤ ν ω := fun ω => (unif3_pos hne (l + 1) ω).le
  have hν_sum : ∑ ω : Tree3 α (l + 1), ν ω = 1 := unif3_sum hne (l + 1)
  have hlam3 : 2 < 3 * lam := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  let G := goodEvent3Sym T E_3 l s δ
  let G_ok := G.filter fun ω => loss3 T s lam ω < 1 / 10
  let B_loss := G.filter fun ω => 1 / 10 ≤ loss3 T s lam ω
  let B_drop := G_ok.filter fun ω =>
    (∑ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card) <
      (∑ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card)
  -- Bound `Pr(B_loss)` via `exp_loss3_eq` and `loss3 ≥ -6` off `G`.
  have hloss_ge_neg6 : ∀ ω : Tree3 α (l + 1), -6 ≤ loss3 T s lam ω := by
    intro ω
    unfold loss3
    have hp_nn (b : Fin 3) : 0 ≤ pMaxAt s lam (root3 T) (child3 ω b) :=
      pMaxAt_nonneg hne s lam (root3 T) (child3 ω b)
    have hp_le (a : Fin 3) : pMaxAt s lam (fun u => outTriple T u a) ω ≤ 2 :=
      pMaxAt_le_two hne s lam hs hlam0 hcard _ (fibreMass_unif3_outAt hne T hTeq a) ω
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    linarith [hp_nn 0, hp_nn 1, hp_nn 2, hp_le 0, hp_le 1, hp_le 2]
  let εL : ℝ := 15 * (4 : ℝ) ^ l * δ
  have hBloss_le : ∑ ω ∈ B_loss, ν ω ≤
      30 * (expP3 T s lam l - expP3 T s lam (l + 1)) + 150 * (4 : ℝ) ^ l * δ + 60 * η_g := by
    have hmark : (1 / 10 : ℝ) * ∑ ω ∈ B_loss, ν ω ≤
        ∑ ω ∈ G, ν ω * (loss3 T s lam ω + εL) := by
      calc (1 / 10 : ℝ) * ∑ ω ∈ B_loss, ν ω
          = ∑ ω ∈ B_loss, ν ω * (1 / 10 : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ ω ∈ B_loss, ν ω * (loss3 T s lam ω + εL) := by
            refine Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (hν_nn ω)
            have hfilter := (Finset.mem_filter.mp hω).2
            have hεL_nn : 0 ≤ εL := by positivity
            linarith
        _ ≤ ∑ ω ∈ G, ν ω * (loss3 T s lam ω + εL) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun ω hω _ => mul_nonneg (hν_nn ω) ?_
            have := (loss3_and_disjoint_on_good hne T hTeq E_3 hs hlam9 hδ hδ_small hcard ω
              hω).1
            dsimp only [εL]; linarith
    have hsplit : (∑ ω ∈ G, ν ω * loss3 T s lam ω) +
        (∑ ω ∈ Finset.univ \ G, ν ω * loss3 T s lam ω) =
        3 * (expP3 T s lam l - expP3 T s lam (l + 1)) := by
      rw [← exp_loss3_eq hne T hTeq s lam l]
      have hdis : Disjoint G (Finset.univ \ G) := disjoint_sdiff_self_right
      rw [← Finset.sum_union hdis, Finset.union_sdiff_of_subset (Finset.subset_univ G)]
    have hcompl_ge : -(6 * η_g) ≤ ∑ ω ∈ Finset.univ \ G, ν ω * loss3 T s lam ω := by
      calc -(6 * η_g) = ∑ ω ∈ Finset.univ \ G, ν ω * (-6 : ℝ) := by
            dsimp only [η_g, ν]; rw [← Finset.sum_mul]; ring
        _ ≤ ∑ ω ∈ Finset.univ \ G, ν ω * loss3 T s lam ω :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hloss_ge_neg6 ω) (hν_nn ω)
    have hG_eps : ∑ ω ∈ G, ν ω * εL ≤ εL := by
      rw [← Finset.sum_mul]
      have hG1 : ∑ ω ∈ G, ν ω ≤ 1 := by
        rw [← hν_sum]; exact Finset.sum_le_univ_sum_of_nonneg hν_nn
      have hε : 0 ≤ εL := by positivity
      nlinarith
    have hG_sum : ∑ ω ∈ G, ν ω * (loss3 T s lam ω + εL) =
        (∑ ω ∈ G, ν ω * loss3 T s lam ω) + ∑ ω ∈ G, ν ω * εL := by
      simp_rw [mul_add]; exact Finset.sum_add_distrib
    rw [hG_sum] at hmark
    dsimp only [εL] at hG_eps
    linarith
  -- Bound `Pr(univ \ G_ok) = η_g + Pr(B_loss)`.
  let b_l := ∑ ω ∈ Finset.univ \ G_ok, ν ω
  have hbl_eq : b_l ≤ η_g + ∑ ω ∈ B_loss, ν ω := by
    have hsub : Finset.univ \ G_ok ⊆ (Finset.univ \ G) ∪ B_loss := by
      intro ω hω
      by_cases hG : ω ∈ G
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, ?_⟩)
        have hnot := (Finset.mem_sdiff.mp hω).2
        simp only [G_ok, Finset.mem_filter, hG, true_and, not_lt] at hnot
        exact hnot
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hG⟩)
    calc b_l ≤ ∑ ω ∈ (Finset.univ \ G) ∪ B_loss, ν ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hν_nn ω
      _ ≤ η_g + ∑ ω ∈ B_loss, ν ω := sum_union_le_of_nonneg hν_nn
  -- Bound `Pr(B_drop) ≤ 3 * (D_l - D_{l+1}) + 6 * b_l`.
  let Δ (ω : Tree3 α (l + 1)) : ℝ :=
    ((∑ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card : ℕ) : ℝ) -
    ((∑ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card : ℕ) : ℝ)
  have hΔ_exp : ∑ ω : Tree3 α (l + 1), ν ω * Δ ω =
      3 * (expD3 T E_3 s lam δ l - expD3 T E_3 s lam δ (l + 1)) := by
    have hfilter : ∑ ω : Tree3 α (l + 1), ν ω * Δ ω =
        (∑ b : Fin 3, ∑ ω : Tree3 α (l + 1),
          ν ω * ((chosenMax T E_3 s lam δ l (child3 ω b)).card : ℝ)) -
        (∑ a : Fin 3, ∑ ω : Tree3 α (l + 1),
          ν ω * ((clippedMax T E_3 s lam δ l a ω).card : ℝ)) := by
      unfold Δ
      simp_rw [Nat.cast_sum, mul_sub, Finset.mul_sum]
      rw [Finset.sum_sub_distrib]
      congr 1 <;> exact Finset.sum_comm
    rw [hfilter]
    dsimp only [ν]
    simp_rw [sum_card_chosenMax_child_eq hne T E_3 s lam δ l,
      sum_card_clippedMax_eq T E_3 s lam δ l]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
  have hΔ_nn_Gok : ∀ ω ∈ G_ok, 0 ≤ Δ ω := by
    intro ω hω
    obtain ⟨hG, hlt⟩ := Finset.mem_filter.mp hω
    have hle := (loss3_and_disjoint_on_good hne T hTeq E_3 hs hlam9 hδ hδ_small hcard ω hG).2 hlt
    have hcardB := card_childrenUnion T E_3 s lam δ l ω
    have hleN : (∑ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card) ≤
        ∑ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card := by
      rw [Fin.sum_univ_three, ← hcardB]; exact hle.2.1
    have hleR : ((∑ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card : ℕ) : ℝ) ≤
        ((∑ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card : ℕ) : ℝ) := by
      exact_mod_cast hleN
    dsimp only [Δ]; linarith
  have hΔ_ge_neg6 : ∀ ω : Tree3 α (l + 1), -6 ≤ Δ ω := by
    intro ω
    have hA (a : Fin 3) : (clippedMax T E_3 s lam δ l a ω).card ≤ 2 :=
      (clippedMax_spec hne T hTeq E_3 hs hlam3 hδ hcard l a ω).1
    have hA_sum : ∑ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card ≤ 6 := by
      rw [Fin.sum_univ_three]; have := hA 0; have := hA 1; have := hA 2; omega
    have hAR : ((∑ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card : ℕ) : ℝ) ≤ 6 := by
      exact_mod_cast hA_sum
    have hSR : (0 : ℝ) ≤ ((∑ b : Fin 3,
        (chosenMax T E_3 s lam δ l (child3 ω b)).card : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [Δ]; linarith
  have hBdrop_le : ∑ ω ∈ B_drop, ν ω ≤
      3 * (expD3 T E_3 s lam δ l - expD3 T E_3 s lam δ (l + 1)) + 6 * b_l := by
    have hB_mem : ∑ ω ∈ B_drop, ν ω ≤ ∑ ω ∈ G_ok, ν ω * Δ ω := by
      calc ∑ ω ∈ B_drop, ν ω
          = ∑ ω ∈ B_drop, ν ω * (1 : ℝ) := by simp
        _ ≤ ∑ ω ∈ B_drop, ν ω * Δ ω := by
            refine Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (hν_nn ω)
            have hltN := (Finset.mem_filter.mp hω).2
            have hle1 : (∑ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card) + 1 ≤
                ∑ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card := hltN
            have hle1R : ((∑ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card : ℕ) : ℝ) +
                1 ≤
                ((∑ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card : ℕ) : ℝ) := by
              exact_mod_cast hle1
            dsimp only [Δ]; linarith
        _ ≤ ∑ ω ∈ G_ok, ν ω * Δ ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun ω hω _ => mul_nonneg (hν_nn ω) (hΔ_nn_Gok ω hω)
    have hsplit : (∑ ω ∈ G_ok, ν ω * Δ ω) +
        (∑ ω ∈ Finset.univ \ G_ok, ν ω * Δ ω) =
        3 * (expD3 T E_3 s lam δ l - expD3 T E_3 s lam δ (l + 1)) := by
      rw [← hΔ_exp]
      have hdis : Disjoint G_ok (Finset.univ \ G_ok) := disjoint_sdiff_self_right
      rw [← Finset.sum_union hdis, Finset.union_sdiff_of_subset (Finset.subset_univ G_ok)]
    have hcompl_ge : -(6 * b_l) ≤ ∑ ω ∈ Finset.univ \ G_ok, ν ω * Δ ω := by
      calc -(6 * b_l) = ∑ ω ∈ Finset.univ \ G_ok, ν ω * (-6 : ℝ) := by
            dsimp only [b_l, ν]; rw [← Finset.sum_mul]; ring
        _ ≤ ∑ ω ∈ Finset.univ \ G_ok, ν ω * Δ ω :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hΔ_ge_neg6 ω) (hν_nn ω)
    linarith
  -- Cover `univ \ exactPartEvent3` by `(univ \ G_ok) ∪ B_drop`.
  have hcov : Finset.univ \ exactPartEvent3 T E_3 s lam δ l ⊆ (Finset.univ \ G_ok) ∪ B_drop :=
      by
    intro ω hω
    by_cases hGok : ω ∈ G_ok
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hGok, ?_⟩)
      obtain ⟨hG, hlt⟩ := Finset.mem_filter.mp hGok
      have hle :=
          (loss3_and_disjoint_on_good hne T hTeq E_3 hs hlam9 hδ hδ_small hcard ω hG).2 hlt
      have hleN : (∑ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card) ≤
          ∑ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card := by
        rw [Fin.sum_univ_three, ← card_childrenUnion]; exact hle.2.1
      have hne_eq : (∑ a : Fin 3, (clippedMax T E_3 s lam δ l a ω).card) ≠
          ∑ b : Fin 3, (chosenMax T E_3 s lam δ l (child3 ω b)).card := by
        intro heq
        exact (Finset.mem_sdiff.mp hω).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG, hlt,
          heq⟩)
      omega
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hGok⟩)
  have htot : badProb3 T E_3 s lam δ l ≤ b_l + ∑ ω ∈ B_drop, ν ω := by
    unfold badProb3
    calc ∑ ω ∈ Finset.univ \ exactPartEvent3 T E_3 s lam δ l, ν ω
        ≤ ∑ ω ∈ (Finset.univ \ G_ok) ∪ B_drop, ν ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ => hν_nn ω
      _ ≤ b_l + ∑ ω ∈ B_drop, ν ω := sum_union_le_of_nonneg hν_nn
  linarith

/-- Telescoping window theorem: over `L ≥ 3` levels with uniform good-event failure `≤
  η₀` and
`15 * 4^L * δ < 1/10`, there exists `l < L - 2` such that `b'_l + b'_{l+1} + b'_{l+2} ≤ 3 *
(426 / L + 1050 * 4^L * δ + 427 * η₀)`. -/
theorem exists_good_window3 (hne : Nonempty α) (T : Equiv.Perm (Fin 3 → α))
    (hTeq : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → α), T (u ∘ σ) = (T u) ∘ σ)
    (E_3 : Finset (Fin 3 → α)) {s lam δ η₀ : ℝ}
    (hs : 1 < s) (hlam9 : 9 / 10 < lam) (hδ : 0 ≤ δ) (hcard : (Fintype.card α : ℝ) ≤ s ^ 2)
    (L : ℕ) (hL : 3 ≤ L) (hδ_small : 15 * (4 : ℝ) ^ L * δ < 1 / 10)
    (hη : ∀ l < L, ∑ ω ∈ Finset.univ \ goodEvent3Sym T E_3 l s δ, unif3 α (l + 1) ω ≤
      η₀) :
    ∃ l : ℕ, l + 2 < L ∧
      badProb3 T E_3 s lam δ l + badProb3 T E_3 s lam δ (l + 1) +
        badProb3 T E_3 s lam δ (l + 2) ≤
        3 * (426 / ((L - 2 : ℕ) : ℝ) + 1050 * (4 : ℝ) ^ L * δ + 427 * η₀) := by
  have hlam3 : 2 < 3 * lam := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  -- Sum `badProb3_le` over `l ∈ range L`.
  have hstep : ∀ l ∈ Finset.range L,
      badProb3 T E_3 s lam δ l ≤
        210 * (expP3 T s lam l - expP3 T s lam (l + 1)) +
        3 * (expD3 T E_3 s lam δ l - expD3 T E_3 s lam δ (l + 1)) +
        1050 * (4 : ℝ) ^ L * δ + 427 * η₀ := by
    intro l hl
    have hlL : l < L := Finset.mem_range.mp hl
    have h4le : (4 : ℝ) ^ l ≤ (4 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hlL.le
    have hδl : 15 * (4 : ℝ) ^ l * δ < 1 / 10 := by nlinarith
    have hcard' := badProb3_le hne T hTeq E_3 hs hlam9 hδ hcard l hδl
    have hηSpec := hη l hlL
    nlinarith
  have hne_win : (Finset.range (L - 2)).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  let f (l : ℕ) : ℝ := badProb3 T E_3 s lam δ l + badProb3 T E_3 s lam δ (l + 1) +
    badProb3 T E_3 s lam δ (l + 2)
  obtain ⟨l₀, hl₀, hl₀_min⟩ := (Finset.range (L - 2)).exists_min_image f hne_win
  have hshift_sum : ∀ c : ℕ, c ≤ 2 →
      ∑ l ∈ Finset.range (L - 2), badProb3 T E_3 s lam δ (l + c) ≤
        426 + ((L - 2 : ℕ) : ℝ) * (1050 * (4 : ℝ) ^ L * δ + 427 * η₀) := by
    intro c hc
    have htel (g : ℕ → ℝ) : ∑ l ∈ Finset.range (L - 2), (g (l + c) - g (l + c + 1)) =
        g c - g (L - 2 + c) := by
      generalize L - 2 = m
      induction m with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, show k + c + 1 = k + 1 + c by omega]; ring
    have hPc_le : expP3 T s lam c ≤ 2 := by
      unfold expP3
      calc ∑ ω : Tree3 α c, unif3 α c ω * pMaxAt s lam (root3 T) ω
          ≤ ∑ ω : Tree3 α c, unif3 α c ω * 2 :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (pMaxAt_le_two hne s lam hs hlam0 hcard (root3 T) (fibreMass_unif3_root3 hne T c) ω)
              (unif3_pos hne c ω).le
        _ = 2 := by rw [← Finset.sum_mul, unif3_sum hne c, one_mul]
    have hPend_nn : 0 ≤ expP3 T s lam (L - 2 + c) :=
      Finset.sum_nonneg fun ω _ =>
        mul_nonneg (unif3_pos hne _ ω).le (pMaxAt_nonneg hne s lam (root3 T) ω)
    have hDc_le : expD3 T E_3 s lam δ c ≤ 2 := by
      unfold expD3
      calc ∑ ω : Tree3 α c, unif3 α c ω * ((chosenMax T E_3 s lam δ c ω).card : ℝ)
          ≤ ∑ ω : Tree3 α c, unif3 α c ω * 2 :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (by exact_mod_cast (chosenMax_spec hne T E_3 hs hlam3 hδ hcard c ω).1)
              (unif3_pos hne c ω).le
        _ = 2 := by rw [← Finset.sum_mul, unif3_sum hne c, one_mul]
    have hDend_nn : 0 ≤ expD3 T E_3 s lam δ (L - 2 + c) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (unif3_pos hne _ ω).le (Nat.cast_nonneg _)
    calc ∑ l ∈ Finset.range (L - 2), badProb3 T E_3 s lam δ (l + c)
        ≤ ∑ l ∈ Finset.range (L - 2),
            (210 * (expP3 T s lam (l + c) - expP3 T s lam (l + c + 1)) +
              3 * (expD3 T E_3 s lam δ (l + c) - expD3 T E_3 s lam δ (l + c + 1)) +
              (1050 * (4 : ℝ) ^ L * δ + 427 * η₀)) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hlc : l + c < L := by have := Finset.mem_range.mp hl; omega
          linarith [hstep (l + c) (Finset.mem_range.mpr hlc)]
      _ = 210 * (expP3 T s lam c - expP3 T s lam (L - 2 + c)) +
          3 * (expD3 T E_3 s lam δ c - expD3 T E_3 s lam δ (L - 2 + c)) +
          ((L - 2 : ℕ) : ℝ) * (1050 * (4 : ℝ) ^ L * δ + 427 * η₀) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum,
            htel (expP3 T s lam), htel (expD3 T E_3 s lam δ),
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 426 + ((L - 2 : ℕ) : ℝ) * (1050 * (4 : ℝ) ^ L * δ + 427 * η₀) := by linarith
  have hsum_f_tight : ∑ l ∈ Finset.range (L - 2), f l ≤
      3 * (426 + ((L - 2 : ℕ) : ℝ) * (1050 * (4 : ℝ) ^ L * δ + 427 * η₀)) := by
    dsimp only [f]
    simp_rw [Finset.sum_add_distrib]
    have hsize := hshift_sum 0 (by omega)
    have hsize' := hshift_sum 1 (by omega)
    have hsize'' := hshift_sum 2 (by omega)
    simp only [add_zero] at hsize
    linarith
  have hmin_le : ((L - 2 : ℕ) : ℝ) * f l₀ ≤ ∑ l ∈ Finset.range (L - 2), f l := by
    calc ((L - 2 : ℕ) : ℝ) * f l₀
        = ∑ _l ∈ Finset.range (L - 2), f l₀ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ l ∈ Finset.range (L - 2), f l := Finset.sum_le_sum fun l hl => hl₀_min l hl
  have hL2_pos : (0 : ℝ) < ((L - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨l₀, by have := Finset.mem_range.mp hl₀; omega, ?_⟩
  have hdiv : f l₀ ≤
      3 * (426 + ((L - 2 : ℕ) : ℝ) * (1050 * (4 : ℝ) ^ L * δ + 427 * η₀)) /
      ((L - 2 : ℕ) : ℝ) := (le_div_iff₀' hL2_pos).mpr (hmin_le.trans hsum_f_tight)
  have hsimp : 3 * (426 + ((L - 2 : ℕ) : ℝ) * (1050 * (4 : ℝ) ^ L * δ + 427 * η₀)) /
      ((L - 2 : ℕ) : ℝ) =
      3 * (426 / ((L - 2 : ℕ) : ℝ) + 1050 * (4 : ℝ) ^ L * δ + 427 * η₀) := by
    rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ hL2_pos.ne']; ring
  exact hdiv.trans_eq hsimp

end RecursiveMaximizersAndTelescoping

end TripleSums
