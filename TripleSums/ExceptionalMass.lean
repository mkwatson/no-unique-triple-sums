/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.LeafPairs

/-!
We bound the probability of an exceptional pair at the top level of a binary tree. (Section 5
of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section GoodEventTop

variable {G : Type*} [DecidableEq G]

/-- Pointwise failure event for a single base-`K` submodularity quadruple. -/
noncomputable def badQuadK {Ω α β γ δ' : Type*} [Fintype Ω]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ']
    (K : ℕ) (δ : ℝ) (ν : Ω → ℝ)
    (p : Ω → α) (q : Ω → β) (r : Ω → γ) (sm : Ω → δ') : Finset Ω :=
  open scoped Classical in
  Finset.univ.filter fun w =>
    hK K ν p w + hK K ν q w + δ < hK K ν sm w + hK K ν r w

lemma badQuadK_mass_le {Ω α β γ δ' : Type*} [Fintype Ω]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ']
    {K : ℕ} (hK2 : 2 ≤ K) (δ : ℝ)
    (ν : Ω → ℝ) (hν : ∀ w, 0 < ν w) (hsum : ∑ w, ν w = 1)
    (p : Ω → α) (q : Ω → β) (r : Ω → γ) (sm : Ω → δ')
    (hp : ∀ u v, p u = p v → r u = r v)
    (hq : ∀ u v, q u = q v → r u = r v)
    (hsm : ∀ u v, p u = p v → q u = q v → sm u = sm v) :
    ∑ w ∈ badQuadK K δ ν p q r sm, ν w ≤ Real.exp (-(δ * Real.log (K : ℝ))) := by
  classical
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have heq : badQuadK K δ ν p q r sm =
      Finset.univ.filter fun w =>
        surprisal ν p w + surprisal ν q w + δ * Real.log (K : ℝ)
          < surprisal ν sm w + surprisal ν r w := by
    ext w
    unfold badQuadK
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hK]
    rw [show surprisal ν p w / Real.log (K : ℝ) + surprisal ν q w / Real.log (K : ℝ) + δ =
        (surprisal ν p w + surprisal ν q w + δ * Real.log (K : ℝ)) / Real.log (K : ℝ) by
        field_simp [hlogK.ne'],
      show surprisal ν sm w / Real.log (K : ℝ) + surprisal ν r w / Real.log (K : ℝ) =
        (surprisal ν sm w + surprisal ν r w) / Real.log (K : ℝ) by ring]
    exact div_lt_div_iff_of_pos_right hlogK
  rw [heq]
  exact submod_tail ν hν hsum p q r sm hp hq hsm (δ * Real.log (K : ℝ))

/-- Reference leaf-product log size `∑_{idx ∈ J} log |binaryAlphabet| / log K`. -/
noncomputable def leafRefLog (W₁ W₂ : Finset G) (K : ℕ) {l : ℕ}
    (J : Finset (Leaf2 (l + 1))) : ℝ :=
  (∑ idx ∈
    J, Real.log ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) / Real.log (K : ℝ)

/-- Degree-good pair predicate on `ValidPair2`. -/
def goodDegPair {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆ W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (θ : ℝ) {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : Prop :=
  goodDeg2 hEsub π θ p.val.1 ∧ goodDeg2 hEsub π θ p.val.2

/-- The regular event `goodTop2` on `ValidPair2 hEsub π l σ₁ σ₂`. -/
noncomputable def goodTop2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (l : ℕ) (σ₁ σ₂ : Shape2 k l)
    (K : ℕ) (θ δ : ℝ) : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
  open scoped Classical in
  let ν := nuTop hEsub π l σ₁ σ₂
  let M0 := inPairTop hEsub π (l := l) (σ₁ := σ₁) (σ₂ := σ₂)
  let outAt (b : Bool) (i : Fin k) :=
      outAtTop hEsub π b i (l := l) (σ₁ := σ₁) (σ₂ := σ₂)
  let badDeg : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
    Finset.univ.filter fun q => ¬ goodDegPair hEsub π θ q
  Finset.univ.filter fun p =>
    goodDegPair hEsub π θ p ∧
    (∀ (b : Bool) (i : Fin k),
      θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ b).card : ℝ) ≤
        (deg2 E'' b (outAt b i p) : ℝ)) ∧
    (∀ J : Finset (Leaf2 (l + 1)),
      hK K ν (leafPair2 J) p ≤ leafRefLog W₁ W₂ K J + δ ∧
      (∑ q ∈ badDeg ∩ fibreAt (leafPair2 J) p, ν q) <
        (1 / 2 : ℝ) * fibreMass ν (leafPair2 J) p) ∧
    (∀ (b : Bool) (i : Fin k) (A' B0 C : Finset (Leaf2 (l + 1))), A' ⊆ B0 →
      hK K ν (fun q => (M0 q, leafPair2 B0 q, leafPair2 C q)) p +
        hK K ν (fun q => (outAt b i q, leafPair2 A' q)) p ≤
      hK K ν (fun q => (outAt b i q, leafPair2 A' q, leafPair2 C q)) p +
        hK K ν (fun q => (M0 q, leafPair2 B0 q)) p + δ) ∧
    (∀ (i : Fin k) (A₁ A₂ : Finset (Leaf2 (l + 1))),
      hK K ν (fun q => (M0 q, leafPair2 (A₁ ∪ A₂) q)) p +
        hK K ν (leafPair2 (A₁ ∩ A₂)) p ≤
      hK K ν (fun q => (outAt false i q, leafPair2 A₁ q)) p +
        hK K ν (fun q => (outAt true i q, leafPair2 A₂ q)) p + δ) ∧
    (∀ (J₁ J₂ : Finset (Leaf2 l)),
      hK K ν (leafPair2 (embedLeaf2 false J₁ ∪ embedLeaf2 true J₂)) p ≤
      hK K ν (leafPair2 (embedLeaf2 false J₁)) p +
        hK K ν (leafPair2 (embedLeaf2 true J₂)) p + δ) ∧
    (∀ (i₁ i₂ : Fin k) (S : Finset (Leaf2 (l + 1))),
      hK K ν (fun q => (M0 q, leafPair2 S q)) p +
        hK K ν (fun q => (outAt false i₁ q, outAt false i₂ q)) p ≤
      hK K ν (fun q => (outAt false i₁ q, outAt false i₂ q, leafPair2 S q)) p +
        hK K ν M0 p + δ) ∧
    (∀ (i : Fin k) (S A₂ : Finset (Leaf2 (l + 1))),
      hK K ν (fun q => (M0 q, leafPair2 (S ∪ A₂) q)) p + hK K ν (outAt true i) p ≤
      hK K ν (fun q => (outAt true i q, leafPair2 A₂ q)) p +
        hK K ν (fun q => (M0 q, leafPair2 S q)) p + δ)

/-- Pointwise lower bound on `hK K nuTop (leafPair2 J) p` for every `p ∈ goodTop2`. -/
lemma hK_leafPair2_ge_on_goodTop2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {l : ℕ} {σ₁ σ₂ : Shape2 k l}
    {K : ℕ} (hK2 : 2 ≤ K) {θ δ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (p : ↥(ValidPair2 hEsub π l σ₁ σ₂))
    (hgood : p ∈ goodTop2 hEsub π l σ₁ σ₂ K θ δ) (J : Finset (Leaf2 (l + 1))) :
    let ρ : ℝ := (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ))
    leafRefLog W₁ W₂ K J -
        (Real.log 2 + ((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) * Real.log ((ρ * θ)⁻¹)) /
          Real.log (K : ℝ) ≤
      hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p := by
  classical
  intro ρ
  let ν := nuTop hEsub π l σ₁ σ₂
  let i₀ : Fin k := ⟨0, by omega⟩
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hW1pos : (0 : ℝ) < (W₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)
  have hW2pos : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have hρpos : 0 < ρ := div_pos hEpos (mul_pos hW1pos hW2pos)
  have hmem := (Finset.mem_filter.mp hgood).2
  have hlt := (hmem.2.2.1 J).2
  let badDeg : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
    Finset.univ.filter fun q => ¬ goodDegPair hEsub π θ q
  let goodBox := (fibreAt (leafPair2 J) p).filter fun q => goodDegPair hEsub π θ q
  have hsplit : fibreMass ν (leafPair2 J) p =
      (∑ q ∈ goodBox, ν q) + (∑ q ∈ badDeg ∩ fibreAt (leafPair2 J) p, ν q) := by
    have hdisj : Disjoint goodBox (badDeg ∩ fibreAt (leafPair2 J) p) :=
      disjoint_left.mpr fun q hleft hright =>
        (Finset.mem_filter.mp (Finset.mem_inter.mp hright).1).2 (Finset.mem_filter.mp hleft).2
    have hun : goodBox ∪ (badDeg ∩ fibreAt (leafPair2 J) p) = fibreAt (leafPair2 J) p := by
      ext q
      dsimp only [goodBox, badDeg]
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      tauto
    unfold fibreMass; conv_lhs => rw [← hun]
    rw [Finset.sum_union hdisj]
  have hvol_le_2good : fibreMass ν (leafPair2 J) p ≤ 2 * ∑ q ∈ goodBox, ν q := by linarith
  -- Pointwise upper bound on `ν q` for `q ∈ goodBox`.
  have hq_ub : ∀ q ∈ goodBox,
      ν q ≤ (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
        ∏ idx : Leaf2 (l + 1),
          ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹ := by
    intro q hq
    have hgp : goodDegPair hEsub π θ q := (Finset.mem_filter.mp hq).2
    have hqm := (Finset.mem_filter.mp q.prop).2
    have hb1 := (prob2Cond_bounds_on_goodDeg2 hW₁ hW₂ hEne hEsub hk π hθ hθ1 q.val.1
      hqm.2.2.1 hgp.1).2
    have hb2 := (prob2Cond_bounds_on_goodDeg2 hW₁ hW₂ hEne hEsub hk π hθ hθ1 q.val.2
      hqm.2.2.2.1 hgp.2).2
    have hroot_deg : ∀ {b : Bool} {m : ℕ} (t : RawTree2 W₁ W₂ k b m),
        goodDeg2 hEsub π θ t →
        θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ b).card : ℝ) ≤
          (deg2 E'' b (root2 hEsub π t) : ℝ) := by
      intro b m t hg; cases t with | leaf _ => exact hg | node _ _ _ => exact hg.1
    have hroot1 : θ * (E''.card : ℝ) / (W₁.card : ℝ) ≤
        (deg2 E'' false (root2 hEsub π q.val.1) : ℝ) :=
      hroot_deg q.val.1 hgp.1
    have hroot2 : θ * (E''.card : ℝ) / (W₂.card : ℝ) ≤
        (deg2 E'' true (root2 hEsub π q.val.2) : ℝ) :=
      hroot_deg q.val.2 hgp.2
    have hm1_lb : θ * (W₁.card : ℝ)⁻¹ ≤ mu2 E'' false (root2 hEsub π q.val.1) := by
      unfold mu2; rw [le_div_iff₀ hEpos]
      have : θ * (W₁.card : ℝ)⁻¹ * (E''.card : ℝ) =
          θ * (E''.card : ℝ) / (W₁.card : ℝ) := by ring
      rwa [this]
    have hm2_lb : θ * (W₂.card : ℝ)⁻¹ ≤ mu2 E'' true (root2 hEsub π q.val.2) := by
      unfold mu2; rw [le_div_iff₀ hEpos]
      have : θ * (W₂.card : ℝ)⁻¹ * (E''.card : ℝ) =
          θ * (E''.card : ℝ) / (W₂.card : ℝ) := by ring
      rwa [this]
    have hm1_pos : 0 < mu2 E'' false (root2 hEsub π q.val.1) :=
      lt_of_lt_of_le (by positivity) hm1_lb
    have hm2_pos : 0 < mu2 E'' true (root2 hEsub π q.val.2) :=
      lt_of_lt_of_le (by positivity) hm2_lb
    have hm1_inv : (mu2 E'' false (root2 hEsub π q.val.1))⁻¹ ≤
        (θ * (W₁.card : ℝ)⁻¹)⁻¹ :=
      (inv_le_inv₀ hm1_pos (by positivity)).mpr hm1_lb
    have hm2_inv : (mu2 E'' true (root2 hEsub π q.val.2))⁻¹ ≤
        (θ * (W₂.card : ℝ)⁻¹)⁻¹ :=
      (inv_le_inv₀ hm2_pos (by positivity)).mpr hm2_lb
    have hfac : (E''.card : ℝ)⁻¹ * (mu2 E'' false (root2 hEsub π q.val.1))⁻¹ *
        (mu2 E'' true (root2 hEsub π q.val.2))⁻¹ ≤ (ρ * θ)⁻¹ ^ 2 := by
      have hleft : (E''.card : ℝ)⁻¹ * (mu2 E'' false (root2 hEsub π q.val.1))⁻¹ *
          (mu2 E'' true (root2 hEsub π q.val.2))⁻¹ ≤
          (E''.card : ℝ)⁻¹ *
            ((θ * (W₁.card : ℝ)⁻¹)⁻¹ * (θ * (W₂.card : ℝ)⁻¹)⁻¹) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hm1_inv hm2_inv (inv_nonneg.mpr hm2_pos.le) (by positivity))
          (inv_nonneg.mpr hEpos.le)
      have hright : (E''.card : ℝ)⁻¹ *
          ((θ * (W₁.card : ℝ)⁻¹)⁻¹ * (θ * (W₂.card : ℝ)⁻¹)⁻¹) =
          (ρ * θ ^ 2)⁻¹ := by dsimp only [ρ]; field_simp
      have hρ_le : (ρ * θ ^ 2)⁻¹ ≤ (ρ * θ)⁻¹ ^ 2 := by
        rw [inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
        have hρle1 : ρ ≤ 1 := by
          dsimp only [ρ]; rw [div_le_one (mul_pos hW1pos hW2pos)]
          exact_mod_cast (by simpa [Finset.card_product] using Finset.card_le_card hEsub :
            E''.card ≤ W₁.card * W₂.card)
        nlinarith [sq_nonneg θ]
      linarith
    have hprod_split :
        (∏ idx : Leaf2 (l + 1),
          ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) =
        (∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) *
        (∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 true idx)).card : ℝ)⁻¹) := by
      change ∏ r : Bool × Leaf2 l, _ = _
      rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]; rfl
    have hexp : 2 + (3 * 2 ^ l - 2) + (3 * 2 ^ l - 2) = 3 * 2 ^ (l + 1) - 2 := by
      have hleft : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
      have hright : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
      omega
    have hrew : ν q = ((E''.card : ℝ)⁻¹ * (mu2 E'' false (root2 hEsub π q.val.1))⁻¹ *
        (mu2 E'' true (root2 hEsub π q.val.2))⁻¹) *
        (prob2Cond hEsub π q.val.1 * prob2Cond hEsub π q.val.2) := by
      unfold ν nuTop; simp only [div_eq_mul_inv]; ring
    have hp1nn : 0 ≤ prob2Cond hEsub π q.val.1 :=
      mul_nonneg (by positivity) (prob2_nonneg hEsub π q.val.1)
    have hp2nn : 0 ≤ prob2Cond hEsub π q.val.2 :=
      mul_nonneg (by positivity) (prob2_nonneg hEsub π q.val.2)
    have hP1nn : 0 ≤
        ∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹ :=
      Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    have hρθi_nn : 0 ≤ (ρ * θ)⁻¹ := inv_nonneg.mpr (mul_nonneg hρpos.le hθ.le)
    rw [hrew, hprod_split]
    calc _ ≤ (ρ * θ)⁻¹ ^ 2 *
          (((ρ * θ)⁻¹ ^ (3 * 2 ^ l - 2) *
            ∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) *
           ((ρ * θ)⁻¹ ^ (3 * 2 ^ l - 2) *
            ∏ idx : Leaf2 l,
              ((binaryAlphabet W₁ W₂ (leafType2 true idx)).card : ℝ)⁻¹)) :=
          mul_le_mul hfac (mul_le_mul hb1 hb2 hp2nn (mul_nonneg (pow_nonneg hρθi_nn _) hP1nn))
            (mul_nonneg hp1nn hp2nn) (pow_nonneg hρθi_nn 2)
      _ = _ := by rw [← hexp, pow_add, pow_add]; ring
  -- Cardinality of `goodBox` is at most `∏_{idx ∉ J} |binaryAlphabet|`.
  have hcard_box : (goodBox.card : ℝ) ≤
      ∏ idx ∈ Finset.univ \ J,
        ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) := by
    let T_rest := (idx : ↥(Finset.univ \ J)) →
      ↥(binaryAlphabet W₁ W₂ (leafType2 false idx.val))
    let φ (q : ↥(ValidPair2 hEsub π l σ₁ σ₂)) : T_rest :=
      fun idx => match idx.val with
        | (false, idx₁) => leafAt2 q.val.1 idx₁
        | (true, idx₂) => leafAt2 q.val.2 idx₂
    have hinj : Set.InjOn φ (goodBox : Set ↥(ValidPair2 hEsub π l σ₁ σ₂)) := by
      intro q₁ hq₁ q₂ hq₂ hφ
      have hb1 := (mem_fibreAt ..).mp (Finset.mem_filter.mp hq₁).1
      have hb2 := (mem_fibreAt ..).mp (Finset.mem_filter.mp hq₂).1
      have hJeq : leafPair2 J q₁ = leafPair2 J q₂ := hb1.trans hb2.symm
      have hm1 := (Finset.mem_filter.mp q₁.prop).2
      have hm2 := (Finset.mem_filter.mp q₂.prop).2
      apply Subtype.ext; apply Prod.ext
      · refine rawTree2_ext_shape_leaves (hm1.1.trans hm2.1.symm) fun idx₁ => ?_
        by_cases hmemJ : ((false, idx₁) : Leaf2 (l + 1)) ∈ J
        · exact ((leafSub2_eq_iff (restrictLeaf2 false J) q₁.val.1 q₂.val.1).mp
            ((leafPair2_eq_iff J q₁ q₂).mp hJeq).1) idx₁
            ((mem_restrictLeaf2 false J idx₁).mpr hmemJ)
        · have h :=
            congrFun hφ ⟨(false, idx₁), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmemJ⟩⟩
          exact h
      · refine rawTree2_ext_shape_leaves (hm1.2.1.trans hm2.2.1.symm) fun idx₂ => ?_
        by_cases hmemJ : ((true, idx₂) : Leaf2 (l + 1)) ∈ J
        · exact ((leafSub2_eq_iff (restrictLeaf2 true J) q₁.val.2 q₂.val.2).mp
            ((leafPair2_eq_iff J q₁ q₂).mp hJeq).2) idx₂
            ((mem_restrictLeaf2 true J idx₂).mpr hmemJ)
        · have h :=
            congrFun hφ ⟨(true, idx₂), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmemJ⟩⟩
          exact h
    have hle : goodBox.card ≤ Fintype.card T_rest := by
      simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_univ (goodBox.image φ)
    have hcardT : Fintype.card T_rest =
        ∏ idx ∈ Finset.univ \ J, (binaryAlphabet W₁ W₂ (leafType2 false idx)).card := by
      dsimp only [T_rest]
      rw [Fintype.card_pi, Finset.univ_eq_attach]
      simp_rw [Fintype.card_coe]
      exact Finset.prod_attach (Finset.univ \ J)
        (fun idx => (binaryAlphabet W₁ W₂ (leafType2 false idx)).card)
    have hnat : goodBox.card ≤
        ∏ idx ∈ Finset.univ \ J, (binaryAlphabet W₁ W₂ (leafType2 false idx)).card :=
          hle.trans_eq hcardT
    exact_mod_cast hnat
  have hprod_cancel :
      (∏ idx ∈ Finset.univ \ J, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) *
      (∏ idx : Leaf2 (l + 1),
        ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) =
      ∏ idx ∈ J, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹ := by
    have hpart : (∏ idx : Leaf2 (l + 1),
        ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) =
        (∏ idx ∈ J, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) *
        (∏ idx ∈ Finset.univ \ J,
          ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) :=
          by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ J)]
    have hcancel : (∏ idx ∈
        Finset.univ \ J, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) *
        (∏ idx ∈ Finset.univ \ J,
          ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) =
          1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun idx _ => ?_
      have hpos : (0 : ℝ) < ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) := by
        cases h : leafType2 false idx <;> simp [binaryAlphabet, hW1pos, hW2pos]
      exact mul_inv_cancel₀ hpos.ne'
    rw [hpart]
    calc _ = (∏ idx ∈ J, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) *
          ((∏ idx ∈ Finset.univ \ J,
            ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) *
           (∏ idx ∈
             Finset.univ \ J,
               ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹)) := by ring
      _ = _ := by rw [hcancel, mul_one]
  have hvol_ub : fibreMass ν (leafPair2 J) p ≤
      2 * (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
      ∏ idx ∈ J, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹ := by
    have hsum_good : ∑ q ∈ goodBox, ν q ≤
        (goodBox.card : ℝ) * ((ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
          ∏ idx : Leaf2 (l + 1),
            ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) := by
      calc ∑ q ∈ goodBox, ν q
          ≤ ∑ _q ∈ goodBox, ((ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
              ∏ idx : Leaf2 (l + 1),
                ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) :=
            Finset.sum_le_sum hq_ub
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hright : ∑ q ∈ goodBox, ν q ≤ (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
        ∏ idx ∈ J, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹ := by
      calc ∑ q ∈ goodBox, ν q
          ≤ (∏ idx ∈ Finset.univ \ J,
            ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) *
            ((ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
              ∏ idx : Leaf2 (l + 1),
                ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) :=
            hsum_good.trans (mul_le_mul_of_nonneg_right hcard_box (by
              refine mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)))
        _ = (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
            ((∏ idx ∈ Finset.univ \ J,
              ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) *
             (∏ idx : Leaf2 (l + 1),
               ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹)) := by ring
        _ = _ := by rw [hprod_cancel]
    linarith
  have hvol_pos : 0 < fibreMass ν (leafPair2 J) p :=
      fibreMass_pos (nuTop_pos hEne hEsub hk π l σ₁ σ₂) _ _
  have hprodJ_pos : 0 < ∏ idx ∈ J,
      ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹ :=
    Finset.prod_pos fun idx _ => by
      cases h : leafType2 false idx <;> simp [binaryAlphabet, hW1pos, hW2pos]
  have hlog_le := Real.log_le_log hvol_pos hvol_ub
  rw [Real.log_mul (by positivity) hprodJ_pos.ne',
    Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_prod fun idx _ => by
      cases h : leafType2 false idx <;> simp [binaryAlphabet, hW1pos.ne', hW2pos.ne']] at hlog_le
  simp_rw [Real.log_inv] at hlog_le
  have hsum_neg : ∑ idx ∈ J, -Real.log
      ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) =
      -(∑ idx ∈ J, Real.log ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)) :=
    Finset.sum_neg_distrib _
  rw [hsum_neg] at hlog_le
  unfold hK surprisal leafRefLog
  rw [← sub_div]
  dsimp only [ν] at hlog_le
  refine div_le_div_of_nonneg_right ?_ hlogK.le
  rw [Real.log_inv]
  linarith [hlog_le]

private lemma biUnion_const_mass_le2 {ι Ω : Type*} [DecidableEq Ω]
    {I : Finset ι} {f : ι → Finset Ω} {ν : Ω → ℝ} {c : ℝ}
    (hν_nn : ∀ w, 0 ≤ ν w) (hf : ∀ idx ∈ I, ∑ w ∈ f idx, ν w ≤ c) :
    ∑ w ∈ I.biUnion f, ν w ≤ (I.card : ℝ) * c := by
  calc ∑ w ∈ I.biUnion f, ν w
      ≤ ∑ idx ∈ I, ∑ w ∈ f idx, ν w := sum_biUnion_le_nonneg hν_nn
    _ ≤ ∑ _idx ∈ I, c := Finset.sum_le_sum hf
    _ = (I.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Complement mass upper bound for `goodTop2`. -/
lemma goodTop2_compl_mass_le {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') (l : ℕ) (σ₁ σ₂ : Shape2 k l)
    {K : ℕ} (hK2 : 2 ≤ K) {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 < δ) :
    let P : ℕ := 2 ^ (2 ^ (l + 1))
    ∑ p ∈ Finset.univ \ goodTop2 hEsub π l σ₁ σ₂ K θ δ,
      nuTop hEsub π l σ₁ σ₂ p ≤
      (((2 * (2 ^ (l + 1) - 1) + 2 * k + 4 * P * (2 ^ (l + 1) - 1) : ℕ) : ℝ)) * θ +
      (((P + 6 * k ^ 2 * P ^ 3 : ℕ) : ℝ)) * Real.exp (-(δ * Real.log (K : ℝ))) := by
  classical
  intro P
  let ν := nuTop hEsub π l σ₁ σ₂
  have hν_pos := nuTop_pos hEne hEsub hk π l σ₁ σ₂
  have hν_nn : ∀ p, 0 ≤ ν p := fun p => (hν_pos p).le
  have hν_sum := nuTop_sum hEne hEsub hk π l σ₁ σ₂
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  let M0 := inPairTop hEsub π (l := l) (σ₁ := σ₁) (σ₂ := σ₂)
  let outAt (b : Bool) (i : Fin k) :=
      outAtTop hEsub π b i (l := l) (σ₁ := σ₁) (σ₂ := σ₂)
  let badDeg : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
    Finset.univ.filter fun q => ¬ goodDegPair hEsub π θ q
  -- 1. Mass of `badDeg`.
  have hbadDeg_le : ∑ p ∈ badDeg, ν p ≤ ((2 * (2 ^ (l + 1) - 1) : ℕ) : ℝ) * θ := by
    let D₁ := Finset.univ.filter fun p : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
        ¬ goodDeg2 hEsub π θ p.val.1
    let D₂ := Finset.univ.filter fun p : ↥(ValidPair2 hEsub π l σ₁ σ₂) =>
        ¬ goodDeg2 hEsub π θ p.val.2
    have hsub : badDeg ⊆ D₁ ∪ D₂ := by
      intro p hp
      have hn : ¬ (goodDeg2 hEsub π θ p.val.1 ∧ goodDeg2 hEsub π θ p.val.2) :=
        (Finset.mem_filter.mp hp).2
      by_cases hmem_left : goodDeg2 hEsub π θ p.val.1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hright =>
          hn ⟨hmem_left, hright⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_left⟩)
    have hD1 : ∑ p ∈ D₁, ν p ≤ ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * θ := by
      let B₁ := (Finset.univ : Finset ↥(ValidTree2 hEsub π false l σ₁)).filter
        fun t₁ => ¬ goodDeg2 hEsub π θ t₁.val
      have hm : ∀ p ∈ D₁, fstValid hEsub π p ∈ B₁ := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      have hfib : ∀ t₁ ∈ B₁,
          ∑ p ∈ D₁.filter (fun p => fstValid hEsub π p = t₁), ν p ≤
            nuTree hEsub π false l σ₁ t₁ := by
        intro t₁ ht₁
        by_cases hne : (D₁.filter fun p => fstValid hEsub π p = t₁).Nonempty
        · obtain ⟨p₀, hp₀⟩ := hne
          have hf0 : fstValid hEsub π p₀ = t₁ := (Finset.mem_filter.mp hp₀).2
          have hbox : D₁.filter (fun p => fstValid hEsub π p = t₁) ⊆
              fibreAt (fstValid hEsub π) p₀ := fun p hp =>
            (mem_fibreAt ..).mpr ((Finset.mem_filter.mp hp).2.trans hf0.symm)
          calc ∑ p ∈ D₁.filter (fun p => fstValid hEsub π p = t₁), ν p
              ≤ fibreMass ν (fstValid hEsub π) p₀ :=
                Finset.sum_le_sum_of_subset_of_nonneg hbox fun _ _ _ => hν_nn _
            _ = fibreMass (nuTree hEsub π false l σ₁) id (fstValid hEsub π p₀) :=
                fibreMass_top_fst hEne hEsub hk π id p₀
            _ = nuTree hEsub π false l σ₁ t₁ := by
                rw [hf0]; unfold fibreMass
                have :
                    fibreAt (id : ↥(ValidTree2 hEsub π false l σ₁) → _) t₁ = {t₁} := by
                  ext u; simp [fibreAt]
                rw [this, Finset.sum_singleton]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          exact (nuTree_pos hEne hEsub hk π false l σ₁ t₁).le
      calc ∑ t₁ ∈ B₁, ∑ p ∈ D₁.filter (fun p => fstValid hEsub π p = t₁), ν p
          ≤ ∑ t₁ ∈ B₁, nuTree hEsub π false l σ₁ t₁ := Finset.sum_le_sum hfib
        _ ≤ ∑ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
              shape2 t₁ = σ₁ ∧ ¬ goodDeg2 hEsub π θ t₁), prob2Cond hEsub π t₁ := by
            have hinj : ∑ t₁ ∈ B₁, nuTree hEsub π false l σ₁ t₁ =
                ∑ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
                  shape2 t₁ = σ₁ ∧ valid2 hEsub π t₁ ∧ ¬ goodDeg2 hEsub π θ t₁),
                  prob2Cond hEsub π t₁ := by
              refine Finset.sum_bij (fun t₁ _ => t₁.val) ?_ ?_ ?_ ?_
              · intro t₁ ht₁
                have hm1 := (Finset.mem_filter.mp t₁.prop).2
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hm1.1, hm1.2, (Finset.mem_filter.mp ht₁).2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro t₁ ht₁
                obtain ⟨hs1, hv1, hng⟩ := (Finset.mem_filter.mp ht₁).2
                exact ⟨⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, hv1⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hng⟩, rfl⟩
              · intro _ _; rfl
            rw [hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun t₁ ht₁ => by
              obtain ⟨hs1, _, hng⟩ := (Finset.mem_filter.mp ht₁).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, hng⟩)
              fun t₁ _ _ => mul_nonneg (by positivity) (prob2_nonneg hEsub π t₁)
        _ ≤ ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * θ :=
            prob2Cond_goodDeg2_compl_le hEne hEsub hk π hθ l false σ₁
    have hD2 : ∑ p ∈ D₂, ν p ≤ ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * θ := by
      let B₂ := (Finset.univ : Finset ↥(ValidTree2 hEsub π true l σ₂)).filter
        fun t₂ => ¬ goodDeg2 hEsub π θ t₂.val
      have hm : ∀ p ∈ D₂, sndValid hEsub π p ∈ B₂ := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      have hfib : ∀ t₂ ∈ B₂,
          ∑ p ∈ D₂.filter (fun p => sndValid hEsub π p = t₂), ν p ≤
            nuTree hEsub π true l σ₂ t₂ := by
        intro t₂ ht₂
        by_cases hne : (D₂.filter fun p => sndValid hEsub π p = t₂).Nonempty
        · obtain ⟨p₀, hp₀⟩ := hne
          have hf0 : sndValid hEsub π p₀ = t₂ := (Finset.mem_filter.mp hp₀).2
          have hbox : D₂.filter (fun p => sndValid hEsub π p = t₂) ⊆
              fibreAt (sndValid hEsub π) p₀ := fun p hp =>
            (mem_fibreAt ..).mpr ((Finset.mem_filter.mp hp).2.trans hf0.symm)
          calc ∑ p ∈ D₂.filter (fun p => sndValid hEsub π p = t₂), ν p
              ≤ fibreMass ν (sndValid hEsub π) p₀ :=
                Finset.sum_le_sum_of_subset_of_nonneg hbox fun _ _ _ => hν_nn _
            _ = fibreMass (nuTree hEsub π true l σ₂) id (sndValid hEsub π p₀) :=
                fibreMass_top_snd hEne hEsub hk π id p₀
            _ = nuTree hEsub π true l σ₂ t₂ := by
                rw [hf0]; unfold fibreMass
                have :
                    fibreAt (id : ↥(ValidTree2 hEsub π true l σ₂) → _) t₂ = {t₂} := by
                  ext u; simp [fibreAt]
                rw [this, Finset.sum_singleton]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          exact (nuTree_pos hEne hEsub hk π true l σ₂ t₂).le
      calc ∑ t₂ ∈ B₂, ∑ p ∈ D₂.filter (fun p => sndValid hEsub π p = t₂), ν p
          ≤ ∑ t₂ ∈ B₂, nuTree hEsub π true l σ₂ t₂ := Finset.sum_le_sum hfib
        _ ≤ ∑ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
              shape2 t₂ = σ₂ ∧ ¬ goodDeg2 hEsub π θ t₂), prob2Cond hEsub π t₂ := by
            have hinj : ∑ t₂ ∈ B₂, nuTree hEsub π true l σ₂ t₂ =
                ∑ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
                  shape2 t₂ = σ₂ ∧ valid2 hEsub π t₂ ∧ ¬ goodDeg2 hEsub π θ t₂),
                  prob2Cond hEsub π t₂ := by
              refine Finset.sum_bij (fun t₂ _ => t₂.val) ?_ ?_ ?_ ?_
              · intro t₂ ht₂
                have hm2 := (Finset.mem_filter.mp t₂.prop).2
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hm2.1, hm2.2, (Finset.mem_filter.mp ht₂).2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro t₂ ht₂
                obtain ⟨hs2, hv2, hng⟩ := (Finset.mem_filter.mp ht₂).2
                exact ⟨⟨t₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, hv2⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hng⟩, rfl⟩
              · intro _ _; rfl
            rw [hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun t₂ ht₂ => by
              obtain ⟨hs2, _, hng⟩ := (Finset.mem_filter.mp ht₂).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, hng⟩)
              fun t₂ _ _ => mul_nonneg (by positivity) (prob2_nonneg hEsub π t₂)
        _ ≤ ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * θ :=
            prob2Cond_goodDeg2_compl_le hEne hEsub hk π hθ l true σ₂
    calc ∑ p ∈ badDeg, ν p
        ≤ ∑ p ∈ D₁ ∪ D₂, ν p := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          hν_nn _
      _ ≤ (∑ p ∈ D₁, ν p) + ∑ p ∈ D₂, ν p := sum_union_le_nonneg hν_nn
      _ ≤ ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * θ + ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * θ :=
          add_le_add hD1 hD2
      _ = ((2 * (2 ^ (l + 1) - 1) : ℕ) : ℝ) * θ := by push_cast; ring
  -- 2. Mass of low-degree output vertices across all `(b, i)`.
  let fOutDeg (bi : Bool × Fin k) : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
    Finset.univ.filter fun p =>
      (deg2 E'' bi.1 (outAt bi.1 bi.2 p) : ℝ) <
        θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ bi.1).card : ℝ)
  let B_outDeg := (Finset.univ : Finset (Bool × Fin k)).biUnion fOutDeg
  have hBoutDeg_le : ∑ p ∈ B_outDeg, ν p ≤ ((2 * k : ℕ) : ℝ) * θ := by
    have hper : ∀ bi : Bool × Fin k, ∑ p ∈ fOutDeg bi, ν p ≤ θ := by
      intro ⟨b, i⟩
      have hWb_pos : (0 : ℝ) < ((binaryAlphabet W₁ W₂ b).card : ℝ) := by
        cases b
        · exact Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)
        · exact Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)
      let Zlow := (Finset.univ : Finset ↥(binaryAlphabet W₁ W₂ b)).filter fun x =>
        (deg2 E'' b x : ℝ) < θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ b).card : ℝ)
      have hm : ∀ p ∈ fOutDeg (b, i), outAt b i p ∈ Zlow := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      have hfib : ∀ x ∈ Zlow,
          ∑ p ∈ (fOutDeg (b, i)).filter (fun p => outAt b i p = x), ν p ≤
            θ / ((binaryAlphabet W₁ W₂ b).card : ℝ) := by
        intro x hx
        by_cases hne : ((fOutDeg (b, i)).filter fun p => outAt b i p = x).Nonempty
        · obtain ⟨p₀, hp₀⟩ := hne
          have houtAt_eq : outAt b i p₀ = x := (Finset.mem_filter.mp hp₀).2
          have hbox : (fOutDeg (b, i)).filter (fun p => outAt b i p = x) ⊆
              fibreAt (outAt b i) p₀ := fun p hp =>
            (mem_fibreAt ..).mpr ((Finset.mem_filter.mp hp).2.trans houtAt_eq.symm)
          calc ∑ p ∈ (fOutDeg (b, i)).filter (fun p => outAt b i p = x), ν p
              ≤ fibreMass ν (outAt b i) p₀ :=
                Finset.sum_le_sum_of_subset_of_nonneg hbox fun _ _ _ => hν_nn _
            _ = mu2 E'' b x := by
              rw [← houtAt_eq]
              exact fibreMass_top_outAt hEne hEsub hk π b i p₀
            _ ≤ θ / ((binaryAlphabet W₁ W₂ b).card : ℝ) := by
                unfold mu2
                have hlt := (Finset.mem_filter.mp hx).2.le
                calc (deg2 E'' b x : ℝ) / (E''.card : ℝ)
                    ≤ (θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ b).card : ℝ)) /
                      (E''.card : ℝ) :=
                      div_le_div_of_nonneg_right hlt hEpos.le
                  _ = θ / ((binaryAlphabet W₁ W₂ b).card : ℝ) := by field_simp
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          exact div_nonneg hθ hWb_pos.le
      calc ∑ x ∈ Zlow, ∑ p ∈ (fOutDeg (b, i)).filter (fun p => outAt b i p = x), ν p
          ≤ ∑ _x ∈ Zlow, θ /
            ((binaryAlphabet W₁ W₂ b).card : ℝ) := Finset.sum_le_sum hfib
        _ ≤ ∑ _x : ↥(binaryAlphabet W₁ W₂ b), θ /
          ((binaryAlphabet W₁ W₂ b).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => div_nonneg hθ hWb_pos.le
        _ = ((binaryAlphabet W₁ W₂ b).card : ℝ) * (θ /
          ((binaryAlphabet W₁ W₂ b).card : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ = θ := mul_div_cancel₀ θ hWb_pos.ne'
    calc ∑ p ∈ B_outDeg, ν p
        ≤ ∑ bi : Bool × Fin k, ∑ p ∈ fOutDeg bi, ν p := sum_biUnion_le_nonneg hν_nn
      _ ≤ ∑ _bi : Bool × Fin k, θ := Finset.sum_le_sum fun bi _ => hper bi
      _ = ((2 * k : ℕ) : ℝ) * θ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
  -- 3. Leaf lower-tail (`hK > leafRefLog + δ`) and heavy-fibre badDeg pruning.
  let fLeafUp (J : Finset (Leaf2 (l + 1))) : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
    Finset.univ.filter fun p => leafRefLog W₁ W₂ K J + δ < hK K ν (leafPair2 J) p
  let B_leafUp := (Finset.univ : Finset (Finset (Leaf2 (l + 1)))).biUnion fLeafUp
  have hBleafUp_le : ∑ p ∈ B_leafUp, ν p ≤
      (P : ℝ) * Real.exp (-(δ * Real.log (K : ℝ))) := by
    have hper : ∀ J : Finset (Leaf2 (l + 1)),
        ∑ p ∈ fLeafUp J, ν p ≤ Real.exp (-(δ * Real.log (K : ℝ))) := by
      intro J
      let T_J := (idx : ↥J) → ↥(binaryAlphabet W₁ W₂ (leafType2 false idx.val))
      have hcardT : Fintype.card T_J =
          ∏ idx ∈ J, (binaryAlphabet W₁ W₂ (leafType2 false idx)).card := by
        dsimp only [T_J]; rw [Fintype.card_pi, Finset.univ_eq_attach]
        simp_rw [Fintype.card_coe]
        exact Finset.prod_attach J
          (fun idx => (binaryAlphabet W₁ W₂ (leafType2 false idx)).card)
      have hMpos : 1 ≤ Fintype.card T_J := by
        rw [hcardT]
        exact Finset.one_le_prod fun idx _ => by
          cases h : leafType2 false idx
          · exact Finset.card_pos.mpr hW₁
          · exact Finset.card_pos.mpr hW₂
      have hlogM : Real.log (Fintype.card T_J : ℝ) =
          ∑ idx ∈ J, Real.log
            ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ) := by
        rw [hcardT, Nat.cast_prod, Real.log_prod fun idx _ => by
          cases h : leafType2 false idx
          · exact (Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)).ne'
          · exact (Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)).ne']
      have heq : fLeafUp J = Finset.univ.filter fun p =>
          fibreMass ν (leafPair2 J) p <
            Real.exp (-(δ * Real.log (K : ℝ))) / (Fintype.card T_J : ℝ) := by
        ext p
        dsimp only [fLeafUp]
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, hK, leafRefLog, surprisal]
        have hMposR : (0 : ℝ) < (Fintype.card T_J : ℝ) := Nat.cast_pos.mpr (by omega)
        have hvp : 0 < fibreMass ν (leafPair2 J) p := fibreMass_pos hν_pos _ _
        have hrhs_pos : 0 < Real.exp (-(δ * Real.log (K : ℝ))) / (Fintype.card T_J : ℝ) :=
          div_pos (Real.exp_pos _) hMposR
        rw [← hlogM, show Real.log (Fintype.card T_J : ℝ) / Real.log (K : ℝ) + δ =
            (Real.log (Fintype.card T_J : ℝ) + δ * Real.log (K : ℝ)) / Real.log (K : ℝ) by
            field_simp [hlogK.ne'], div_lt_div_iff_of_pos_right hlogK]
        rw [← Real.log_lt_log_iff hvp hrhs_pos,
          Real.log_div (Real.exp_pos _).ne' hMposR.ne', Real.log_exp]
        constructor <;> intro h <;> linarith
      rw [heq]
      exact lower_tail_surprisal ν hν_nn (leafPair2 J) (Fintype.card T_J) hMpos
        (Finset.card_le_univ _) (δ * Real.log (K : ℝ))
    calc ∑ p ∈ B_leafUp, ν p
        ≤ ∑ J : Finset (Leaf2 (l + 1)), ∑ p ∈ fLeafUp J, ν p :=
          sum_biUnion_le_nonneg hν_nn
      _ ≤ ∑ _J : Finset (Leaf2 (l + 1)), Real.exp (-(δ * Real.log (K : ℝ))) :=
          Finset.sum_le_sum fun J _ => hper J
      _ = (P : ℝ) * Real.exp (-(δ * Real.log (K : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, card_leaf2, nsmul_eq_mul]
  let fLeafDeg (J : Finset (Leaf2 (l + 1))) : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
    Finset.univ.filter fun p =>
      (1 / 2 : ℝ) * fibreMass ν (leafPair2 J) p ≤
        ∑ q ∈ badDeg ∩ fibreAt (leafPair2 J) p, ν q
  let B_leafDeg := (Finset.univ : Finset (Finset (Leaf2 (l + 1)))).biUnion fLeafDeg
  have hBleafDeg_le : ∑ p ∈ B_leafDeg, ν p ≤
      ((4 * P * (2 ^ (l + 1) - 1) : ℕ) : ℝ) * θ := by
    have hper : ∀ J : Finset (Leaf2 (l + 1)),
        ∑ p ∈ fLeafDeg J, ν p ≤ 2 * ∑ q ∈ badDeg, ν q := by
      intro J
      let img := (fLeafDeg J).image (leafPair2 J)
      have hm : ∀ p ∈ fLeafDeg J, leafPair2 J p ∈ img := fun p hp =>
        Finset.mem_image_of_mem _ hp
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      have hfib : ∀ y ∈ img,
          ∑ p ∈ (fLeafDeg J).filter (fun p => leafPair2 J p = y), ν p ≤
            2 * ∑ q ∈ badDeg.filter (fun q => leafPair2 J q = y), ν q := by
        intro y hy
        obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hy
        have hcond := (Finset.mem_filter.mp hp₀).2
        have hsub : (fLeafDeg J).filter (fun p => leafPair2 J p = leafPair2 J p₀) ⊆
            fibreAt (leafPair2 J) p₀ :=
              fun p hp => (mem_fibreAt ..).mpr (Finset.mem_filter.mp hp).2
        have hbi : badDeg ∩ fibreAt (leafPair2 J) p₀ =
            badDeg.filter (fun q => leafPair2 J q = leafPair2 J p₀) := by
          ext q; simp [fibreAt]
        rw [hbi] at hcond
        have hfLeafDeg_mem : ∑ p ∈ (fLeafDeg J).filter (fun p =>
            leafPair2 J p = leafPair2 J p₀), ν p ≤
            fibreMass ν (leafPair2 J) p₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hν_nn _
        linarith
      calc ∑ y ∈ img, ∑ p ∈ (fLeafDeg J).filter (fun p => leafPair2 J p = y), ν p
          ≤ ∑ y ∈ img, 2 * ∑ q ∈ badDeg.filter (fun q => leafPair2 J q = y), ν q :=
            Finset.sum_le_sum hfib
        _ = 2 * ∑ y ∈ img, ∑ q ∈ badDeg.filter (fun q => leafPair2 J q = y), ν q :=
            (Finset.mul_sum ..).symm
        _ ≤ 2 * ∑ y ∈ badDeg.image (leafPair2 J) ∪ img,
              ∑ q ∈ badDeg.filter (fun q => leafPair2 J q = y), ν q :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              Finset.subset_union_right fun _ _ _ => Finset.sum_nonneg fun _ _ => hν_nn _)
              (by norm_num)
        _ = 2 * ∑ q ∈ badDeg, ν q := by
            congr 1
            exact Finset.sum_fiberwise_of_maps_to
              (fun q hq => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)) _
    calc ∑ p ∈ B_leafDeg, ν p
        ≤ ∑ J : Finset (Leaf2 (l + 1)), ∑ p ∈ fLeafDeg J, ν p :=
          sum_biUnion_le_nonneg hν_nn
      _ ≤ ∑ _J : Finset (Leaf2 (l + 1)), (2 * ∑ q ∈ badDeg, ν q) :=
          Finset.sum_le_sum fun J _ => hper J
      _ = (P : ℝ) * (2 * ∑ q ∈ badDeg, ν q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, card_leaf2, nsmul_eq_mul]
      _ ≤ (P : ℝ) * (2 * (((2 * (2 ^ (l + 1) - 1) : ℕ) : ℝ) * θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbadDeg_le (by norm_num))
            (Nat.cast_nonneg _)
      _ = ((4 * P * (2 ^ (l + 1) - 1) : ℕ) : ℝ) * θ := by push_cast; ring
  -- 4. The five submodularity quadruple families.
  let I₁ := ((Finset.univ : Finset (Bool × Fin k)) ×ˢ
    ((Finset.univ : Finset (Finset (Leaf2 (l + 1)) × Finset (Leaf2 (l + 1)) ×
      Finset (Leaf2 (l + 1)))).filter fun t => t.1 ⊆ t.2.1))
  let f₁ (idx : (Bool × Fin k) × Finset (Leaf2 (l + 1)) × Finset (Leaf2 (l + 1)) ×
      Finset (Leaf2 (l + 1))) :=
    badQuadK K δ ν (fun q =>
      (outAt idx.1.1 idx.1.2 q, leafPair2 idx.2.1 q, leafPair2 idx.2.2.2 q))
      (fun q => (M0 q, leafPair2 idx.2.2.1 q))
      (fun q => (outAt idx.1.1 idx.1.2 q, leafPair2 idx.2.1 q))
      (fun q => (M0 q, leafPair2 idx.2.2.1 q, leafPair2 idx.2.2.2 q))
  let B₁ := I₁.biUnion f₁
  have hB1 : ∑ p ∈ B₁, ν p ≤ (I₁.card : ℝ) * Real.exp (-(δ * Real.log (K : ℝ))) :=
      by
    refine biUnion_const_mass_le2 hν_nn fun idx hidx => ?_
    rcases idx with ⟨⟨b, i⟩, ⟨A', B0, C⟩⟩
    have hsub : A' ⊆ B0 := (Finset.mem_filter.mp (Finset.mem_product.mp hidx).2).2
    refine badQuadK_mass_le hK2 δ ν hν_pos hν_sum _ _ _ _
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
      (fun u v h => ?_)
      (fun _ _ hmem_left hright => Prod.ext (Prod.mk.inj hright).1
        (Prod.ext (Prod.mk.inj hright).2 (Prod.mk.inj (Prod.mk.inj hmem_left).2).2))
    obtain ⟨hM, hB⟩ := Prod.mk.inj h
    refine Prod.ext (by simp only [outAt, outAtTop, outPairTop, M0] at hM ⊢; rw [hM]) ?_
    funext ⟨j, hjA⟩; exact congrFun hB ⟨j, hsub hjA⟩
  let I₂ := (Finset.univ : Finset (Fin k × Finset (Leaf2 (l + 1)) × Finset (Leaf2 (l + 1))))
  let f₂ (idx : Fin k × Finset (Leaf2 (l + 1)) × Finset (Leaf2 (l + 1))) :=
    badQuadK K δ ν (fun q => (outAt false idx.1 q, leafPair2 idx.2.1 q))
      (fun q => (outAt true idx.1 q, leafPair2 idx.2.2 q))
      (leafPair2 (idx.2.1 ∩ idx.2.2))
      (fun q => (M0 q, leafPair2 (idx.2.1 ∪ idx.2.2) q))
  let B₂ := I₂.biUnion f₂
  have hB2 : ∑ p ∈ B₂, ν p ≤ (I₂.card : ℝ) * Real.exp (-(δ * Real.log (K : ℝ))) :=
      by
    refine biUnion_const_mass_le2 hν_nn fun idx _ => ?_
    rcases idx with ⟨i, A₁, A₂⟩
    refine badQuadK_mass_le hK2 δ ν hν_pos hν_sum _ _ _ _
      (fun u v h => funext fun ⟨j, hj⟩ =>
        congrFun (Prod.mk.inj h).2 ⟨j, (Finset.mem_inter.mp hj).1⟩)
      (fun u v h => funext fun ⟨j, hj⟩ =>
        congrFun (Prod.mk.inj h).2 ⟨j, (Finset.mem_inter.mp hj).2⟩)
      (fun u v hmem_left hright => ?_)
    have hout : outPairTop hEsub π i u = outPairTop hEsub π i v :=
      Subtype.ext (Prod.ext (congrArg Subtype.val (Prod.mk.inj hmem_left).1)
        (congrArg Subtype.val (Prod.mk.inj hright).1))
    refine Prod.ext ((π i).injective hout) (funext fun ⟨j, hj⟩ => ?_)
    rcases Finset.mem_union.mp hj with hA1 | hA2
    · exact congrFun (Prod.mk.inj hmem_left).2 ⟨j, hA1⟩
    · exact congrFun (Prod.mk.inj hright).2 ⟨j, hA2⟩
  let I₃ := (Finset.univ : Finset (Finset (Leaf2 l) × Finset (Leaf2 l)))
  let f₃ (idx : Finset (Leaf2 l) × Finset (Leaf2 l)) :=
    badQuadK K δ ν (leafPair2 (embedLeaf2 false idx.1))
      (leafPair2 (embedLeaf2 true idx.2))
      (fun _ => ())
      (leafPair2 (embedLeaf2 false idx.1 ∪ embedLeaf2 true idx.2))
  let B₃ := I₃.biUnion f₃
  have hB3 : ∑ p ∈ B₃, ν p ≤ (I₃.card : ℝ) * Real.exp (-(δ * Real.log (K : ℝ))) :=
      by
    refine biUnion_const_mass_le2 hν_nn fun ⟨J₁, J₂⟩ _ => ?_
    refine badQuadK_mass_le hK2 δ ν hν_pos hν_sum _ _ _ _
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun u v hmem_left hright => funext fun ⟨j,
        hj⟩ => ?_)
    rcases Finset.mem_union.mp hj with hA1 | hA2
    · exact congrFun hmem_left ⟨j, hA1⟩
    · exact congrFun hright ⟨j, hA2⟩
  let I₄ := (Finset.univ : Finset ((Fin k × Fin k) × Finset (Leaf2 (l + 1))))
  let f₄ (idx : (Fin k × Fin k) × Finset (Leaf2 (l + 1))) :=
    badQuadK K δ ν (fun q => (outAt false idx.1.1 q, outAt false idx.1.2 q, leafPair2 idx.2 q))
      M0
      (fun q => (outAt false idx.1.1 q, outAt false idx.1.2 q))
      (fun q => (M0 q, leafPair2 idx.2 q))
  let B₄ := I₄.biUnion f₄
  have hB4 : ∑ p ∈ B₄, ν p ≤ (I₄.card : ℝ) * Real.exp (-(δ * Real.log (K : ℝ))) :=
      by
    refine biUnion_const_mass_le2 hν_nn fun ⟨⟨i₁, i₂⟩, S⟩ _ => ?_
    refine badQuadK_mass_le hK2 δ ν hν_pos hν_sum _ _ _ _
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
      (fun _ _ h => by simp only [outAt, outAtTop, outPairTop, M0] at h ⊢; rw [h])
      (fun _ _ hmem_left hright => Prod.ext hright (Prod.mk.inj (Prod.mk.inj hmem_left).2).2)
  let I₅ := (Finset.univ : Finset (Fin k × Finset (Leaf2 (l + 1)) × Finset (Leaf2 (l + 1))))
  let f₅ (idx : Fin k × Finset (Leaf2 (l + 1)) × Finset (Leaf2 (l + 1))) :=
    badQuadK K δ ν (fun q => (outAt true idx.1 q, leafPair2 idx.2.2 q))
      (fun q => (M0 q, leafPair2 idx.2.1 q))
      (outAt true idx.1)
      (fun q => (M0 q, leafPair2 (idx.2.1 ∪ idx.2.2) q))
  let B₅ := I₅.biUnion f₅
  have hB5 : ∑ p ∈ B₅, ν p ≤ (I₅.card : ℝ) * Real.exp (-(δ * Real.log (K : ℝ))) :=
      by
    refine biUnion_const_mass_le2 hν_nn fun ⟨i, S, A₂⟩ _ => ?_
    refine badQuadK_mass_le hK2 δ ν hν_pos hν_sum _ _ _ _
      (fun _ _ h => (Prod.mk.inj h).1)
      (fun _ _ h => by simp only [outAt, outAtTop, outPairTop, M0] at h ⊢; rw [(Prod.mk.inj h).1])
      (fun u v hmem_left hright => Prod.ext (Prod.mk.inj hright).1 (funext fun ⟨idx, hidx⟩ => by
        rcases Finset.mem_union.mp hidx with hS | hA
        · exact congrFun (Prod.mk.inj hright).2 ⟨idx, hS⟩
        · exact congrFun (Prod.mk.inj hmem_left).2 ⟨idx, hA⟩))
  -- Cover `univ \ goodTop2`.
  have hcov : Finset.univ \ goodTop2 hEsub π l σ₁ σ₂ K θ δ ⊆
      badDeg ∪ B_outDeg ∪ B_leafUp ∪ B_leafDeg ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ :=
        by
    intro p hp
    have hnot : p ∉ goodTop2 hEsub π l σ₁ σ₂ K θ δ := (Finset.mem_sdiff.mp hp).2
    by_contra hmiss
    simp only [Finset.mem_union, not_or] at hmiss
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hD, hOD⟩, hLU⟩, hLD⟩, hmem_left⟩, hright⟩, hthird⟩,
      hfourth⟩, hfifth⟩ :=
        hmiss
    apply hnot; unfold goodTop2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra h; exact hD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · intro b i; by_contra hlt; rw [not_le] at hlt
      exact hOD (Finset.mem_biUnion.mpr ⟨(b, i), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
    · intro J; constructor
      · by_contra hlt; rw [not_le] at hlt
        exact hLU (Finset.mem_biUnion.mpr ⟨J, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
      · by_contra hge; rw [not_lt] at hge
        exact hLD (Finset.mem_biUnion.mpr ⟨J, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩)
    · intro b i A' B0 C hsub; by_contra hlt; rw [not_le] at hlt
      exact hmem_left (Finset.mem_biUnion.mpr ⟨((b, i), A', B0, C),
        Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
    · intro i A₁ A₂; by_contra hlt; rw [not_le] at hlt
      exact hright (Finset.mem_biUnion.mpr ⟨(i, A₁, A₂), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
    · intro J₁ J₂; by_contra hlt; rw [not_le] at hlt
      have hconst0 : hK K ν (fun _ : ↥(ValidPair2 hEsub π l σ₁ σ₂) => ()) p = 0 := by
        unfold hK surprisal fibreMass
        have hb :
            fibreAt (fun _ : ↥(ValidPair2 hEsub π l σ₁ σ₂) => ()) p = Finset.univ := by
          ext q; simp [fibreAt]
        rw [hb, hν_sum, Real.log_one, neg_zero, zero_div]
      exact hthird (Finset.mem_biUnion.mpr ⟨(J₁, J₂), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩)
    · intro i₁ i₂ S; by_contra hlt; rw [not_le] at hlt
      exact hfourth (Finset.mem_biUnion.mpr ⟨((i₁, i₂), S), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
    · intro i S A₂; by_contra hlt; rw [not_le] at hlt
      exact hfifth (Finset.mem_biUnion.mpr ⟨(i, S, A₂), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
  -- Crude bound on `I₁.card + ... + I₅.card ≤ 6 * k ^ 2 * P ^ 3`.
  have hP1 : 1 ≤ P := Nat.one_le_pow _ 2 (by decide)
  have hk1 : k ≤ k ^ 2 := by nlinarith
  have hP_le : P ≤ P ^ 3 := by nlinarith [Nat.one_le_pow 2 P (by omega)]
  have hP2_le : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hI1 : I₁.card ≤ 2 * k * P ^ 3 := by
    have hcardI₁_le : I₁.card ≤ 2 * k * (P * (P * P)) := by
      dsimp only [I₁]
      rw [Finset.card_product]
      refine Nat.mul_le_mul ?_ ((Finset.card_filter_le _ _).trans ?_)
      · simp
      · simp [Fintype.card_finset, card_leaf2, P]
    nlinarith [show P * (P * P) = P ^ 3 by ring]
  have hI2 : I₂.card = k * P ^ 2 := by
    dsimp only [I₂]; simp [Fintype.card_finset, card_leaf2, P, sq]
  have hI3 : I₃.card = P := by
    dsimp only [I₃]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, card_leaf2, ← pow_add,
      show 2 ^ l + 2 ^ l = 2 ^ (l + 1) by rw [pow_succ']; ring]
  have hI4 : I₄.card = k ^ 2 * P := by
    dsimp only [I₄]; simp [Fintype.card_finset, card_leaf2, P, sq, mul_assoc]
  have hI5 : I₅.card = k * P ^ 2 := by
    dsimp only [I₅]; simp [Fintype.card_finset, card_leaf2, P, sq]
  have hsumI : I₁.card + I₂.card + I₃.card + I₄.card + I₅.card ≤ 6 * k ^ 2 * P ^ 3 := by
    have ha : I₁.card ≤ 2 * k ^ 2 * P ^ 3 :=
      hI1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk1))
    have hb : I₂.card ≤ k ^ 2 * P ^ 3 := by
      rw [hI2]; exact Nat.mul_le_mul hk1 hP2_le
    have hc : I₃.card ≤ k ^ 2 * P ^ 3 := by
      rw [hI3]; exact hP_le.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hd : I₄.card ≤ k ^ 2 * P ^ 3 := by
      rw [hI4]; exact Nat.mul_le_mul_left _ hP_le
    have he : I₅.card ≤ k ^ 2 * P ^ 3 := by
      rw [hI5]; exact Nat.mul_le_mul hk1 hP2_le
    calc I₁.card + I₂.card + I₃.card + I₄.card + I₅.card
        ≤ 2 * k ^ 2 * P ^ 3 + k ^ 2 * P ^ 3 + k ^ 2 * P ^ 3 +
            k ^ 2 * P ^ 3 + k ^ 2 * P ^ 3 := by omega
      _ = 6 * k ^ 2 * P ^ 3 := by ring
  have hu := fun X Y => sum_union_le_nonneg (s₁ := X) (s₂ := Y) hν_nn
  calc ∑ p ∈ Finset.univ \ goodTop2 hEsub π l σ₁ σ₂ K θ δ, ν p
      ≤ ∑ p ∈
        badDeg ∪ B_outDeg ∪ B_leafUp ∪ B_leafDeg ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅,
        ν p :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => hν_nn _
    _ ≤ (∑ p ∈ badDeg, ν p) + (∑ p ∈ B_outDeg, ν p) + (∑ p ∈ B_leafUp, ν p) +
        (∑ p ∈ B_leafDeg, ν p) + (∑ p ∈ B₁, ν p) + (∑ p ∈ B₂, ν p) +
        (∑ p ∈ B₃, ν p) + (∑ p ∈ B₄, ν p) + (∑ p ∈ B₅, ν p) := by
        linarith [hu (badDeg ∪ B_outDeg ∪ B_leafUp ∪ B_leafDeg ∪ B₁ ∪ B₂ ∪ B₃ ∪
          B₄) B₅,
          hu (badDeg ∪ B_outDeg ∪ B_leafUp ∪ B_leafDeg ∪ B₁ ∪ B₂ ∪ B₃) B₄,
          hu (badDeg ∪ B_outDeg ∪ B_leafUp ∪ B_leafDeg ∪ B₁ ∪ B₂) B₃,
          hu (badDeg ∪ B_outDeg ∪ B_leafUp ∪ B_leafDeg ∪ B₁) B₂,
          hu (badDeg ∪ B_outDeg ∪ B_leafUp ∪ B_leafDeg) B₁,
          hu (badDeg ∪ B_outDeg ∪ B_leafUp) B_leafDeg,
          hu (badDeg ∪ B_outDeg) B_leafUp,
          hu badDeg B_outDeg]
    _ ≤ (((2 * (2 ^ (l + 1) - 1) + 2 * k + 4 * P * (2 ^ (l + 1) - 1) : ℕ) : ℝ)) * θ +
        (((P + (I₁.card + I₂.card + I₃.card + I₄.card + I₅.card) : ℕ) : ℝ)) *
          Real.exp (-(δ * Real.log (K : ℝ))) := by
        push_cast at hbadDeg_le hBoutDeg_le hBleafDeg_le ⊢
        linarith [hbadDeg_le, hBoutDeg_le, hBleafUp_le, hBleafDeg_le,
          hB1, hB2, hB3, hB4, hB5]
    _ ≤ _ := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        exact_mod_cast Nat.add_le_add_left hsumI P

end GoodEventTop

end TripleSums
