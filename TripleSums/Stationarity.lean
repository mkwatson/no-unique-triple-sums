/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Resampling

/-!
We combine the counting and resampling estimates to exclude a stationary binary tree. (Section
5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section Telescoping

variable {G : Type*} [DecidableEq G]

/-- Elementary Shannon entropy bound `∑_{μ x > 0} μ x * (-log (μ x)) ≤ log |ι|`. -/
lemma shannon_entropy_le_log_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ : ι → ℝ) (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : ∑ x, μ x = 1) :
    ∑ x ∈ Finset.univ.filter (fun x => 0 < μ x), μ x * (-Real.log (μ x)) ≤
      Real.log (Fintype.card ι : ℝ) := by
  classical
  let S := Finset.univ.filter fun x : ι => 0 < μ x
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsumS : ∑ x ∈ S, μ x = 1 := by
    rw [← hμ_sum]
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    have hle : μ x ≤ 0 :=
        not_lt.mp fun hpos => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    exact le_antisymm hle (hμ_nn x)
  have hterm : ∀ x ∈ S,
      μ x * (-Real.log (μ x)) - μ x * Real.log (Fintype.card ι : ℝ) ≤
        (Fintype.card ι : ℝ)⁻¹ - μ x := by
    intro x hx
    have hpos : 0 < μ x := (Finset.mem_filter.mp hx).2
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hcard_pos hpos))
    rw [Real.log_div one_ne_zero (mul_pos hcard_pos hpos).ne', Real.log_one, zero_sub,
      Real.log_mul hcard_pos.ne' hpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    have hlhs : μ x * -(Real.log (Fintype.card ι : ℝ) + Real.log (μ x)) =
        μ x * (-Real.log (μ x)) - μ x * Real.log (Fintype.card ι : ℝ) := by ring
    have hrhs : μ x * (1 / ((Fintype.card ι : ℝ) * μ x) - 1) =
        (Fintype.card ι : ℝ)⁻¹ - μ x := by
      field_simp
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumS, one_mul,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsumS] at hsum
  have hScard : (S.card : ℝ) * (Fintype.card ι : ℝ)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hcard_pos, one_mul]
    exact_mod_cast (Finset.card_le_univ S)
  linarith

/-- Level-averaged expected maximum score `P_l = E_σ [E[p_l(false)] + E[p_l(true)]]`. -/
noncomputable def expP2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆
    W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (K l : ℕ) : ℝ :=
  ((Fintype.card (Shape2 k l) : ℝ))⁻¹ *
    ∑ σ : Shape2 k l,
      ((∑ t₁ : ↥(ValidTree2 hEsub π false l σ),
          nuTree hEsub π false l σ t₁ * pMaxTree2 hEsub π K false l σ t₁) +
       (∑ t₂ : ↥(ValidTree2 hEsub π true l σ),
          nuTree hEsub π true l σ t₂ * pMaxTree2 hEsub π K true l σ t₂))

lemma expP2_nonneg {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆
      W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') (K l : ℕ) :
    0 ≤ expP2 hEsub π K l := by
  unfold expP2
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun σ _ => ?_)
  exact add_nonneg
    (Finset.sum_nonneg fun t₁ _ => mul_nonneg (nuTree_pos hEne hEsub hk π false l σ t₁).le
      (pMaxTree2_nonneg hEne hEsub hk π K false l σ t₁))
    (Finset.sum_nonneg fun t₂ _ => mul_nonneg (nuTree_pos hEne hEsub hk π true l σ t₂).le
      (pMaxTree2_nonneg hEne hEsub hk π K true l σ t₂))

/-- Expected maximum score at a single shape `(j, l, σ)` is at most `log |W_j| / log K`. -/
lemma exp_pMaxTree2_le {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {K : ℕ} (hK2 : 2 ≤ K)
    (j : Bool) (l : ℕ) (σ : Shape2 k l) :
    ∑ t : ↥(ValidTree2 hEsub π j l σ),
        nuTree hEsub π j l σ t * pMaxTree2 hEsub π K j l σ t ≤
      Real.log ((binaryAlphabet W₁ W₂ j).card : ℝ) / Real.log (K : ℝ) := by
  classical
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have : Nonempty ↥(binaryAlphabet W₁ W₂ j) := by
    cases j
    · obtain ⟨x, hx⟩ := hW₁; exact ⟨⟨x, hx⟩⟩
    · obtain ⟨x, hx⟩ := hW₂; exact ⟨⟨x, hx⟩⟩
  have hle_hK : ∑ t : ↥(ValidTree2 hEsub π j l σ),
        nuTree hEsub π j l σ t * pMaxTree2 hEsub π K j l σ t ≤
      ∑ t : ↥(ValidTree2 hEsub π j l σ),
        nuTree hEsub π j l σ t * hK K (nuTree hEsub π j l σ) (fun u =>
          root2 hEsub π u.val) t :=
    Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (pMaxTree2_le_hK_root hEne hEsub hk π hK2 j l σ t)
        (nuTree_pos hEne hEsub hk π j l σ t).le
  let supp := (Finset.univ : Finset ↥(binaryAlphabet W₁ W₂ j)).filter fun z => 0 < mu2 E'' j z
  have hmaps : ∀ t ∈ (Finset.univ : Finset ↥(ValidTree2 hEsub π j l σ)),
      root2 hEsub π t.val ∈ supp := fun t _ => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← fibreMass_tree_root hEne hEsub hk π j l σ t]
    exact fibreMass_pos (nuTree_pos hEne hEsub hk π j l σ) _ t
  have hfib_sum : ∑ t : ↥(ValidTree2 hEsub π j l σ),
        nuTree hEsub π j l σ t * hK K (nuTree hEsub π j l σ) (fun u => root2 hEsub π u.val) t =
      (∑ z ∈ supp, mu2 E'' j z * (-Real.log (mu2 E'' j z))) / Real.log (K : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hconst : ∀ t ∈ (Finset.univ : Finset ↥(ValidTree2 hEsub π j l σ)).filter
        (fun t => root2 hEsub π t.val = z),
        nuTree hEsub π j l σ t * hK K (nuTree hEsub π j l σ) (fun u => root2 hEsub π u.val) t =
        nuTree hEsub π j l σ t * (-Real.log (mu2 E'' j z) / Real.log (K : ℝ)) := by
      intro t ht
      have hr := (Finset.mem_filter.mp ht).2
      unfold hK surprisal
      rw [fibreMass_tree_root hEne hEsub hk π j l σ t, hr]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    have hmass : ∑ t ∈ (Finset.univ : Finset ↥(ValidTree2 hEsub π j l σ)).filter
        (fun t => root2 hEsub π t.val = z), nuTree hEsub π j l σ t = mu2 E'' j z := by
      by_cases hne : ((Finset.univ : Finset ↥(ValidTree2 hEsub π j l σ)).filter
          (fun t => root2 hEsub π t.val = z)).Nonempty
      · obtain ⟨t₀, ht₀⟩ := hne
        have hr0 : root2 hEsub π t₀.val = z := (Finset.mem_filter.mp ht₀).2
        have hbox : (Finset.univ : Finset ↥(ValidTree2 hEsub π j l σ)).filter
            (fun t => root2 hEsub π t.val = z) =
            fibreAt (fun u : ↥(ValidTree2 hEsub π j l σ) => root2 hEsub π u.val) t₀ := by
          ext u; simp [fibreAt, hr0]
        rw [hbox]
        change fibreMass (nuTree hEsub π j l σ) (fun u => root2 hEsub π u.val) t₀ = _
        rw [fibreMass_tree_root hEne hEsub hk π j l σ t₀, hr0]
      · exfalso
        have hpos : 0 < mu2 E'' j z := (Finset.mem_filter.mp hz).2
        rw [← prob2Cond_root_sum hEne hEsub hk π l j σ z] at hpos
        obtain ⟨u, hu, hupos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
        obtain ⟨hs, hr⟩ := (Finset.mem_filter.mp hu).2
        have hv : valid2 hEsub π u := by
          have hp : 0 < prob2 hEsub π u := by
            have hnn := prob2_nonneg hEsub π u
            by_contra hle; push Not at hle
            have : prob2 hEsub π u = 0 := le_antisymm hle hnn
            exact hupos (by simp [prob2Cond, this])
          exact (prob2_pos_iff_valid2 hEne hEsub hk π u).mp hp
        have hmem : (⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hv⟩⟩ :
            ↥(ValidTree2 hEsub π j l σ)) ∈ (Finset.univ : Finset _).filter
            (fun t => root2 hEsub π t.val = z) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
        exact hne ⟨_, hmem⟩
    rw [hmass]; ring
  have hsh := shannon_entropy_le_log_card (mu2 E'' j)
    (fun z => by unfold mu2; positivity) (sum_mu2 hEne hEsub j)
  have hcard_eq : Fintype.card
      ↥(binaryAlphabet W₁ W₂ j) = (binaryAlphabet W₁ W₂ j).card :=
      Fintype.card_coe _
  rw [hcard_eq] at hsh
  exact hle_hK.trans (hfib_sum ▸ div_le_div_of_nonneg_right hsh hlogK.le)

lemma expP2_le {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') {K : ℕ} (hK2 : 2 ≤ K)
    {a₁ a₂ : ℝ}
    (hW₁_le : (W₁.card : ℝ) ≤ (K : ℝ) ^ (a₁ + 0.01))
    (hW₂_le : (W₂.card : ℝ) ≤ (K : ℝ) ^ (a₂ + 0.01)) (l : ℕ) :
    expP2 hEsub π K l ≤ a₁ + a₂ + 0.02 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hW1pos : (0 : ℝ) < (W₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)
  have hW2pos : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)
  have hcardlog_le : Real.log (W₁.card : ℝ) / Real.log (K : ℝ) ≤ a₁ + 0.01 := by
    rw [div_le_iff₀ hlogK]
    have := Real.log_le_log hW1pos hW₁_le
    rwa [Real.log_rpow hKpos] at this
  have hcardlog_le' : Real.log (W₂.card : ℝ) / Real.log (K : ℝ) ≤ a₂ + 0.01 := by
    rw [div_le_iff₀ hlogK]
    have := Real.log_le_log hW2pos hW₂_le
    rwa [Real.log_rpow hKpos] at this
  have hSpos : (0 : ℝ) < (Fintype.card (Shape2 k l) : ℝ) := by
    rw [card_shape2]; have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    exact_mod_cast pow_pos (by omega : 0 < k) (2 ^ l - 1)
  unfold expP2
  calc ((Fintype.card (Shape2 k l) : ℝ))⁻¹ * ∑ σ : Shape2 k l, _
      ≤ ((Fintype.card (Shape2 k l) : ℝ))⁻¹ * ∑ _σ : Shape2 k l, (a₁ + a₂ + 0.02) :=
        by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ =>
          ?_) (inv_nonneg.mpr hSpos.le)
        have ha := exp_pMaxTree2_le hW₁ hW₂ hEne hEsub hk π hK2 false l σ
        have hb := exp_pMaxTree2_le hW₁ hW₂ hEne hEsub hk π hK2 true l σ
        simp only [binaryAlphabet, Bool.false_eq_true, ↓reduceIte] at ha
        simp only [binaryAlphabet, ↓reduceIte] at hb
        linarith
    _ = ((Fintype.card (Shape2 k l) : ℝ))⁻¹ *
        ((Fintype.card (Shape2 k l) : ℝ) * (a₁ + a₂ + 0.02)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = a₁ + a₂ + 0.02 := by rw [← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]

/-- Exact telescoping identity for the shape-averaged expected sum of losses across `Fin k`. -/
lemma avg_sum_lossTop2_eq {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEne : E''.Nonempty)
    (hEsub : E'' ⊆
      W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k) (π : Fin k → Equiv.Perm ↥E'') (K l : ℕ) :
    ((Fintype.card (Shape2 k l) : ℝ) ^ 2)⁻¹ *
      ∑ σ₁ : Shape2 k l, ∑ σ₂ : Shape2 k l,
        ∑ p : ↥(ValidPair2 hEsub π l σ₁ σ₂),
          nuTop hEsub π l σ₁ σ₂ p * ∑ i : Fin k, lossTop2 hEsub π K i p =
      (k : ℝ) * (expP2 hEsub π K l - expP2 hEsub π K (l + 1)) := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSpos : (0 : ℝ) < (Fintype.card (Shape2 k l) : ℝ) := by
    rw [card_shape2]; exact_mod_cast pow_pos (by omega : 0 < k) (2 ^ l - 1)
  let E₁ (m : ℕ) (σ : Shape2 k m) : ℝ :=
    ∑ t₁ : ↥(ValidTree2 hEsub π false m σ),
      nuTree hEsub π false m σ t₁ * pMaxTree2 hEsub π K false m σ t₁
  let E₂ (m : ℕ) (σ : Shape2 k m) : ℝ :=
    ∑ t₂ : ↥(ValidTree2 hEsub π true m σ),
      nuTree hEsub π true m σ t₂ * pMaxTree2 hEsub π K true m σ t₂
  -- Marginal expectations under `nuTop`.
  have hmarg1 : ∀ (σ₁ σ₂ : Shape2 k l),
      ∑ p : ↥(ValidPair2 hEsub π l σ₁ σ₂),
        nuTop hEsub π l σ₁ σ₂ p * pMaxTree2 hEsub π K false l σ₁ (fstValid hEsub π p) =
          E₁ l σ₁ := by
    intro σ₁ σ₂
    rw [← Finset.sum_fiberwise_of_maps_to (g := fstValid hEsub π) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    have hcongr : ∑ p ∈ Finset.univ.filter (fun p => fstValid hEsub π p = t₁),
        nuTop hEsub π l σ₁ σ₂ p * pMaxTree2 hEsub π K false l σ₁ (fstValid hEsub π p) =
        ∑ p ∈ Finset.univ.filter (fun p => fstValid hEsub π p = t₁),
        nuTop hEsub π l σ₁ σ₂ p * pMaxTree2 hEsub π K false l σ₁ t₁ :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, ← Finset.sum_mul]
    congr 1
    by_cases hne : ((Finset.univ : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂)).filter
        (fun p => fstValid hEsub π p = t₁)).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hf0 : fstValid hEsub π p₀ = t₁ := (Finset.mem_filter.mp hp₀).2
      have hbox : (Finset.univ : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂)).filter
          (fun p => fstValid hEsub π p = t₁) = fibreAt (fstValid hEsub π) p₀ := by
        ext p; simp [fibreAt, hf0]
      rw [hbox]
      change fibreMass (nuTop hEsub π l σ₁ σ₂) (fun q => id (fstValid hEsub π q)) p₀ = _
      rw [fibreMass_top_fst hEne hEsub hk π id p₀, hf0]
      unfold fibreMass
      have : fibreAt (id : ↥(ValidTree2 hEsub π false l σ₁) → _) t₁ = {t₁} := by
          ext u; simp [fibreAt]
      rw [this, Finset.sum_singleton]
    · exfalso
      have hpos : 0 < mu2 E'' false (root2 hEsub π t₁.val) := by
        rw [← fibreMass_tree_root hEne hEsub hk π false l σ₁ t₁]
        exact fibreMass_pos (nuTree_pos hEne hEsub hk π false l σ₁) _ t₁
      have hdpos : 0 < deg2 E'' false (root2 hEsub π t₁.val) := by
        unfold mu2 at hpos
        have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
        exact_mod_cast (div_pos_iff_of_pos_right hEpos).mp hpos
      obtain ⟨⟨e1, e2⟩, he⟩ := Finset.card_pos.mp hdpos
      obtain ⟨heE, he1⟩ := Finset.mem_filter.mp he
      let y : ↥(binaryAlphabet W₁ W₂ true) := ⟨e2, (Finset.mem_product.mp (hEsub heE)).2⟩
      have hm2pos : 0 < mu2 E'' true y :=
        div_pos (Nat.cast_pos.mpr (deg2_pos_of_mem
            (show ((⟨e1, (Finset.mem_product.mp (hEsub heE)).1⟩ :
              ↥(binaryAlphabet W₁ W₂ false)).val, y.val) ∈ E''
              from heE)).2)
          (Nat.cast_pos.mpr (Finset.card_pos.mpr hEne))
      rw [← prob2Cond_root_sum hEne hEsub hk π l true σ₂ y] at hm2pos
      obtain ⟨t₂, ht₂, ht2p⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm2pos.ne'
      obtain ⟨hs2, hr2⟩ := (Finset.mem_filter.mp ht₂).2
      have hv2 : valid2 hEsub π t₂ := by
        have hp : 0 < prob2 hEsub π t₂ := by
          have hnn := prob2_nonneg hEsub π t₂
          by_contra hle; push Not at hle
          exact ht2p (by simp [prob2Cond, le_antisymm hle hnn])
        exact (prob2_pos_iff_valid2 hEne hEsub hk π t₂).mp hp
      have hm1 := (Finset.mem_filter.mp t₁.prop).2
      have he12 : ((root2 hEsub π t₁.val).val, (root2 hEsub π t₂).val) ∈ E'' := by
        rw [hr2]; simpa [y, ← he1] using heE
      let p : ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
        ⟨(t₁.val, t₂),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1.1, hs2, hm1.2, hv2, he12⟩⟩
      exact hne ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext rfl⟩⟩
  have hmarg2 : ∀ (σ₁ σ₂ : Shape2 k l),
      ∑ p : ↥(ValidPair2 hEsub π l σ₁ σ₂),
        nuTop hEsub π l σ₁ σ₂ p * pMaxTree2 hEsub π K true l σ₂ (sndValid hEsub π p) =
          E₂ l σ₂ := by
    intro σ₁ σ₂
    rw [← Finset.sum_fiberwise_of_maps_to (g := sndValid hEsub π) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    have hcongr : ∑ p ∈ Finset.univ.filter (fun p => sndValid hEsub π p = t₂),
        nuTop hEsub π l σ₁ σ₂ p * pMaxTree2 hEsub π K true l σ₂ (sndValid hEsub π p) =
        ∑ p ∈ Finset.univ.filter (fun p => sndValid hEsub π p = t₂),
        nuTop hEsub π l σ₁ σ₂ p * pMaxTree2 hEsub π K true l σ₂ t₂ :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, ← Finset.sum_mul]
    congr 1
    by_cases hne : ((Finset.univ : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂)).filter
        (fun p => sndValid hEsub π p = t₂)).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hs0 : sndValid hEsub π p₀ = t₂ := (Finset.mem_filter.mp hp₀).2
      have hbox : (Finset.univ : Finset ↥(ValidPair2 hEsub π l σ₁ σ₂)).filter
          (fun p => sndValid hEsub π p = t₂) = fibreAt (sndValid hEsub π) p₀ := by
        ext p; simp [fibreAt, hs0]
      rw [hbox]
      change fibreMass (nuTop hEsub π l σ₁ σ₂) (fun q => id (sndValid hEsub π q)) p₀ = _
      rw [fibreMass_top_snd hEne hEsub hk π id p₀, hs0]
      unfold fibreMass
      have : fibreAt (id : ↥(ValidTree2 hEsub π true l σ₂) → _) t₂ = {t₂} := by
          ext u; simp [fibreAt]
      rw [this, Finset.sum_singleton]
    · exfalso
      have hpos : 0 < mu2 E'' true (root2 hEsub π t₂.val) := by
        rw [← fibreMass_tree_root hEne hEsub hk π true l σ₂ t₂]
        exact fibreMass_pos (nuTree_pos hEne hEsub hk π true l σ₂) _ t₂
      have hdpos : 0 < deg2 E'' true (root2 hEsub π t₂.val) := by
        unfold mu2 at hpos
        have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
        exact_mod_cast (div_pos_iff_of_pos_right hEpos).mp hpos
      obtain ⟨⟨e1, e2⟩, he⟩ := Finset.card_pos.mp hdpos
      obtain ⟨heE, he2⟩ := Finset.mem_filter.mp he
      let x : ↥(binaryAlphabet W₁ W₂ false) := ⟨e1, (Finset.mem_product.mp (hEsub heE)).1⟩
      have hm1pos : 0 < mu2 E'' false x :=
        div_pos (Nat.cast_pos.mpr (deg2_pos_of_mem
            (show (x.val,
              (⟨e2, (Finset.mem_product.mp (hEsub heE)).2⟩ :
                ↥(binaryAlphabet W₁ W₂ true)).val) ∈
              E''
              from heE)).1)
          (Nat.cast_pos.mpr (Finset.card_pos.mpr hEne))
      rw [← prob2Cond_root_sum hEne hEsub hk π l false σ₁ x] at hm1pos
      obtain ⟨t₁, ht₁, ht1p⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm1pos.ne'
      obtain ⟨hs1, hr1⟩ := (Finset.mem_filter.mp ht₁).2
      have hv1 : valid2 hEsub π t₁ := by
        have hp : 0 < prob2 hEsub π t₁ := by
          have hnn := prob2_nonneg hEsub π t₁
          by_contra hle; push Not at hle
          exact ht1p (by simp [prob2Cond, le_antisymm hle hnn])
        exact (prob2_pos_iff_valid2 hEne hEsub hk π t₁).mp hp
      have hm2 := (Finset.mem_filter.mp t₂.prop).2
      have he12 : ((root2 hEsub π t₁).val, (root2 hEsub π t₂.val).val) ∈ E'' := by
        rw [hr1]; simpa [x, ← he2] using heE
      let p : ↥(ValidPair2 hEsub π l σ₁ σ₂) :=
        ⟨(t₁, t₂.val),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, hm2.1, hv1, hm2.2, he12⟩⟩
      exact hne ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext rfl⟩⟩
  have hmarg_out : ∀ (σ₁ σ₂ : Shape2 k l) (b : Bool) (i : Fin k),
      ∑ p : ↥(ValidPair2 hEsub π l σ₁ σ₂),
        nuTop hEsub π l σ₁ σ₂ p * pMaxTop2 hEsub π K b i p =
      if b then E₂ (l + 1) (i, σ₁, σ₂) else E₁ (l + 1) (i, σ₁, σ₂) := by
    intro σ₁ σ₂ b i
    have hrew : ∑ p : ↥(ValidPair2 hEsub π l σ₁ σ₂),
          nuTop hEsub π l σ₁ σ₂ p * pMaxTop2 hEsub π K b i p =
        ∑ t : ↥(ValidTree2 hEsub π b (l + 1) (i, σ₁, σ₂)),
          nuTree hEsub π b (l + 1) (i, σ₁, σ₂) t *
            pMaxTree2 hEsub π K b (l + 1) (i, σ₁, σ₂) t := by
      rw [← Equiv.sum_comp (pairToNode hEsub π l σ₁ σ₂ i b)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [nuTop_eq_nuTree hEsub hk π l σ₁ σ₂ i b p]; rfl
    cases b <;> exact hrew
  -- Compute per-`(σ₁, σ₂)` sum.
  have hper : ∀ (σ₁ σ₂ : Shape2 k l),
      ∑ p : ↥(ValidPair2 hEsub π l σ₁ σ₂),
        nuTop hEsub π l σ₁ σ₂ p * ∑ i : Fin k, lossTop2 hEsub π K i p =
      (k : ℝ) * (E₁ l σ₁ + E₂ l σ₂) -
        ∑ i : Fin k, (E₁ (l + 1) (i, σ₁, σ₂) + E₂ (l + 1) (i, σ₁, σ₂)) := by
    intro σ₁ σ₂
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin k,
        ∑ p : ↥(ValidPair2 hEsub π l σ₁ σ₂),
          nuTop hEsub π l σ₁ σ₂ p * lossTop2 hEsub π K i p =
        E₁ l σ₁ + E₂ l σ₂ -
          (E₁ (l + 1) (i, σ₁, σ₂) + E₂ (l + 1) (i, σ₁, σ₂)) := by
      intro i
      have hlin : ∀ p : ↥(ValidPair2 hEsub π l σ₁ σ₂),
          nuTop hEsub π l σ₁ σ₂ p * lossTop2 hEsub π K i p =
          nuTop hEsub π l σ₁ σ₂ p *
            pMaxTree2 hEsub π K false l σ₁ (fstValid hEsub π p) +
          nuTop hEsub π l σ₁ σ₂ p * pMaxTree2 hEsub π K true l σ₂ (sndValid hEsub π p) -
          nuTop hEsub π l σ₁ σ₂ p * pMaxTop2 hEsub π K false i p -
          nuTop hEsub π l σ₁ σ₂ p * pMaxTop2 hEsub π K true i p :=
            fun p => by unfold lossTop2; ring
      simp_rw [hlin, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hmarg1 σ₁ σ₂, hmarg2 σ₁ σ₂]
      have ho1 := hmarg_out σ₁ σ₂ false i
      have ho2 := hmarg_out σ₁ σ₂ true i
      simp only [Bool.false_eq_true, ↓reduceIte] at ho1
      simp only [↓reduceIte] at ho2
      rw [ho1, ho2]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hper, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS_next : (Fintype.card (Shape2 k (l + 1)) : ℝ) =
      (k : ℝ) * (Fintype.card (Shape2 k l) : ℝ) ^ 2 := by
    rw [card_shape2, card_shape2]
    have hl_one : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
    have hnat : k ^ (2 ^ (l + 1) - 1) = k * (k ^ (2 ^ l - 1)) ^ 2 := by
      rw [← pow_mul, ← pow_succ', show 2 ^ (l + 1) - 1 = (2 ^ l - 1) * 2 + 1 by
        rw [pow_succ']; omega]
    exact_mod_cast hnat
  have hsum_next : ∀ f : Shape2 k (l + 1) → ℝ,
      ∑ σ₁ : Shape2 k l, ∑ σ₂ : Shape2 k l, ∑ i : Fin k, f (i, σ₁, σ₂) =
      ∑ σ : Shape2 k (l + 1), f σ := by
    intro f
    let g : Fin k × (Shape2 k l × Shape2 k l) → ℝ := f
    have hl_one : ∑ σ : Fin k × (Shape2 k l × Shape2 k l), g σ =
        ∑ i : Fin k, ∑ σ₁ : Shape2 k l, ∑ σ₂ : Shape2 k l, f (i, σ₁, σ₂) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    have hright : ∑ i : Fin k, ∑ σ₁ : Shape2 k l, ∑ σ₂ : Shape2 k l, f (i,
      σ₁, σ₂) =
        ∑ σ₁ : Shape2 k l, ∑ i : Fin k, ∑ σ₂ : Shape2 k l, f (i, σ₁, σ₂) :=
          Finset.sum_comm
    have hthird : ∑ σ₁ : Shape2 k l, ∑ i : Fin k, ∑ σ₂ : Shape2 k l, f (i,
      σ₁, σ₂) =
        ∑ σ₁ : Shape2 k l, ∑ σ₂ : Shape2 k l, ∑ i : Fin k, f (i, σ₁, σ₂) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    exact (hl_one.trans (hright.trans hthird)).symm
  have hsum1 : ∑ σ₁ : Shape2 k l, ∑ _σ₂ : Shape2 k l, E₁ l σ₁ =
      (Fintype.card (Shape2 k l) : ℝ) * ∑ σ₁ : Shape2 k l, E₁ l σ₁ := by
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum2 : ∑ _σ₁ : Shape2 k l, ∑ σ₂ : Shape2 k l, E₂ l σ₂ =
      (Fintype.card (Shape2 k l) : ℝ) * ∑ σ₂ : Shape2 k l, E₂ l σ₂ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [Finset.sum_add_distrib]
  rw [hsum_next (E₁ (l + 1)), hsum_next (E₂ (l + 1)), hsum1, hsum2]
  unfold expP2
  change _ =
    (k : ℝ) * (((Fintype.card (Shape2 k l) : ℝ))⁻¹ * ∑ σ, (E₁ l σ + E₂ l σ) -
    ((Fintype.card (Shape2 k (l + 1)) : ℝ))⁻¹ * ∑ σ, (E₁ (l + 1) σ + E₂ (l + 1) σ))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hS_next]
  field_simp

/-- Existence of a height `l < L` and shapes `(σ₁,
  σ₂)` with expected sum of losses `< 1 / 20`.
-/
lemma exists_good_level_shape2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {a₁ a₂ : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (π : Fin (tree2K a₁ a₂) → Equiv.Perm ↥E'') {K : ℕ} (hK2 : 2 ≤ K)
    (hW₁_le : (W₁.card : ℝ) ≤ (K : ℝ) ^ (a₁ + 0.01))
    (hW₂_le : (W₂.card : ℝ) ≤ (K : ℝ) ^ (a₂ + 0.01)) :
    ∃ l < tree2Height a₁ a₂, ∃ σ₁ σ₂ : Shape2 (tree2K a₁ a₂) l,
      ∑ p : ↥(ValidPair2 hEsub π l σ₁ σ₂),
        nuTop hEsub π l σ₁ σ₂ p * ∑ i : Fin (tree2K a₁ a₂), lossTop2 hEsub π K i p ≤
          1 / 20 := by
  let k := tree2K a₁ a₂
  let L := tree2Height a₁ a₂
  have hk1 : 1 ≤ k := by have := tree2K_ge_two a₁ a₂; omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (tree2Height_pos ha₁ ha₂)
  let avgL (l : ℕ) : ℝ :=
    ((Fintype.card (Shape2 k l) : ℝ) ^ 2)⁻¹ *
      ∑ σ₁ : Shape2 k l, ∑ σ₂ : Shape2 k l,
        ∑ p : ↥(ValidPair2 hEsub π l σ₁ σ₂),
          nuTop hEsub π l σ₁ σ₂ p * ∑ i : Fin k, lossTop2 hEsub π K i p
  have htele : ∑ l ∈ Finset.range L, avgL l ≤ (k : ℝ) * (a₁ + a₂ + 0.02) := by
    have hrew : ∑ l ∈ Finset.range L, avgL l =
        (k : ℝ) * (expP2 hEsub π K 0 - expP2 hEsub π K L) := by
      have hterm : ∀ l, avgL l = (k : ℝ) * (expP2 hEsub π K l - expP2 hEsub π K (l + 1)) :=
        fun l => avg_sum_lossTop2_eq hEne hEsub hk1 π K l
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have h := Finset.sum_range_sub' (fun l => expP2 hEsub π K l) L
      linarith
    rw [hrew]
    have hEneSpec := expP2_le hW₁ hW₂ hEne hEsub hk1 π hK2 hW₁_le hW₂_le 0
    have hL := expP2_nonneg hEne hEsub hk1 π K L
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hL_ge : (L : ℝ) * (1 / 20 : ℝ) ≥ (k : ℝ) * (a₁ + a₂ + 0.02) := by
    have hceil : a₁ + a₂ + 2 ≤ (Nat.ceil (a₁ + a₂ + 2) : ℝ) := Nat.le_ceil _
    have hLeq : (L : ℝ) = 20 * (k : ℝ) * (Nat.ceil (a₁ + a₂ + 2) : ℝ) := by
      dsimp only [L, tree2Height]; push_cast; ring
    rw [hLeq]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hex_l : ∃ l ∈ Finset.range L, avgL l ≤ 1 / 20 := by
    by_contra hall; push Not at hall
    have hgt : (L : ℝ) * (1 / 20 : ℝ) < ∑ l ∈ Finset.range L, avgL l := by
      calc (L : ℝ) * (1 / 20 : ℝ) = ∑ _l ∈ Finset.range L, (1 / 20 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ < ∑ l ∈ Finset.range L, avgL l :=
            Finset.sum_lt_sum_of_nonempty
              (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp (tree2Height_pos ha₁ ha₂)))
              fun l hl => hall l hl
    linarith
  obtain ⟨l, hl, havg_le⟩ := hex_l
  have hSpos : (0 : ℝ) < (Fintype.card (Shape2 k l) : ℝ) := by
    rw [card_shape2]; exact_mod_cast pow_pos (by omega : 0 < k) (2 ^ l - 1)
  have hsum_le : ∑ p_s : Shape2 k l × Shape2 k l,
        (∑ p : ↥(ValidPair2 hEsub π l p_s.1 p_s.2),
          nuTop hEsub π l p_s.1 p_s.2 p * ∑ i : Fin k, lossTop2 hEsub π K i p) ≤
      (Fintype.card (Shape2 k l) : ℝ) ^ 2 * (1 / 20 : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hmul := mul_le_mul_of_nonneg_left havg_le (sq_nonneg (Fintype.card (Shape2 k l) : ℝ))
    dsimp only [avgL] at hmul
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hSpos.ne'), one_mul] at hmul
  have hex_s : ∃ p_s : Shape2 k l × Shape2 k l,
      ∑ p : ↥(ValidPair2 hEsub π l p_s.1 p_s.2),
        nuTop hEsub π l p_s.1 p_s.2 p * ∑ i : Fin k, lossTop2 hEsub π K i p ≤ 1 / 20 := by
    by_contra hall; push Not at hall
    have hne_s : (Finset.univ : Finset (Shape2 k l × Shape2 k l)).Nonempty := by
      have hcard : 0 < Fintype.card (Shape2 k l × Shape2 k l) := by
        rw [Fintype.card_prod]; exact_mod_cast mul_pos hSpos hSpos
      exact Finset.card_pos.mp (by rwa [Finset.card_univ])
    have hgt : (Fintype.card (Shape2 k l) : ℝ) ^ 2 * (1 / 20 : ℝ) <
        ∑ p_s : Shape2 k l × Shape2 k l,
          ∑ p : ↥(ValidPair2 hEsub π l p_s.1 p_s.2),
            nuTop hEsub π l p_s.1 p_s.2 p * ∑ i : Fin k, lossTop2 hEsub π K i p := by
      calc (Fintype.card (Shape2 k l) : ℝ) ^ 2 * (1 / 20 : ℝ)
          = ∑ _p_s : Shape2 k l × Shape2 k l, (1 / 20 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
              Nat.cast_mul, sq]
        _ < _ := Finset.sum_lt_sum_of_nonempty hne_s fun p_s _ => hall p_s
    linarith
  obtain ⟨⟨σ₁, σ₂⟩, hσ⟩ := hex_s
  exact ⟨l, Finset.mem_range.mp hl, σ₁, σ₂, hσ⟩

variable [AddCommGroup G]

/-- From a low-loss height `l < L`, good-event
complement bound, and leaf-surprisal concentration, extract a dense pair `(i₁, i₂)` with
matching clipped maximizers and derive `False` via `resample_two_alphabet_witness`. -/
private lemma binary_pigeonhole_contradiction
    {W₁ W₂ F₀ F_D : Finset G} {r₀ r_D K : ℕ} {E'' : Finset (G × G)}
    {a₁ a₂ : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    (hK2 : 2 ≤ K)
    (hW₁_le : (W₁.card : ℝ) ≤ (K : ℝ) ^ (a₁ + 0.01))
    (hW₂_le : (W₂.card : ℝ) ≤ (K : ℝ) ^ (a₂ + 0.01))
    (hρ_ge : (K : ℝ) ^ (-tree2Eps a₁ a₂) ≤
      (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)))
    (hD_cap : ∀ n₁p n₂p n₁m n₂m : ℕ, n₁p + n₂p + n₁m + n₂m ≤
      4 * 2 ^ tree2Height a₁ a₂ →
      ∀ z ∈ W₁ - W₁,
        HasTwoAlphabetWitness W₁ W₂ K (ballOn F₀ (4 * 2 ^ tree2Height a₁ a₂ * r₀))
          (tree2C0 a₁ a₂) n₁p n₂p n₁m n₂m z → z ∈ ballOn F_D r_D)
    (π : Fin (tree2K a₁ a₂) → Equiv.Perm ↥E'')
    (hπerr : ∀ (i : Fin (tree2K a₁ a₂)) (e : ↥E''),
      (e.val.1 + e.val.2) - ((π i e).val.1 + (π i e).val.2) ∈ ballOn F₀ r₀)
    (hπsep : ∀ i j : Fin (tree2K a₁ a₂), i ≠ j → ∀ e : ↥E'',
      (π i e).val.1 - (π j e).val.1 ∉ ballOn F_D r_D)
    {l : ℕ} (hlL : l < tree2Height a₁ a₂)
    (σ₁ σ₂ : Shape2 (tree2K a₁ a₂) l)
    (havg_le : ∑ p : ↥(ValidPair2 hEsub π l σ₁ σ₂),
      nuTop hEsub π l σ₁ σ₂ p * ∑ i : Fin (tree2K a₁ a₂), lossTop2 hEsub π K i p ≤
        1 / 20)
    (hθ_pos : 0 < (K : ℝ) ^ (-tree2Eps a₁ a₂))
    (hθ_le1 : (K : ℝ) ^ (-tree2Eps a₁ a₂) ≤ 1)
    (hθ_005 : (K : ℝ) ^ (-(0.005 : ℝ)) ≤ (K : ℝ) ^ (-tree2Eps a₁ a₂))
    (hε_le_δ : tree2Eps a₁ a₂ ≤ (1 : ℝ) / (10 ^ 5 * (tree2K a₁ a₂ : ℝ)))
    (hη_ge : ∀ p ∈ goodTop2 hEsub π l σ₁ σ₂ K ((K : ℝ) ^ (-tree2Eps a₁ a₂))
        ((1 : ℝ) / (10 ^ 5 * (tree2K a₁ a₂ : ℝ))),
      ∀ J : Finset (Leaf2 (l + 1)),
        leafRefLog W₁ W₂ K J - 8 * ((1 : ℝ) / (10 ^ 5 * (tree2K a₁ a₂ : ℝ))) ≤
          hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ∧
        hK K (nuTop hEsub π l σ₁ σ₂) (leafPair2 J) p ≤
          leafRefLog W₁ W₂ K J + 8 * ((1 : ℝ) / (10 ^ 5 * (tree2K a₁ a₂ : ℝ))))
    (hsmall : 20 * (8 * ((1 : ℝ) / (10 ^ 5 * (tree2K a₁ a₂ : ℝ)))) +
      6 * ((1 : ℝ) / (10 ^ 5 * (tree2K a₁ a₂ : ℝ))) + 4 * tree2Eps a₁ a₂ ≤ 0.01)
    (hneg_fac : ((K : ℝ) ^ (-tree2Eps a₁ a₂))⁻¹ *
      (((E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ))) *
        (K : ℝ) ^ (-tree2Eps a₁ a₂))⁻¹ ^ (3 * 2 ^ (l + 1) - 2) ≤
          (K : ℝ) ^ (0.01 : ℝ))
    (hbad_mass : ∑ p ∈ Finset.univ \
        goodTop2 hEsub π l σ₁ σ₂ K ((K : ℝ) ^ (-tree2Eps a₁ a₂))
          ((1 : ℝ) / (10 ^ 5 * (tree2K a₁ a₂ : ℝ))),
      nuTop hEsub π l σ₁ σ₂ p ≤
      (1000 * (2 * (tree2K a₁ a₂ : ℝ) * (a₁ + a₂ + 1) + 1))⁻¹) : False := by
  classical
  let k := tree2K a₁ a₂
  let L := tree2Height a₁ a₂
  let ε := tree2Eps a₁ a₂
  let δ : ℝ := (1 : ℝ) / (10 ^ 5 * (k : ℝ))
  let θ : ℝ := (K : ℝ) ^ (-ε)
  let η : ℝ := 8 * δ
  let P_max : ℕ := 2 ^ (2 ^ L)
  have hk2 : 2 ≤ k := tree2K_ge_two a₁ a₂
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let Ω := ↥(ValidPair2 hEsub π l σ₁ σ₂)
  let ν := nuTop hEsub π l σ₁ σ₂
  have hν_pos := nuTop_pos hEne hEsub hk1 π l σ₁ σ₂
  have hν_nn : ∀ p : Ω, 0 ≤ ν p := fun p => (hν_pos p).le
  have hν_sum := nuTop_sum hEne hEsub hk1 π l σ₁ σ₂
  let G_top := goodTop2 hEsub π l σ₁ σ₂ K θ δ
  -- 4. Markov on `G_top` gives `G_good = {p ∈ G_top | ∀ i, lossTop2 i p < 0.11}` of mass `≥ 1
  -- / 2`.
  let G_good := G_top.filter fun p => ∀ i : Fin k, lossTop2 hEsub π K i p < 0.11
  have hGgood_mass : (1 / 2 : ℝ) ≤ ∑ p ∈ G_good, ν p := by
    let err_loss : ℝ := (1 : ℝ) / (1000 * (k : ℝ))
    have herr_ge : ∀ p ∈ G_top, ∀ i : Fin k, -err_loss ≤ lossTop2 hEsub π K i p := by
      intro p hp i
      have hsub := two_output_subadd2 hW₁ hW₂ hEne hEsub hk1 π hK2 hθ_pos hρ_ge (le_refl θ)
        p hp (hη_ge p hp) i (exactMaxTop2 hEsub π K false i p) (exactMaxTop2 hEsub π K true i p)
      have he1 : scoreTop2 hEsub π K false i (exactMaxTop2 hEsub π K false i p) p =
          pMaxTop2 hEsub π K false i p := by
        rw [scoreTop2_eq_scoreTree2 hEsub hk1 π K false i]; exact scoreTree2_exactMax ..
      have he2 : scoreTop2 hEsub π K true i (exactMaxTop2 hEsub π K true i p) p =
          pMaxTop2 hEsub π K true i p := by
        rw [scoreTop2_eq_scoreTree2 hEsub hk1 π K true i]; exact scoreTree2_exactMax ..
      have hnn : (0 : ℝ) ≤ (0.8 : ℝ) * (((exactMaxTop2 hEsub π K false i p ∩
          exactMaxTop2 hEsub π K true i p).card : ℕ) : ℝ) := by positivity
      have hbound : 4 * η + 2 * δ + 3 * ε ≤ err_loss := by
        have hεδ : ε ≤ δ := hε_le_δ
        have hη_le : 4 * η + 2 * δ + 3 * ε ≤ 37 * δ := by dsimp only [η]; linarith
        have hδ_le : 37 * δ ≤ err_loss := by
          dsimp only [δ, err_loss]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact hη_le.trans hδ_le
      rw [he1, he2] at hsub
      dsimp only [δ, k] at hsub
      dsimp only [η, δ, ε, k] at hbound
      unfold lossTop2; linarith
    have hsum_Gtop : ∑ p ∈ G_top, ν p * ((∑ i : Fin k, lossTop2 hEsub π K i p) + 0.001) ≤
        0.052 := by
      have hsplit : ∑ p : Ω, ν p * ∑ i : Fin k, lossTop2 hEsub π K i p =
          (∑ p ∈ G_top, ν p * ∑ i : Fin k, lossTop2 hEsub π K i p) +
          (∑ p ∈ Finset.univ \ G_top, ν p * ∑ i : Fin k, lossTop2 hEsub π K i p) :=
        (Finset.sum_add_sum_compl G_top _).symm
      have hcompl_lb : -(2 * (k : ℝ) * (a₁ + a₂ + 1)) *
          (∑ p ∈ Finset.univ \ G_top, ν p) ≤
          ∑ p ∈ Finset.univ \ G_top, ν p * ∑ i : Fin k, lossTop2 hEsub π K i p := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        have hli : -(2 * (k : ℝ) * (a₁ + a₂ + 1)) ≤
            ∑ i : Fin k, lossTop2 hEsub π K i p := by
          calc -(2 * (k : ℝ) * (a₁ + a₂ + 1))
              ≤ ∑ _i : Fin k, -(2 * (a₁ + a₂ + 0.02)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith
            _ ≤ ∑ i : Fin k, lossTop2 hEsub π K i p :=
                Finset.sum_le_sum fun i _ => lossTop2_ge_uncond hW₁ hW₂ hEne hEsub hk1 π hK2
                  hW₁_le hW₂_le i p
        calc -(2 * (k : ℝ) * (a₁ + a₂ + 1)) * ν p =
            ν p * -(2 * (k : ℝ) * (a₁ + a₂ + 1)) := by ring
          _ ≤ ν p * ∑ i : Fin k, lossTop2 hEsub π K i p :=
              mul_le_mul_of_nonneg_left hli (hν_nn p)
      have hneg_tiny : (2 * (k : ℝ) * (a₁ + a₂ + 1)) *
          (∑ p ∈ Finset.univ \ G_top, ν p) ≤ 0.001 := by
        calc (2 * (k : ℝ) * (a₁ + a₂ + 1)) * (∑ p ∈ Finset.univ \ G_top, ν p)
            ≤ (2 * (k : ℝ) * (a₁ + a₂ + 1)) *
              (1000 * (2 * (k : ℝ) * (a₁ + a₂ + 1) + 1))⁻¹ :=
              mul_le_mul_of_nonneg_left hbad_mass (by positivity)
          _ ≤ (2 * (k : ℝ) * (a₁ + a₂ + 1) + 1) *
              (1000 * (2 * (k : ℝ) * (a₁ + a₂ + 1) + 1))⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 0.001 := by
              have hpos : 0 < 2 * (k : ℝ) * (a₁ + a₂ + 1) + 1 := by positivity
              rw [mul_inv]; field_simp; norm_num
      have hG_le1 : ∑ p ∈ G_top, ν p ≤ 1 := by
        rw [← hν_sum]; exact Finset.sum_le_univ_sum_of_nonneg hν_nn
      calc ∑ p ∈ G_top, ν p * ((∑ i : Fin k, lossTop2 hEsub π K i p) + 0.001)
          = (∑ p ∈ G_top, ν p * ∑ i : Fin k, lossTop2 hEsub π K i p) + 0.001 * ∑ p ∈
            G_top, ν p := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm (0.001 : ℝ)]
        _ ≤ (1 / 20 + 0.001) + 0.001 * 1 := by linarith
        _ = 0.052 := by norm_num
    have hbad_loss : ∑ p ∈ G_top \ G_good, ν p ≤ 0.052 / 0.11 := by
      have hge : ∀ p ∈ G_top \ G_good, 0.11 * ν p ≤
          ν p * ((∑ i : Fin k, lossTop2 hEsub π K i p) + 0.001) := by
        intro p hp
        have hpG : p ∈ G_top := (Finset.mem_sdiff.mp hp).1
        have hnot : ¬ ∀ i : Fin k, lossTop2 hEsub π K i p < 0.11 := fun h =>
          (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpG, h⟩)
        push Not at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        have hsum_ge : 0.11 ≤ (∑ i : Fin k, lossTop2 hEsub π K i p) + 0.001 := by
          have hk_err : (k : ℝ) * err_loss = 0.001 := by
            dsimp only [err_loss]; field_simp; norm_num
          have hsh : (∑ i : Fin k, lossTop2 hEsub π K i p) + 0.001 =
              ∑ i : Fin k, (lossTop2 hEsub π K i p + err_loss) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, hk_err]
          rw [hsh]
          have hsingle :=
              Finset.single_le_sum (f := fun i : Fin k => lossTop2 hEsub π K i p + err_loss)
            (fun i _ => by linarith [herr_ge p hpG i]) (Finset.mem_univ i₀)
          have herr_nn : 0 ≤ err_loss := by dsimp only [err_loss]; positivity
          linarith
        nlinarith [hν_nn p]
      have hnn_all : ∀ p ∈ G_top, 0 ≤
          ν p * ((∑ i : Fin k, lossTop2 hEsub π K i p) + 0.001) := by
        intro p hp
        refine mul_nonneg (hν_nn p) ?_
        have hk_err : (k : ℝ) * err_loss = 0.001 := by dsimp only [err_loss]; field_simp; norm_num
        have hsh : (∑ i : Fin k, lossTop2 hEsub π K i p) + 0.001 =
            ∑ i : Fin k, (lossTop2 hEsub π K i p + err_loss) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hk_err]
        rw [hsh]
        exact Finset.sum_nonneg fun i _ => by linarith [herr_ge p hp i]
      have htop_mem : 0.11 * ∑ p ∈ G_top \ G_good, ν p ≤ 0.052 := by
        rw [Finset.mul_sum]
        calc ∑ p ∈ G_top \ G_good, 0.11 * ν p
            ≤ ∑ p ∈
              G_top \ G_good, ν p * ((∑ i : Fin k, lossTop2 hEsub π K i p) + 0.001) :=
              Finset.sum_le_sum hge
          _ ≤ ∑ p ∈ G_top, ν p * ((∑ i : Fin k, lossTop2 hEsub π K i p) + 0.001) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ => hnn_all p hp
          _ ≤ 0.052 := hsum_Gtop
      linarith
    have hbad_le_001 : ∑ p ∈ Finset.univ \ G_top, ν p ≤ 0.001 := by
      refine hbad_mass.trans ?_
      have hk_one : (1 : ℝ) ≤ 2 * (k : ℝ) * (a₁ + a₂ + 1) + 1 := by
        have hnn : (0 : ℝ) ≤ 2 * (k : ℝ) * (a₁ + a₂ + 1) := by positivity
        linarith
      rw [show (0.001 : ℝ) =
        (1000 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by positivity) (by norm_num)]
      linarith
    have hpart1 : (∑ p ∈ G_top, ν p) + ∑ p ∈ Finset.univ \ G_top, ν p = 1 := by
      rw [← hν_sum]; exact Finset.sum_add_sum_compl G_top ν
    have hpart2 : (∑ p ∈ G_good, ν p) + ∑ p ∈ G_top \ G_good, ν p =
        ∑ p ∈ G_top, ν p := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    linarith
  -- 5. Pigeonhole on `k = 2^(m₁ + m₂) + 1` clipped maximizers over `G_good`.
  have hpig_pt : ∀ p ∈ G_good, ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧
      clippedMaxTop2 hEsub π K false i₁ p = clippedMaxTop2 hEsub π K false i₂ p := by
    intro p hp
    have hpG : p ∈ G_top := (Finset.mem_filter.mp hp).1
    have hgp := (Finset.mem_filter.mp hpG).2.1
    have hdeg1 : θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ false).card : ℝ) ≤
        (deg2 E'' false (root2 hEsub π (fstValid hEsub π p).val) : ℝ) := by
      have hgp1 := hgp.1
      cases ht : p.val.1 with
      | leaf x => rw [ht] at hgp1; simpa [fstValid, goodDeg2, root2, ht] using hgp1
      | node _ _ _ => rw [ht] at hgp1; simpa [fstValid, goodDeg2, root2, ht] using hgp1.1
    have hdeg2 : θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ true).card : ℝ) ≤
        (deg2 E'' true (root2 hEsub π (sndValid hEsub π p).val) : ℝ) := by
      have hgp2 := hgp.2
      cases ht : p.val.2 with
      | leaf x => rw [ht] at hgp2; simpa [sndValid, goodDeg2, root2, ht] using hgp2
      | node _ _ _ => rw [ht] at hgp2; simpa [sndValid, goodDeg2, root2, ht] using hgp2.1
    have hm1 :=
        exactMaxTree2_card_le hW₁ hW₂ hEne hEsub hk1 π hK2 hθ_pos hW₁_le hW₂_le hθ_005
      false (fstValid hEsub π p) hdeg1
    have hm2 :=
        exactMaxTree2_card_le hW₁ hW₂ hEne hEsub hk1 π hK2 hθ_pos hW₁_le hW₂_le hθ_005
      true (sndValid hEsub π p) hdeg2
    simp only [Bool.false_eq_true, ↓reduceIte] at hm1
    simp only [↓reduceIte] at hm2
    let B₀ := embedLeaf2 false (exactMaxTree2 hEsub π K false l σ₁ (fstValid hEsub π p)) ∪
      embedLeaf2 true (exactMaxTree2 hEsub π K true l σ₂ (sndValid hEsub π p))
    have hB0_card : B₀.card ≤ leafLimit a₁ + leafLimit a₂ := by
      calc B₀.card ≤ (embedLeaf2 false _).card + (embedLeaf2 true _).card :=
          Finset.card_union_le _ _
        _ = (exactMaxTree2 hEsub π K false l σ₁ (fstValid hEsub π p)).card +
            (exactMaxTree2 hEsub π K true l σ₂ (sndValid hEsub π p)).card := by
            rw [card_embedLeaf2, card_embedLeaf2]
        _ ≤ leafLimit a₁ + leafLimit a₂ := Nat.add_le_add hm1 hm2
    have hlt_card : B₀.powerset.card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      calc 2 ^ B₀.card ≤ 2 ^ (leafLimit a₁ + leafLimit a₂) :=
          Nat.pow_le_pow_right (by decide) hB0_card
        _ < k := by dsimp only [k, tree2K]; omega
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        clippedMaxTop2 hEsub π K false i p ∈ B₀.powerset := fun i _ =>
      Finset.mem_powerset.mpr Finset.inter_subset_right
    obtain ⟨i₁, _, i₂, _, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
    exact ⟨i₁, i₂, hne, heq⟩
  let Idx := ((Finset.univ : Finset (Fin k × Fin k)).filter fun q => q.1 ≠ q.2) ×ˢ
    (Finset.univ : Finset (Finset (Leaf2 (l + 1))))
  let F_of (idx : (Fin k × Fin k) × Finset (Leaf2 (l + 1))) : Finset Ω :=
    G_good.filter fun p =>
      clippedMaxTop2 hEsub π K false idx.1.1 p = idx.2 ∧
      clippedMaxTop2 hEsub π K false idx.1.2 p = idx.2
  have hcov_G : G_good ⊆ Idx.biUnion F_of := by
    intro p hp
    obtain ⟨i₁, i₂, hne, heq⟩ := hpig_pt p hp
    refine Finset.mem_biUnion.mpr ⟨((i₁, i₂), clippedMaxTop2 hEsub π K false i₁ p),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hp, rfl, heq.symm⟩⟩
  have hIdx_card : Idx.card ≤ k ^ 2 * P_max := by
    have hcardIdx_le : Idx.card ≤ k * k * 2 ^ (2 ^ (l + 1)) := by
      dsimp only [Idx]
      rw [Finset.card_product]
      refine Nat.mul_le_mul ((Finset.card_filter_le _ _).trans ?_) ?_
      · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      · rw [Finset.card_univ, Fintype.card_finset, card_leaf2]
    have hpowL : 2 ^ (l + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    have hPl : 2 ^ (2 ^ (l + 1)) ≤ P_max := Nat.pow_le_pow_right (by decide) hpowL
    calc Idx.card ≤ k * k * 2 ^ (2 ^ (l + 1)) := hcardIdx_le
      _ = k ^ 2 * 2 ^ (2 ^ (l + 1)) := by ring
      _ ≤ k ^ 2 * P_max := Nat.mul_le_mul_left _ hPl
  let ρ_ev : ℝ := (2 * (k ^ 2 * P_max : ℕ) : ℝ)⁻¹
  have hρ_ev_pos : 0 < ρ_ev := by
    dsimp only [ρ_ev, P_max]
    have hp : 0 < 2 ^ (2 ^ L) := Nat.pos_of_ne_zero (by positivity)
    have hk2p : 0 < k ^ 2 := by positivity
    have : (0 : ℝ) < (2 * (k ^ 2 * 2 ^ (2 ^ L) : ℕ) : ℝ) := by
      exact_mod_cast (by positivity : 0 < 2 * (k ^ 2 * 2 ^ (2 ^ L)))
    exact inv_pos.mpr this
  have hex_F : ∃ idx ∈ Idx, ρ_ev ≤ ∑ p ∈ F_of idx, ν p := by
    by_contra hall; push Not at hall
    have hlt : ∑ p ∈ G_good, ν p < 1 / 2 := by
      have hne_Idx : Idx.Nonempty := by
        have hGne : G_good.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hGgood_mass
          linarith
        obtain ⟨p, hp⟩ := hGne
        obtain ⟨idx, hidx, _⟩ := Finset.mem_biUnion.mp (hcov_G hp)
        exact ⟨idx, hidx⟩
      calc ∑ p ∈ G_good, ν p
          ≤ ∑ p ∈ Idx.biUnion F_of, ν p :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov_G fun _ _ _ => hν_nn _
        _ ≤ ∑ idx ∈ Idx, ∑ p ∈ F_of idx, ν p := sum_biUnion_le_nonneg hν_nn
        _ < ∑ _idx ∈ Idx, ρ_ev := Finset.sum_lt_sum_of_nonempty hne_Idx fun idx hidx =>
            hall idx hidx
        _ = (Idx.card : ℝ) * ρ_ev := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k ^ 2 * P_max : ℕ) : ℝ) * ρ_ev :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hIdx_card) hρ_ev_pos.le
        _ = 1 / 2 := by
            dsimp only [ρ_ev]
            have hne : ((k ^ 2 * P_max : ℕ) : ℝ) ≠ 0 := by
              have hp : 0 < P_max := Nat.pos_of_ne_zero (by dsimp only [P_max]; positivity)
              exact_mod_cast (by positivity : k ^ 2 * P_max ≠ 0)
            field_simp
    linarith
  obtain ⟨⟨⟨i₁, i₂⟩, S⟩, hidx_mem, hF_mass⟩ := hex_F
  have hi_ne : i₁ ≠ i₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hidx_mem).1).2
  let F := F_of ((i₁, i₂), S)
  -- 6. Apply `resample_two_alphabet_witness` and contradict `hπsep` via `hD_cap`.
  obtain ⟨e, n₁p, n₂p, n₁m, n₂m, hslots, hwit⟩ :=
    resample_two_alphabet_witness hW₁ hW₂ hEne hEsub hk1 π hπerr hlL hK2 hθ_pos hθ_le1
      hρ_ge (le_refl θ) hsmall hneg_fac i₁ i₂ S F
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => hη_ge p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (Finset.mem_filter.mp hp).2.1)
      (fun p hp => (Finset.mem_filter.mp hp).2.2)
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 i₁)
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 i₂)
      hρ_ev_pos hF_mass
  have hC0_eq : (8 / ρ_ev) ^ 3 = tree2C0 a₁ a₂ := by
    dsimp only [ρ_ev, tree2C0, k, L, P_max]
    rw [div_inv_eq_mul]; push_cast; ring
  rw [hC0_eq] at hwit
  have hz_mem : (π i₁ e).val.1 - (π i₂ e).val.1 ∈ W₁ - W₁ :=
    Finset.sub_mem_sub (Finset.mem_product.mp (hEsub (π i₁ e).prop)).1
      (Finset.mem_product.mp (hEsub (π i₂ e).prop)).1
  have hinD : (π i₁ e).val.1 - (π i₂ e).val.1 ∈ ballOn F_D r_D :=
    hD_cap n₁p n₂p n₁m n₂m hslots _ hz_mem hwit
  exact hπsep i₁ i₂ hi_ne e hinD

/-- The stationary binary tree contradiction. -/
theorem two_ary_stationary_contradiction (a₁ a₂ : ℝ) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤
    a₂) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {W₁ W₂ F₀ F_D : Finset G} {r₀ r_D K : ℕ} {E'' : Finset (G × G)},
        K₀ ≤ K → W₁.Nonempty → W₂.Nonempty → E''.Nonempty →
          E'' ⊆ W₁ ×ˢ W₂ →
        (W₁.card : ℝ) ≤ (K : ℝ) ^ (a₁ + 0.01) →
        (W₂.card : ℝ) ≤ (K : ℝ) ^ (a₂ + 0.01) →
        (K : ℝ) ^ (-tree2Eps a₁ a₂) ≤
          (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)) →
        (∀ n₁p n₂p n₁m n₂m : ℕ, n₁p + n₂p + n₁m + n₂m ≤
          4 * 2 ^ tree2Height a₁ a₂ →
          ∀ z ∈ W₁ - W₁,
            HasTwoAlphabetWitness W₁ W₂ K (ballOn F₀ (4 * 2 ^ tree2Height a₁ a₂ * r₀))
              (tree2C0 a₁ a₂) n₁p n₂p n₁m n₂m z → z ∈ ballOn F_D r_D) →
        ∀ (π : Fin (tree2K a₁ a₂) → Equiv.Perm ↥E''),
          (∀ (i : Fin (tree2K a₁ a₂)) (e : ↥E''),
            (e.val.1 + e.val.2) - ((π i e).val.1 + (π i e).val.2) ∈ ballOn F₀ r₀) →
          (∀ i j : Fin (tree2K a₁ a₂), i ≠ j → ∀ e : ↥E'',
            (π i e).val.1 - (π j e).val.1 ∉ ballOn F_D r_D) →
          False := by
  let k := tree2K a₁ a₂
  let L := tree2Height a₁ a₂
  let ε := tree2Eps a₁ a₂
  let δ : ℝ := (1 : ℝ) / (10 ^ 5 * (k : ℝ))
  let P_max : ℕ := 2 ^ (2 ^ L)
  have hk2 : 2 ≤ k := tree2K_ge_two a₁ a₂
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1 : 1 ≤ L := tree2Height_pos ha₁ ha₂
  have hε_pos : 0 < ε := tree2Eps_pos a₁ a₂
  have hδ_pos : 0 < δ := by positivity
  let C_θ : ℝ := ((2 * 2 ^ L + 2 * k + 4 * P_max * 2 ^ L : ℕ) : ℝ)
  let C_δ : ℝ := ((P_max + 6 * k ^ 2 * P_max ^ 3 : ℕ) : ℝ)
  let lossBound : ℝ := (C_θ + C_δ + 1) * (1000 * (2 * (k : ℝ) * (a₁ + a₂ + 1) + 1))
  let thresh : ℝ := max (10 ^ 5 * (k : ℝ)) (ε⁻¹ * (Real.log lossBound + 1))
  let K₀ : ℕ := max 2 (Nat.ceil (Real.exp thresh) + 1)
  refine ⟨K₀, le_max_left _ _, ?_⟩
  intro G _ _ W₁ W₂ F₀ F_D r₀ r_D K E'' hK_ge hW₁ hW₂ hEne hEsub hW₁_le hW₂_le
    hρ_ge hD_cap
    π hπerr hπsep
  classical
  have hK2 : 2 ≤ K := (le_max_left _ _).trans hK_ge
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hlogK_ge : thresh ≤ Real.log (K : ℝ) := by
    have hexp_le : Real.exp thresh ≤ (K : ℝ) := by
      have hceil : Real.exp thresh ≤ (Nat.ceil (Real.exp thresh) : ℝ) := Nat.le_ceil _
      have hK_g : Nat.ceil (Real.exp thresh) + 1 ≤ K := (le_max_right _ _).trans hK_ge
      have hK_R : (Nat.ceil (Real.exp thresh) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hK_g
      linarith
    have hlog := Real.log_le_log (Real.exp_pos thresh) hexp_le
    rwa [Real.log_exp] at hlog
  -- 1. Select low-loss height `l < L` and subtree shapes `(σ₁, σ₂)`.
  obtain ⟨l, hlL, σ₁, σ₂, havg_le⟩ :=
    exists_good_level_shape2 hW₁ hW₂ hEne hEsub ha₁ ha₂ π hK2 hW₁_le hW₂_le
  let Ω := ↥(ValidPair2 hEsub π l σ₁ σ₂)
  let ν := nuTop hEsub π l σ₁ σ₂
  -- 2. Parameter bounds at `θ = K^(-ε)`.
  let θ : ℝ := (K : ℝ) ^ (-ε)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hKpos _
  have hθ_le1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hKge1 (by linarith)
  have hε_le_δ : ε ≤ δ := by
    dsimp only [ε, δ, tree2Eps, k, L]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have htree2Heigh_one : (1 : ℝ) ≤ ((2 ^ tree2Height a₁ a₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 (2 ^ tree2Height a₁ a₂)
    nlinarith
  have hε_le_005 : ε ≤ 0.005 := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hδ_le : δ ≤ 0.005 := by
      dsimp only [δ]; rw [div_le_iff₀ (by positivity)]; nlinarith
    exact hε_le_δ.trans hδ_le
  have hθ_005 : (K : ℝ) ^ (-(0.005 : ℝ)) ≤ θ :=
    Real.rpow_le_rpow_of_exponent_le hKge1 (by linarith)
  have hlog2_le : Real.log 2 / Real.log (K : ℝ) ≤ δ := by
    have hk_le : 10 ^ 5 * (k : ℝ) ≤ Real.log (K : ℝ) := (le_max_left _ _).trans hlogK_ge
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h := Real.log_le_log (by norm_num) this
      rwa [Real.log_exp] at h
    dsimp only [δ]
    rw [div_le_div_iff₀ hlogK (by positivity)]
    nlinarith
  let ρ : ℝ := (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos hKpos _) hρ_ge
  let η : ℝ := 8 * δ
  have hpowL : 2 ^ (l + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
  have h3pow_nat : 3 * 2 ^ (l + 1) - 2 ≤ 3 * (2 ^ L + 1) :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 3 (hpowL.trans (Nat.le_succ _)))
  have h3pow : ((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) * (2 * ε) ≤ 6 * δ := by
    have hR : ((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) ≤ 3 * ((2 ^ L + 1 : ℕ) : ℝ) := by
      exact_mod_cast h3pow_nat
    dsimp only [ε, δ, tree2Eps, k, L] at hR ⊢
    have hne : ((2 ^ tree2Height a₁ a₂ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc ((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) *
          (2 * (1 /
            (10 ^ 5 * (tree2K a₁ a₂ : ℝ) * ((2 ^ tree2Height a₁ a₂ + 1 : ℕ) : ℝ))))
        ≤ (3 * ((2 ^ tree2Height a₁ a₂ + 1 : ℕ) : ℝ)) * _ :=
          mul_le_mul_of_nonneg_right hR (by positivity)
      _ = 6 * (1 / (10 ^ 5 * (tree2K a₁ a₂ : ℝ))) := by field_simp; ring
  have hη_ge : ∀ p ∈ goodTop2 hEsub π l σ₁ σ₂ K θ δ, ∀ J : Finset (Leaf2 (l + 1)),
      leafRefLog W₁ W₂ K J - η ≤ hK K ν (leafPair2 J) p ∧
      hK K ν (leafPair2 J) p ≤ leafRefLog W₁ W₂ K J + η := by
    intro p hp J
    have hub := (Finset.mem_filter.mp hp).2.2.2.1 J |>.1
    have hlb := hK_leafPair2_ge_on_goodTop2 hW₁ hW₂ hEne hEsub hk1 π hK2 hθ_pos hθ_le1 p hp J
    have hlog_inv : Real.log ((ρ * θ)⁻¹) ≤ 2 * ε * Real.log (K : ℝ) := by
      have hprod : (K : ℝ) ^ (-(2 * ε)) ≤ ρ * θ := by
        have h := mul_le_mul hρ_ge (le_refl θ) hθ_pos.le hρ_pos.le
        dsimp only [θ] at h
        rw [← Real.rpow_add hKpos, show -ε + -ε = -(2 * ε) by ring] at h
        exact h
      have hinv : (ρ * θ)⁻¹ ≤ (K : ℝ) ^ (2 * ε) := by
        have hexp_le :=
            (inv_le_inv₀ (mul_pos hρ_pos hθ_pos) (Real.rpow_pos_of_pos hKpos _)).mpr hprod
        rwa [← Real.rpow_neg hKpos.le, neg_neg] at hexp_le
      have hlog := Real.log_le_log (inv_pos.mpr (mul_pos hρ_pos hθ_pos)) hinv
      rwa [Real.log_rpow hKpos] at hlog
    have hdiv_le : (Real.log 2 + ((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) * Real.log ((ρ * θ)⁻¹)) /
        Real.log (K : ℝ) ≤ 7 * δ := by
      rw [add_div]
      have hlog : ((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) * Real.log ((ρ * θ)⁻¹) /
          Real.log (K : ℝ) ≤ 6 * δ := by
        rw [div_le_iff₀ hlogK]
        calc ((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) * Real.log ((ρ * θ)⁻¹)
            ≤ ((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) * (2 * ε * Real.log (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_inv (Nat.cast_nonneg _)
          _ = (((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) * (2 * ε)) * Real.log (K : ℝ) := by ring
          _ ≤ 6 * δ * Real.log (K : ℝ) := mul_le_mul_of_nonneg_right h3pow hlogK.le
      linarith
    dsimp only [η]
    exact ⟨by linarith, by linarith⟩
  have hsmall : 20 * η + 6 * δ + 4 * ε ≤ 0.01 := by
    have hη_le : 20 * η + 6 * δ + 4 * ε ≤ 170 * δ := by dsimp only [η]; linarith
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hδ_le' : 170 * δ ≤ 0.01 := by
      dsimp only [δ]; rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hneg_fac : θ⁻¹ * (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) ≤ (K : ℝ) ^ (0.01 : ℝ) :=
      by
    have hθ_inv : θ⁻¹ = (K : ℝ) ^ ε := by
      dsimp only [θ]; rw [← Real.rpow_neg hKpos.le, neg_neg]
    have hprod_inv : (ρ * θ)⁻¹ ≤ (K : ℝ) ^ (2 * ε) := by
      have hK_le : (K : ℝ) ^ (-(2 * ε)) ≤ ρ * θ := by
        have h := mul_le_mul hρ_ge (le_refl θ) hθ_pos.le hρ_pos.le
        dsimp only [θ] at h
        rw [← Real.rpow_add hKpos, show -ε + -ε = -(2 * ε) by ring] at h
        exact h
      have hpow := (inv_le_inv₀ (mul_pos hρ_pos hθ_pos) (Real.rpow_pos_of_pos
        hKpos _)).mpr hK_le
      rwa [← Real.rpow_neg hKpos.le, neg_neg] at hpow
    have hpow_le : (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) ≤
        (K : ℝ) ^ (((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) * (2 * ε)) := by
      calc (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2)
          ≤ ((K : ℝ) ^ (2 * ε)) ^ (3 * 2 ^ (l + 1) - 2) :=
            pow_le_pow_left₀ (by positivity) hprod_inv _
        _ = (K : ℝ) ^ (2 * ε * ((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hKpos.le]
        _ = _ := by ring_nf
    calc θ⁻¹ * (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2)
        ≤ (K : ℝ) ^ ε * (K : ℝ) ^ (((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) * (2 * ε)) := by
          rw [hθ_inv]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (K : ℝ) ^ (ε + ((3 * 2 ^ (l + 1) - 2 : ℕ) : ℝ) * (2 * ε)) :=
          (Real.rpow_add hKpos _ _).symm
      _ ≤ (K : ℝ) ^ (0.01 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hKge1 ?_
          have hε_le : ε + 6 * δ ≤ 7 * δ := by linarith
          have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have h7d : 7 * δ ≤ 0.01 := by
            dsimp only [δ]; rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
          linarith
  -- 3. Complement mass of `goodTop2` is tiny (`≤ (1000 * (2 * k * (a₁ + a₂ + 1) + 1))⁻¹`).
  let G_top := goodTop2 hEsub π l σ₁ σ₂ K θ δ
  have hbad_mass : ∑ p ∈ Finset.univ \ G_top, ν p ≤
      (1000 * (2 * (k : ℝ) * (a₁ + a₂ + 1) + 1))⁻¹ := by
    have hcomp :=
        goodTop2_compl_mass_le hW₁ hW₂ hEne hEsub hk1 π l σ₁ σ₂ hK2 hθ_pos.le hδ_pos
    have hPl : 2 ^ (2 ^ (l + 1)) ≤ P_max := Nat.pow_le_pow_right (by decide) hpowL
    have hC1 :
        ((2 * (2 ^ (l + 1) - 1) + 2 * k +
        4 * 2 ^ (2 ^ (l + 1)) * (2 ^ (l + 1) - 1) : ℕ) : ℝ) ≤ C_θ := by
      have hl_le : 2 ^ (l + 1) - 1 ≤ 2 ^ L := (Nat.sub_le _ _).trans hpowL
      have hl_le' : 4 * 2 ^ (2 ^ (l + 1)) * (2 ^ (l + 1) - 1) ≤ 4 * P_max * 2 ^ L :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hPl) hl_le
      have hnat : 2 * (2 ^ (l + 1) - 1) + 2 * k + 4 * 2 ^ (2 ^ (l + 1)) * (2 ^ (l + 1) - 1) ≤
          2 * 2 ^ L + 2 * k + 4 * P_max * 2 ^ L :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hl_le) le_rfl) hl_le'
      dsimp only [C_θ]; exact_mod_cast hnat
    have hC2 : ((2 ^ (2 ^ (l + 1)) + 6 * k ^ 2 * (2 ^ (2 ^ (l + 1))) ^ 3 : ℕ) : ℝ) ≤ C_δ :=
        by
      have hnat : 2 ^ (2 ^ (l + 1)) + 6 * k ^ 2 * (2 ^ (2 ^ (l + 1))) ^ 3 ≤
          P_max + 6 * k ^ 2 * P_max ^ 3 :=
        Nat.add_le_add hPl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPl 3))
      dsimp only [C_δ]; exact_mod_cast hnat
    have hexp_le_θ : Real.exp (-(δ * Real.log (K : ℝ))) ≤ θ := by
      dsimp only [θ]; rw [Real.rpow_def_of_pos hKpos]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hθ_tiny : (C_θ + C_δ) * θ ≤ (1000 * (2 * (k : ℝ) * (a₁ + a₂ + 1) + 1))⁻¹ :=
        by
      have hM_pos : 0 < lossBound := by dsimp only [lossBound]; positivity
      have hlog_ge2 : ε⁻¹ * (Real.log lossBound + 1) ≤ Real.log (K : ℝ) :=
          (le_max_right _ _).trans hlogK_ge
      have hM_le : lossBound ≤ (K : ℝ) ^ ε := by
        rw [Real.rpow_def_of_pos hKpos]
        calc lossBound = Real.exp (Real.log lossBound) := (Real.exp_log hM_pos).symm
          _ ≤ Real.exp (Real.log (K : ℝ) * ε) := by
              refine Real.exp_le_exp.mpr ?_
              have hlog' := mul_le_mul_of_nonneg_left hlog_ge2 hε_pos.le
              rw [← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul] at hlog'
              linarith
      have hinv : θ ≤ lossBound⁻¹ := by
        dsimp only [θ]; rw [Real.rpow_neg hKpos.le]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos hKpos _) hM_pos).mpr hM_le
      calc (C_θ + C_δ) * θ ≤ (C_θ + C_δ) * lossBound⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ (C_θ + C_δ + 1) * lossBound⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hM_pos.le)
        _ = (1000 * (2 * (k : ℝ) * (a₁ + a₂ + 1) + 1))⁻¹ := by
            dsimp only [lossBound]
            have hne1 : C_θ + C_δ + 1 ≠ 0 := by positivity
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hne1, one_mul]
    calc ∑ p ∈ Finset.univ \ G_top, ν p
        ≤ C_θ * θ + C_δ * θ := by
          refine hcomp.trans (add_le_add
            (mul_le_mul_of_nonneg_right hC1 hθ_pos.le)
            (mul_le_mul hC2 hexp_le_θ (Real.exp_pos _).le (by positivity)))
      _ = (C_θ + C_δ) * θ := by ring
      _ ≤ _ := hθ_tiny
  exact binary_pigeonhole_contradiction ha₁ ha₂ hW₁ hW₂ hEne hEsub
    hK2 hW₁_le hW₂_le hρ_ge
    hD_cap
    π hπerr hπsep hlL σ₁ σ₂ havg_le hθ_pos hθ_le1 hθ_005 hε_le_δ hη_ge hsmall
      hneg_fac hbad_mass

end Telescoping

end TripleSums
