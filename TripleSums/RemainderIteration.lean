/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Balls

/-!
We iterate rank-one contraction until the remaining representatives are few enough
for single-letter absorption. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Filter Finset Real
open scoped Pointwise

/-! ### Elementary real inequalities for the iteration budget -/

section

private lemma pow_div_fac_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hterm : x ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
  exact hterm.trans hsum

private lemma rpow_fifth_identities {L : ℝ} (hL : 1 ≤ L) :
    let u := L ^ ((1 : ℝ) / 5)
    1 ≤ u ∧ u ^ 5 = L ∧ u ^ 3 = L ^ ((3 : ℝ) / 5) := by
  dsimp only
  have hL0 : 0 ≤ L := by linarith
  refine ⟨Real.one_le_rpow hL (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num

/-- Iterating the one-step estimate leaves at most `s ^ 1.0005` uncovered representatives. -/
lemma iterate_rank_one_contraction
    {H : Type*} [AddCommGroup H] [DecidableEq H]
    {A : Finset H} {s s0 : ℝ} (hs : 1 ≤ s) (hs0 : 1 ≤ s0) (hlogs : 1 ≤ Real.log s)
    (ht_exp : 2 * (10 : ℝ) ^ 7 * (Real.log s) ^ 5 + 1 ≤ Real.exp (0.1 * s0))
    (hstep : ∀ (R V F : Finset H) (r : ℕ),
      1 ≤ r → 0 ∈ V → A ⊆ R + ballOn F r →
      (V.card : ℝ) ≤ s * Real.exp (25 * s0) →
      (F.card : ℝ) ≤ s * Real.exp (-15 * s0) →
      Real.log (r : ℝ) ≤ Real.exp (3.5 * s0) →
      s ^ (1.0005 : ℝ) < ((R \ (V + V + ballOn F r)).card : ℝ) →
      ∃ (R' V_add F' : Finset H) (r' : ℕ),
        1 ≤ r' ∧ F ⊆ F' ∧ r ≤ r' ∧ A ⊆ R' + ballOn F' r' ∧
        (V_add.card : ℝ) ≤ s * Real.exp (23.5 * s0) ∧
        ((F' \ F).card : ℝ) ≤ s * Real.exp (-17 * s0) ∧
        Real.log (r' : ℝ) ≤ Real.log (r : ℝ) + Real.exp (3 * s0) ∧
        ((R' \ ((V ∪ V_add) + (V ∪ V_add) + ballOn F' r')).card : ℝ) ≤
          (1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)) *
            ((R \ (V + V + ballOn F r)).card : ℝ))
    {R₀ V₀ F₀ : Finset H} {r₀ : ℕ}
    (hr₀ : 1 ≤ r₀) (h0V₀ : 0 ∈ V₀)
    (hR₀A : R₀.card ≤ A.card) (hs_sq : (A.card : ℝ) = s ^ 2)
    (hcov₀ : A ⊆ R₀ + ballOn F₀ r₀)
    (hV₀ : (V₀.card : ℝ) ≤ s * Real.exp (21 * s0))
    (hF₀ : (F₀.card : ℝ) ≤ s * Real.exp (-16.5 * s0))
    (hlr₀ : Real.log (r₀ : ℝ) ≤ Real.exp (3.1 * s0)) :
    ∃ (R V F : Finset H) (r : ℕ),
      1 ≤ r ∧ 0 ∈ V ∧ A ⊆ R + ballOn F r ∧
      (V.card : ℝ) ≤ s * Real.exp (24 * s0) ∧
      (F.card : ℝ) ≤ s * Real.exp (-16 * s0) ∧
      Real.log (r : ℝ) ≤ Real.exp (3.2 * s0) ∧
      ((R \ (V + V + ballOn F r)).card : ℝ) ≤ s ^ (1.0005 : ℝ) := by
  let tMax : ℕ := Nat.ceil (2 * (10 : ℝ) ^ 7 * (Real.log s) ^ 5)
  let q : ℝ := 1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have hden : (1 : ℝ) ≤ 10 ^ 7 * (Real.log s) ^ 4 := by
      have hlogs_one : (1 : ℝ) ≤ (Real.log s) ^ 4 := one_le_pow₀ hlogs
      linarith only [hlogs_one]
    have hlogs_le : 1 / (10 ^ 7 * (Real.log s) ^ 4) ≤ 1 :=
      div_le_one_of_le₀ hden (by positivity)
    linarith only [hlogs_le]
  have htMax_le : (tMax : ℝ) ≤ Real.exp (0.1 * s0) := by
    have htMax_lt : (tMax : ℝ) < 2 * (10 : ℝ) ^ 7 * (Real.log s) ^ 5 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith only [htMax_lt, ht_exp]
  have htMax_ge : 2 * (10 : ℝ) ^ 7 * (Real.log s) ^ 5 ≤ (tMax : ℝ) := Nat.le_ceil _
  have hstep_n : ∀ n : ℕ, n ≤ tMax →
      ∃ (R V F : Finset H) (r : ℕ),
        1 ≤ r ∧ 0 ∈ V ∧ A ⊆ R + ballOn F r ∧
        (V.card : ℝ) ≤ s * Real.exp (21 * s0) + (n : ℝ) * (s * Real.exp (23.5 * s0)) ∧
        (F.card : ℝ) ≤ s * Real.exp (-16.5 * s0) + (n : ℝ) * (s * Real.exp (-17 * s0)) ∧
        Real.log (r : ℝ) ≤ Real.exp (3.1 * s0) + (n : ℝ) * Real.exp (3 * s0) ∧
        (((R \ (V + V + ballOn F r)).card : ℝ) ≤ s ^ (1.0005 : ℝ) ∨
          ((R \ (V + V + ballOn F r)).card : ℝ) ≤ q ^ n * s ^ 2) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨R₀, V₀, F₀, r₀, hr₀, h0V₀,
        hcov₀, by simpa using hV₀, by simpa using hF₀,
        by simpa using hlr₀, Or.inr ?_⟩
      simp only [pow_zero, one_mul]
      have hcardR₀_le : (R₀ \ (V₀ + V₀ + ballOn F₀ r₀)).card ≤ R₀.card :=
        Finset.card_le_card Finset.sdiff_subset
      have hcardR₀_le' : ((R₀ \ (V₀ + V₀ + ballOn F₀ r₀)).card : ℝ) ≤
        (A.card : ℝ) := by
        exact_mod_cast hcardR₀_le.trans hR₀A
      linarith [hs_sq]
    | succ k ih =>
      intro hk_le
      obtain ⟨R, V, F, r, hr, h0V, hcov, hVc, hFc, hlr, hrem⟩ := ih (Nat.le_of_succ_le hk_le)
      have hkR : (k : ℝ) ≤ Real.exp (0.1 * s0) :=
        (by exact_mod_cast Nat.le_of_succ_le hk_le : (k : ℝ) ≤ (tMax : ℝ)).trans htMax_le
      by_cases hdone : ((R \ (V + V + ballOn F r)).card : ℝ) ≤ s ^ (1.0005 : ℝ)
      · refine ⟨R, V, F, r, hr, h0V, hcov, ?_, ?_, ?_, Or.inl hdone⟩
        · push_cast; nlinarith only [hVc, hs, Real.exp_pos (23.5 * s0)]
        · push_cast; nlinarith only [hFc, hs, Real.exp_pos (-17 * s0)]
        · push_cast; linarith only [hlr, Real.exp_pos (3 * s0)]
      · push Not at hdone
        have hrem_q : ((R \ (V + V + ballOn F r)).card : ℝ) ≤ q ^ k * s ^ 2 := by
          rcases hrem with hlogs_one | hlogs_le
          · linarith only [hlogs_one, hdone]
          · exact hlogs_le
        have hV25 : (V.card : ℝ) ≤ s * Real.exp (25 * s0) := by
          have hexps0_le'' : Real.exp (21 * s0) ≤ Real.exp (24 * s0) :=
            Real.exp_le_exp.mpr (by linarith only [hs0])
          have hk_le' : (k : ℝ) * Real.exp (23.5 * s0) ≤ Real.exp (23.6 * s0) := by
            calc (k : ℝ) * Real.exp (23.5 * s0)
                ≤ Real.exp (0.1 * s0) * Real.exp (23.5 * s0) :=
                  mul_le_mul_of_nonneg_right hkR (Real.exp_pos _).le
              _ = Real.exp (23.6 * s0) := by rw [← Real.exp_add]; ring_nf
          have hexps0_le' : Real.exp (23.6 * s0) ≤ Real.exp (24 * s0) :=
            Real.exp_le_exp.mpr (by linarith only [hs0])
          have h2e : (2 : ℝ) ≤ Real.exp (1 * s0) := by
            have := Real.add_one_le_exp (1 * s0); linarith only [this, hs0]
          have hexps0_le : 2 * Real.exp (24 * s0) ≤ Real.exp (25 * s0) := by
            calc 2 * Real.exp (24 * s0)
                ≤ Real.exp (1 * s0) * Real.exp (24 * s0) :=
                  mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
              _ = Real.exp (25 * s0) := by rw [← Real.exp_add]; ring_nf
          have hsum : Real.exp (21 * s0) + (k : ℝ) * Real.exp (23.5 * s0) ≤
              Real.exp (25 * s0) := by linarith only [hexps0_le'', hk_le', hexps0_le', hexps0_le]
          have hs0' : (0 : ℝ) ≤ s := by linarith only [hs]
          calc (V.card : ℝ)
              ≤ s * Real.exp (21 * s0) + (k : ℝ) * (s * Real.exp (23.5 * s0)) := hVc
            _ = s * (Real.exp (21 * s0) + (k : ℝ) * Real.exp (23.5 * s0)) := by ring
            _ ≤ s * Real.exp (25 * s0) := mul_le_mul_of_nonneg_left hsum hs0'
        have hF15 : (F.card : ℝ) ≤ s * Real.exp (-15 * s0) := by
          have hexps0_le'' : Real.exp (-16.5 * s0) ≤ Real.exp (-16 * s0) :=
            Real.exp_le_exp.mpr (by linarith only [hs0])
          have hk_le' : (k : ℝ) * Real.exp (-17 * s0) ≤ Real.exp (-16.9 * s0) := by
            calc (k : ℝ) * Real.exp (-17 * s0)
                ≤ Real.exp (0.1 * s0) * Real.exp (-17 * s0) :=
                  mul_le_mul_of_nonneg_right hkR (Real.exp_pos _).le
              _ = Real.exp (-16.9 * s0) := by rw [← Real.exp_add]; ring_nf
          have hexps0_le' : Real.exp (-16.9 * s0) ≤ Real.exp (-16 * s0) :=
            Real.exp_le_exp.mpr (by linarith only [hs0])
          have h2e : (2 : ℝ) ≤ Real.exp (1 * s0) := by
            have := Real.add_one_le_exp (1 * s0); linarith only [this, hs0]
          have hexps0_le : 2 * Real.exp (-16 * s0) ≤ Real.exp (-15 * s0) := by
            calc 2 * Real.exp (-16 * s0)
                ≤ Real.exp (1 * s0) * Real.exp (-16 * s0) :=
                  mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
              _ = Real.exp (-15 * s0) := by rw [← Real.exp_add]; ring_nf
          have hsum : Real.exp (-16.5 * s0) + (k : ℝ) * Real.exp (-17 * s0) ≤
              Real.exp (-15 * s0) := by linarith only [hexps0_le'', hk_le', hexps0_le', hexps0_le]
          have hs0' : (0 : ℝ) ≤ s := by linarith only [hs]
          calc (F.card : ℝ)
              ≤ s * Real.exp (-16.5 * s0) + (k : ℝ) * (s * Real.exp (-17 * s0)) := hFc
            _ = s * (Real.exp (-16.5 * s0) + (k : ℝ) * Real.exp (-17 * s0)) := by ring
            _ ≤ s * Real.exp (-15 * s0) := mul_le_mul_of_nonneg_left hsum hs0'
        have hlr35 : Real.log (r : ℝ) ≤ Real.exp (3.5 * s0) := by
          have hexps0_le'' : Real.exp (3.1 * s0) ≤ Real.exp (3.2 * s0) :=
            Real.exp_le_exp.mpr (by linarith only [hs0])
          have hk_le' : (k : ℝ) * Real.exp (3 * s0) ≤ Real.exp (3.1 * s0) := by
            calc (k : ℝ) * Real.exp (3 * s0)
                ≤ Real.exp (0.1 * s0) * Real.exp (3 * s0) :=
                  mul_le_mul_of_nonneg_right hkR (Real.exp_pos _).le
              _ = Real.exp (3.1 * s0) := by rw [← Real.exp_add]; ring_nf
          have h2e : (2 : ℝ) ≤ Real.exp (0.3 * s0) := by
            have hLogPow : (1 : ℝ) ≤ (Real.log s) ^ 5 := one_le_pow₀ hlogs
            have hExpLower : (2 : ℝ) ≤ Real.exp (0.1 * s0) := by linarith only [ht_exp, hLogPow]
            exact hExpLower.trans (Real.exp_le_exp.mpr (by linarith only [hs0]))
          have hexps0_le' : 2 * Real.exp (3.2 * s0) ≤ Real.exp (3.5 * s0) := by
            calc 2 * Real.exp (3.2 * s0)
                ≤ Real.exp (0.3 * s0) * Real.exp (3.2 * s0) :=
                  mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
              _ = Real.exp (3.5 * s0) := by rw [← Real.exp_add]; ring_nf
          linarith only [hlr, hexps0_le'', hk_le', hexps0_le']
        obtain ⟨R', V_add, F', r', hr', hFF', _, hcov', hVadd, hFdiff, hlr', hrem'⟩ :=
          hstep R V F r hr h0V hcov hV25 hF15 hlr35 hdone
        refine ⟨R', V ∪ V_add, F', r', hr', Finset.mem_union_left _ h0V, hcov', ?_, ?_, ?_,
          Or.inr ?_⟩
        · have hu : ((V ∪ V_add).card : ℝ) ≤ (V.card : ℝ) + (V_add.card : ℝ) := by
            exact_mod_cast Finset.card_union_le V V_add
          push_cast; linarith only [hu, hVc, hVadd]
        · have hfu : (F'.card : ℝ) ≤ (F.card : ℝ) + ((F' \ F).card : ℝ) := by
            have hF_sub : F' ⊆ F ∪ (F' \ F) := fun x hx => by
              by_cases hxF : x ∈ F
              · exact Finset.mem_union_left _ hxF
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxF⟩)
            exact_mod_cast (Finset.card_le_card hF_sub).trans (Finset.card_union_le F (F' \ F))
          push_cast; linarith only [hfu, hFc, hFdiff]
        · push_cast; linarith only [hlr', hlr]
        · calc ((R' \ ((V ∪ V_add) + (V ∪ V_add) + ballOn F' r')).card : ℝ)
              ≤ q * ((R \ (V + V + ballOn F r)).card : ℝ) := hrem'
            _ ≤ q * (q ^ k * s ^ 2) := mul_le_mul_of_nonneg_left hrem_q hq_nn
            _ = q ^ (k + 1) * s ^ 2 := by rw [pow_succ']; ring
  obtain ⟨R, V, F, r, hr, h0V, hcov, hVc, hFc, hlr, hrem⟩ := hstep_n tMax le_rfl
  have h2_le_01 : (2 : ℝ) ≤ Real.exp (0.1 * s0) := by
    have hlogs_one : (1 : ℝ) ≤ (Real.log s) ^ 5 := one_le_pow₀ hlogs
    linarith only [ht_exp, hlogs_one]
  have hs0' : (0 : ℝ) ≤ s := by linarith only [hs]
  have hV_fin : (V.card : ℝ) ≤ s * Real.exp (24 * s0) := by
    have hexps0_le'' : Real.exp (21 * s0) ≤ Real.exp (23.6 * s0) :=
      Real.exp_le_exp.mpr (by linarith only [hs0])
    have htMax_le' : (tMax : ℝ) * Real.exp (23.5 * s0) ≤ Real.exp (23.6 * s0) := by
      calc (tMax : ℝ) * Real.exp (23.5 * s0)
          ≤ Real.exp (0.1 * s0) * Real.exp (23.5 * s0) :=
            mul_le_mul_of_nonneg_right htMax_le (Real.exp_pos _).le
        _ = Real.exp (23.6 * s0) := by rw [← Real.exp_add]; ring_nf
    have hexps0_le' : 2 * Real.exp (23.6 * s0) ≤ Real.exp (24 * s0) := by
      calc 2 * Real.exp (23.6 * s0)
          ≤ Real.exp (0.4 * s0) * Real.exp (23.6 * s0) :=
            mul_le_mul_of_nonneg_right
              (h2_le_01.trans (Real.exp_le_exp.mpr (by linarith only [hs0]))) (Real.exp_pos _).le
        _ = Real.exp (24 * s0) := by rw [← Real.exp_add]; ring_nf
    have hsum : Real.exp (21 * s0) + (tMax : ℝ) * Real.exp (23.5 * s0) ≤
        Real.exp (24 * s0) := by linarith only [hexps0_le'', htMax_le', hexps0_le']
    calc (V.card : ℝ)
        ≤ s * Real.exp (21 * s0) + (tMax : ℝ) * (s * Real.exp (23.5 * s0)) := hVc
      _ = s * (Real.exp (21 * s0) + (tMax : ℝ) * Real.exp (23.5 * s0)) := by ring
      _ ≤ s * Real.exp (24 * s0) := mul_le_mul_of_nonneg_left hsum hs0'
  have hF_fin : (F.card : ℝ) ≤ s * Real.exp (-16 * s0) := by
    have htMax_le' : (tMax : ℝ) * Real.exp (-17 * s0) ≤ Real.exp (-16.9 * s0) := by
      calc (tMax : ℝ) * Real.exp (-17 * s0)
          ≤ Real.exp (0.1 * s0) * Real.exp (-17 * s0) :=
            mul_le_mul_of_nonneg_right htMax_le (Real.exp_pos _).le
        _ = Real.exp (-16.9 * s0) := by rw [← Real.exp_add]; ring_nf
    have hexps0_le' : Real.exp (-16.9 * s0) ≤ Real.exp (-16.5 * s0) :=
      Real.exp_le_exp.mpr (by linarith only [hs0])
    have hexps0_le : 2 * Real.exp (-16.5 * s0) ≤ Real.exp (-16 * s0) := by
      calc 2 * Real.exp (-16.5 * s0)
          ≤ Real.exp (0.5 * s0) * Real.exp (-16.5 * s0) :=
            mul_le_mul_of_nonneg_right
              (h2_le_01.trans (Real.exp_le_exp.mpr (by linarith only [hs0]))) (Real.exp_pos _).le
        _ = Real.exp (-16 * s0) := by rw [← Real.exp_add]; ring_nf
    have hsum : Real.exp (-16.5 * s0) + (tMax : ℝ) * Real.exp (-17 * s0) ≤
        Real.exp (-16 * s0) := by linarith only [htMax_le', hexps0_le', hexps0_le]
    calc (F.card : ℝ)
        ≤ s * Real.exp (-16.5 * s0) + (tMax : ℝ) * (s * Real.exp (-17 * s0)) := hFc
      _ = s * (Real.exp (-16.5 * s0) + (tMax : ℝ) * Real.exp (-17 * s0)) := by ring
      _ ≤ s * Real.exp (-16 * s0) := mul_le_mul_of_nonneg_left hsum hs0'
  have hlr_fin : Real.log (r : ℝ) ≤ Real.exp (3.2 * s0) := by
    have htMax_le' : (tMax : ℝ) * Real.exp (3 * s0) ≤ Real.exp (3.1 * s0) := by
      calc (tMax : ℝ) * Real.exp (3 * s0)
          ≤ Real.exp (0.1 * s0) * Real.exp (3 * s0) :=
            mul_le_mul_of_nonneg_right htMax_le (Real.exp_pos _).le
        _ = Real.exp (3.1 * s0) := by rw [← Real.exp_add]; ring_nf
    have hexps0_le'' : 2 * Real.exp (3.1 * s0) ≤ Real.exp (3.2 * s0) := by
      calc 2 * Real.exp (3.1 * s0)
          ≤ Real.exp (0.1 * s0) * Real.exp (3.1 * s0) :=
            mul_le_mul_of_nonneg_right h2_le_01 (Real.exp_pos _).le
        _ = Real.exp (3.2 * s0) := by rw [← Real.exp_add]; ring_nf
    linarith only [hlr, htMax_le', hexps0_le'']
  have hrem_fin : ((R \ (V + V + ballOn F r)).card : ℝ) ≤ s ^ (1.0005 : ℝ) := by
    rcases hrem with hlogs_one | hlogs_le
    · exact hlogs_one
    · have hq_exp : q ≤ Real.exp (- (1 / (10 ^ 7 * (Real.log s) ^ 4))) := by
        dsimp only [q]
        have := Real.add_one_le_exp (- (1 / (10 ^ 7 * (Real.log s) ^ 4)))
        linarith
      have hqt : q ^ tMax ≤ Real.exp (- (2 * Real.log s)) := by
        calc q ^ tMax
            ≤ (Real.exp (- (1 / (10 ^ 7 * (Real.log s) ^ 4)))) ^ tMax :=
              pow_le_pow_left₀ hq_nn hq_exp tMax
          _ = Real.exp (- ((tMax : ℝ) / (10 ^ 7 * (Real.log s) ^ 4))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (- (2 * Real.log s)) := by
              apply Real.exp_le_exp.mpr
              have hden_pos : 0 < (10 : ℝ) ^ 7 * (Real.log s) ^ 4 := by positivity
              have hdiv : 2 * Real.log s ≤ (tMax : ℝ) / (10 ^ 7 * (Real.log s) ^ 4) := by
                rw [le_div_iff₀ hden_pos]
                calc 2 * Real.log s * (10 ^ 7 * (Real.log s) ^ 4)
                    = 2 * (10 : ℝ) ^ 7 * (Real.log s) ^ 5 := by ring
                  _ ≤ (tMax : ℝ) := htMax_ge
              linarith
      have hexp_s2 : Real.exp (- (2 * Real.log s)) * s ^ 2 = 1 := by
        have hs_pos : 0 < s := by linarith
        rw [Real.exp_neg, show 2 * Real.log s = ((2 : ℕ) : ℝ) * Real.log s by norm_num,
          Real.exp_nat_mul, Real.exp_log hs_pos]
        field_simp
      have h1_le : (1 : ℝ) ≤ s ^ (1.0005 : ℝ) := Real.one_le_rpow hs (by norm_num)
      calc ((R \ (V + V + ballOn F r)).card : ℝ)
          ≤ q ^ tMax * s ^ 2 := hlogs_le
        _ ≤ Real.exp (- (2 * Real.log s)) * s ^ 2 := mul_le_mul_of_nonneg_right hqt (sq_nonneg s)
        _ = 1 := hexp_s2
        _ ≤ s ^ (1.0005 : ℝ) := h1_le
  exact ⟨R, V, F, r, hr, h0V, hcov, hV_fin, hF_fin, hlr_fin, hrem_fin⟩

end

end TripleSums
