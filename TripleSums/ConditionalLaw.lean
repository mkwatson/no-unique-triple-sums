/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.BinaryTree

/-!
We estimate conditional probabilities at vertices of good degree and bound the probability of
the exceptional degrees. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section Tree2Defs

variable {G : Type*} [DecidableEq G]

/-- Every node has degree at least `θ * |E''| / |binaryAlphabet|`.
-/
def goodDeg2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)} (hEsub : E'' ⊆ W₁ ×ˢ W₂)
    {k : ℕ} (π : Fin k → Equiv.Perm ↥E'') (θ : ℝ) :
    ∀ {j : Bool} {l : ℕ}, RawTree2 W₁ W₂ k j l → Prop
  | j, 0, .leaf x =>
      θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ j).card : ℝ) ≤ (deg2 E'' j x : ℝ)
  | j, _ + 1, .node i t₁ t₂ =>
      θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ j).card : ℝ) ≤
        (deg2 E'' j (root2 hEsub π (RawTree2.node (j := j) i t₁ t₂)) : ℝ) ∧
      goodDeg2 hEsub π θ t₁ ∧ goodDeg2 hEsub π θ t₂

/-- Pointwise upper and lower bounds on `prob2Cond` for every valid tree satisfying `goodDeg2
θ`. -/
lemma prob2Cond_bounds_on_goodDeg2 {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty) (hEne : E''.Nonempty) (hEsub : E'' ⊆
      W₁ ×ˢ W₂)
    {k : ℕ} (hk : 1 ≤ k) (π : Fin k →
      Equiv.Perm ↥E'') {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    let ρ : ℝ := (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ))
    ∀ {j : Bool} {l : ℕ} (t : RawTree2 W₁ W₂ k j l),
      valid2 hEsub π t → goodDeg2 hEsub π θ t →
      (ρ * θ) ^ (3 * 2 ^ l - 2) *
          (∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 j idx)).card : ℝ)⁻¹) ≤
        prob2Cond hEsub π t ∧
      prob2Cond hEsub π t ≤
        (ρ * θ)⁻¹ ^ (3 * 2 ^ l - 2) *
          (∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 j idx)).card : ℝ)⁻¹) := by
  intro ρ j l
  have hW1pos : (0 : ℝ) < (W₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)
  have hW2pos : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have hρpos : 0 < ρ := div_pos hEpos (mul_pos hW1pos hW2pos)
  have hρle1 : ρ ≤ 1 := by
    dsimp only [ρ]
    rw [div_le_one (mul_pos hW1pos hW2pos)]
    have : E''.card ≤ W₁.card * W₂.card := by
      simpa [Finset.card_product] using Finset.card_le_card hEsub
    exact_mod_cast this
  have hmu_bounds : ∀ (b : Bool) (x : ↥(binaryAlphabet W₁ W₂ b)),
      θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ b).card : ℝ) ≤ (deg2 E'' b x : ℝ) →
      θ * ((binaryAlphabet W₁ W₂ b).card : ℝ)⁻¹ ≤ mu2 E'' b x ∧
      mu2 E'' b x ≤ ρ⁻¹ * ((binaryAlphabet W₁ W₂ b).card : ℝ)⁻¹ := by
    intro b x hdeg
    have hWpos : (0 : ℝ) < ((binaryAlphabet W₁ W₂ b).card : ℝ) := by
      cases b <;> simpa [binaryAlphabet] using (by assumption)
    constructor
    · unfold mu2
      rw [div_eq_mul_inv] at hdeg ⊢
      calc θ * ((binaryAlphabet W₁ W₂ b).card : ℝ)⁻¹
          = θ * (E''.card : ℝ) *
            ((binaryAlphabet W₁ W₂ b).card : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ :=
            by field_simp
        _ ≤ (deg2 E'' b x : ℝ) * (E''.card : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hdeg (inv_nonneg.mpr hEpos.le)
    · unfold mu2
      have hdle : (deg2 E'' b x : ℝ) ≤ ((binaryAlphabet W₁ W₂ (!b)).card : ℝ) := by
        exact_mod_cast deg2_le_other hEsub b x
      have hWmul : ((binaryAlphabet W₁ W₂ b).card : ℝ) *
          ((binaryAlphabet W₁ W₂ (!b)).card : ℝ) =
          (W₁.card : ℝ) * (W₂.card : ℝ) := by cases b <;> simp [binaryAlphabet, mul_comm]
      calc (deg2 E'' b x : ℝ) / (E''.card : ℝ)
          ≤ ((binaryAlphabet W₁ W₂ (!b)).card : ℝ) / (E''.card : ℝ) :=
            div_le_div_of_nonneg_right hdle hEpos.le
        _ = ρ⁻¹ * ((binaryAlphabet W₁ W₂ b).card : ℝ)⁻¹ := by
            dsimp only [ρ]; rw [← hWmul]; field_simp
  have hroot_deg : ∀ {b : Bool} {m : ℕ} (t : RawTree2 W₁ W₂ k b m),
      goodDeg2 hEsub π θ t →
      θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ b).card : ℝ) ≤
        (deg2 E'' b (root2 hEsub π t) : ℝ) := by
    intro b m t hg
    cases t with
    | leaf x => exact hg
    | node _ _ _ => exact hg.1
  induction l generalizing j with
  | zero =>
    intro t _ hg
    cases t with
    | leaf x =>
      have hprod_eq : ∏ idx : Leaf2 0,
          ((binaryAlphabet W₁ W₂ (leafType2 j idx)).card : ℝ)⁻¹ =
          ((binaryAlphabet W₁ W₂ j).card : ℝ)⁻¹ := by
        change ∏ u : Unit, _ = _; simp [leafType2]
      have hcond_eq : prob2Cond hEsub π (RawTree2.leaf x) = mu2 E'' j x := by
        simp [prob2Cond, prob2]
      rw [hprod_eq, hcond_eq, show 3 * 2 ^ 0 - 2 = 1 by decide, pow_one, pow_one]
      obtain ⟨hlb, hub⟩ := hmu_bounds j x hg
      have hWnn : (0 : ℝ) ≤ ((binaryAlphabet W₁ W₂ j).card : ℝ)⁻¹ := by positivity
      refine ⟨?_, ?_⟩
      · have hρ_le : ρ * θ ≤ θ := by nlinarith
        exact (mul_le_mul_of_nonneg_right hρ_le hWnn).trans hlb
      · have hρ_le : ρ⁻¹ ≤ (ρ * θ)⁻¹ := by
          rw [inv_le_inv₀ hρpos (mul_pos hρpos hθ)]; nlinarith
        exact hub.trans (mul_le_mul_of_nonneg_right hρ_le hWnn)
  | succ l ih =>
    intro t hv hg
    cases t with
    | node i t₁ t₂ =>
      obtain ⟨hv1, hv2, he⟩ := hv
      obtain ⟨_, hg1, hg2⟩ := hg
      obtain ⟨hlb1, hub1⟩ := ih t₁ hv1 hg1
      obtain ⟨hlb2, hub2⟩ := ih t₂ hv2 hg2
      obtain ⟨hm1_lb, hm1_ub⟩ := hmu_bounds false (root2 hEsub π t₁) (hroot_deg t₁ hg1)
      obtain ⟨hm2_lb, hm2_ub⟩ := hmu_bounds true (root2 hEsub π t₂) (hroot_deg t₂ hg2)
      have hprod_split :
          (∏ idx : Leaf2 (l + 1),
            ((binaryAlphabet W₁ W₂ (leafType2 j idx)).card : ℝ)⁻¹) =
          (∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) *
          (∏ idx : Leaf2 l,
            ((binaryAlphabet W₁ W₂ (leafType2 true idx)).card : ℝ)⁻¹) := by
        change ∏ p : Bool × Leaf2 l, _ = _
        rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]; rfl
      have hcond_rec : prob2Cond hEsub π (RawTree2.node (j := j) i t₁ t₂) =
          (E''.card : ℝ)⁻¹ * (mu2 E'' false (root2 hEsub π t₁))⁻¹ *
            (mu2 E'' true (root2 hEsub π t₂))⁻¹ *
            (prob2Cond hEsub π t₁ * prob2Cond hEsub π t₂) := by
        dsimp only [prob2Cond]
        have hnode : prob2 hEsub π (RawTree2.node (j := j) i t₁ t₂) =
            (k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
              (prob2 hEsub π t₁ / mu2 E'' false (root2 hEsub π t₁)) *
              (prob2 hEsub π t₂ / mu2 E'' true (root2 hEsub π t₂)) := by
          simp only [prob2, he, ↓reduceIte]
        rw [hnode]
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hl_one : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
        have hpow : (k : ℝ) ^ (2 ^ (l + 1) - 1) * (k : ℝ)⁻¹ =
            (k : ℝ) ^ (2 ^ l - 1) * (k : ℝ) ^ (2 ^ l - 1) := by
          rw [← pow_add, show 2 ^ (l + 1) - 1 = (2 ^ l - 1 + (2 ^ l - 1)) + 1 by
            rw [pow_succ']; omega, pow_succ, mul_inv_cancel_right₀ hk0]
        calc (k : ℝ) ^ (2 ^ (l + 1) - 1) *
              ((k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
                (prob2 hEsub π t₁ / mu2 E'' false (root2 hEsub π t₁)) *
                (prob2 hEsub π t₂ / mu2 E'' true (root2 hEsub π t₂)))
            = ((k : ℝ) ^ (2 ^ (l + 1) - 1) * (k : ℝ)⁻¹) * (E''.card : ℝ)⁻¹ *
                (prob2 hEsub π t₁ * (mu2 E'' false (root2 hEsub π t₁))⁻¹) *
                (prob2 hEsub π t₂ * (mu2 E'' true (root2 hEsub π t₂))⁻¹) := by
              simp only [div_eq_mul_inv]; ring
          _ = _ := by rw [hpow]; ring
      have hm1p : 0 < mu2 E'' false (root2 hEsub π t₁) :=
        lt_of_lt_of_le
          (by simp only [binaryAlphabet, Bool.false_eq_true, ↓reduceIte]; positivity) hm1_lb
      have hm2p : 0 < mu2 E'' true (root2 hEsub π t₂) :=
        lt_of_lt_of_le (by simp only [binaryAlphabet, ↓reduceIte]; positivity) hm2_lb
      have hfac_lb : (ρ * θ) ^ 2 ≤
          (E''.card : ℝ)⁻¹ * (mu2 E'' false (root2 hEsub π t₁))⁻¹ *
            (mu2 E'' true (root2 hEsub π t₂))⁻¹ := by
        have hi1 : (ρ⁻¹ * (W₁.card : ℝ)⁻¹)⁻¹ ≤
            (mu2 E'' false (root2 hEsub π t₁))⁻¹ :=
          (inv_le_inv₀ (by positivity) hm1p).mpr (by simpa [binaryAlphabet] using hm1_ub)
        have hi2 : (ρ⁻¹ * (W₂.card : ℝ)⁻¹)⁻¹ ≤
            (mu2 E'' true (root2 hEsub π t₂))⁻¹ :=
          (inv_le_inv₀ (by positivity) hm2p).mpr (by simpa [binaryAlphabet] using hm2_ub)
        have hρ_le : ρ ≤ (E''.card : ℝ)⁻¹ * (mu2 E'' false (root2 hEsub π t₁))⁻¹ *
            (mu2 E'' true (root2 hEsub π t₂))⁻¹ := by
          have hmul := mul_le_mul hi1 hi2 (by positivity) (inv_nonneg.mpr hm1p.le)
          have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hEpos.le)
          have hsimp : (E''.card : ℝ)⁻¹ *
              ((ρ⁻¹ * (W₁.card : ℝ)⁻¹)⁻¹ * (ρ⁻¹ * (W₂.card : ℝ)⁻¹)⁻¹) =
              ρ := by dsimp only [ρ]; field_simp
          linarith
        have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
        have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
        have hρ_le' : (ρ * θ) ^ 2 ≤ ρ := by
          calc (ρ * θ) ^ 2 = ρ ^ 2 * θ ^ 2 := by ring
            _ ≤ ρ * 1 := mul_le_mul hρ2 hθ2 (sq_nonneg θ) hρpos.le
            _ = ρ := mul_one ρ
        exact hρ_le'.trans hρ_le
      have hfac_ub : (E''.card : ℝ)⁻¹ * (mu2 E'' false (root2 hEsub π t₁))⁻¹ *
            (mu2 E'' true (root2 hEsub π t₂))⁻¹ ≤ (ρ * θ)⁻¹ ^ 2 := by
        have hi1 : (mu2 E'' false (root2 hEsub π t₁))⁻¹ ≤
            (θ * (W₁.card : ℝ)⁻¹)⁻¹ :=
          (inv_le_inv₀ hm1p (by positivity)).mpr (by simpa [binaryAlphabet] using hm1_lb)
        have hi2 : (mu2 E'' true (root2 hEsub π t₂))⁻¹ ≤
            (θ * (W₂.card : ℝ)⁻¹)⁻¹ :=
          (inv_le_inv₀ hm2p (by positivity)).mpr (by simpa [binaryAlphabet] using hm2_lb)
        have hmul := mul_le_mul hi1 hi2 (inv_nonneg.mpr hm2p.le) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hEpos.le)
        have hsimp : (E''.card : ℝ)⁻¹ *
            ((θ * (W₁.card : ℝ)⁻¹)⁻¹ * (θ * (W₂.card : ℝ)⁻¹)⁻¹) =
            (ρ * θ ^ 2)⁻¹ := by dsimp only [ρ]; field_simp
        have hρ_le : (ρ * θ ^ 2)⁻¹ ≤ (ρ * θ)⁻¹ ^ 2 := by
          rw [inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
          have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
          calc (ρ * θ) ^ 2 = ρ ^ 2 * θ ^ 2 := by ring
            _ ≤ ρ * θ ^ 2 := mul_le_mul_of_nonneg_right hρ2 (sq_nonneg θ)
        linarith
      have hexp : 2 + (3 * 2 ^ l - 2) + (3 * 2 ^ l - 2) = 3 * 2 ^ (l + 1) - 2 := by
        have hl_one : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
        rw [pow_succ']; omega
      rw [hcond_rec, hprod_split]
      have hP1nn : 0 ≤
          ∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹ :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hP2nn : 0 ≤
          ∏ idx : Leaf2 l, ((binaryAlphabet W₁ W₂ (leafType2 true idx)).card : ℝ)⁻¹ :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hp1nn : 0 ≤ prob2Cond hEsub π t₁ :=
        mul_nonneg (by positivity) (prob2_nonneg hEsub π t₁)
      have hp2nn : 0 ≤ prob2Cond hEsub π t₂ :=
        mul_nonneg (by positivity) (prob2_nonneg hEsub π t₂)
      have hfac_nn : 0 ≤ (E''.card : ℝ)⁻¹ * (mu2 E'' false (root2 hEsub π t₁))⁻¹ *
          (mu2 E'' true (root2 hEsub π t₂))⁻¹ :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr hEpos.le) (inv_nonneg.mpr hm1p.le))
          (inv_nonneg.mpr hm2p.le)
      have hρθ_nn : 0 ≤ ρ * θ := mul_nonneg hρpos.le hθ.le
      have hρθi_nn : 0 ≤ (ρ * θ)⁻¹ := inv_nonneg.mpr hρθ_nn
      have hpow_nn : 0 ≤ (ρ * θ) ^ (3 * 2 ^ l - 2) := pow_nonneg hρθ_nn _
      have hpowi_nn : 0 ≤ (ρ * θ)⁻¹ ^ (3 * 2 ^ l - 2) := pow_nonneg hρθi_nn _
      constructor
      · calc (ρ * θ) ^ (3 * 2 ^ (l + 1) - 2) *
              ((∏ idx : Leaf2 l,
                ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) *
               (∏ idx : Leaf2 l,
                 ((binaryAlphabet W₁ W₂ (leafType2 true idx)).card : ℝ)⁻¹))
            = (ρ * θ) ^ 2 *
              (((ρ * θ) ^ (3 * 2 ^ l - 2) *
                ∏ idx : Leaf2 l,
                  ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) *
               ((ρ * θ) ^ (3 * 2 ^ l - 2) *
                ∏ idx : Leaf2 l,
                  ((binaryAlphabet W₁ W₂ (leafType2 true idx)).card : ℝ)⁻¹)) := by
              rw [← hexp, pow_add, pow_add]; ring
          _ ≤ ((E''.card : ℝ)⁻¹ * (mu2 E'' false (root2 hEsub π t₁))⁻¹ *
                (mu2 E'' true (root2 hEsub π t₂))⁻¹) *
              (prob2Cond hEsub π t₁ * prob2Cond hEsub π t₂) :=
              mul_le_mul hfac_lb
                (mul_le_mul hlb1 hlb2 (mul_nonneg hpow_nn hP2nn) hp1nn)
                (mul_nonneg (mul_nonneg hpow_nn hP1nn) (mul_nonneg hpow_nn hP2nn)) hfac_nn
      · calc ((E''.card : ℝ)⁻¹ * (mu2 E'' false (root2 hEsub π t₁))⁻¹ *
                (mu2 E'' true (root2 hEsub π t₂))⁻¹) *
              (prob2Cond hEsub π t₁ * prob2Cond hEsub π t₂)
            ≤ (ρ * θ)⁻¹ ^ 2 *
              (((ρ * θ)⁻¹ ^ (3 * 2 ^ l - 2) *
                ∏ idx : Leaf2 l,
                  ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) *
               ((ρ * θ)⁻¹ ^ (3 * 2 ^ l - 2) *
                ∏ idx : Leaf2 l,
                  ((binaryAlphabet W₁ W₂ (leafType2 true idx)).card : ℝ)⁻¹)) :=
              mul_le_mul hfac_ub
                (mul_le_mul hub1 hub2 hp2nn (mul_nonneg hpowi_nn hP1nn))
                (mul_nonneg hp1nn hp2nn) (pow_nonneg hρθi_nn 2)
          _ = (ρ * θ)⁻¹ ^ (3 * 2 ^ (l + 1) - 2) *
              ((∏ idx : Leaf2 l,
                ((binaryAlphabet W₁ W₂ (leafType2 false idx)).card : ℝ)⁻¹) *
               (∏ idx : Leaf2 l,
                 ((binaryAlphabet W₁ W₂ (leafType2 true idx)).card : ℝ)⁻¹)) := by
              rw [← hexp, pow_add, pow_add]; ring

open scoped Classical in
/-- Complement probability of `goodDeg2 θ` given any fixed shape `σ` is at most `(2^(l+1) - 1)
* θ`. -/
lemma prob2Cond_goodDeg2_compl_le {W₁ W₂ : Finset G} {E'' : Finset (G × G)}
    (hEne : E''.Nonempty) (hEsub : E'' ⊆ W₁ ×ˢ W₂) {k : ℕ} (hk : 1 ≤ k)
    (π : Fin k → Equiv.Perm ↥E'') {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ (l : ℕ) (j : Bool) (σ : Shape2 k l),
      ∑ t ∈ Finset.univ.filter (fun t : RawTree2 W₁ W₂ k j l =>
          shape2 t = σ ∧ ¬ goodDeg2 hEsub π θ t),
        prob2Cond hEsub π t ≤ ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * θ := by
  classical
  have hEpos : (0 : ℝ) < (E''.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have hlow_root : ∀ (b : Bool),
      ∑ x ∈ Finset.univ.filter (fun x : ↥(binaryAlphabet W₁ W₂ b) =>
          (deg2 E'' b x : ℝ) < θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ b).card : ℝ)),
        mu2 E'' b x ≤ θ := by
    intro b
    rcases (binaryAlphabet W₁ W₂ b).eq_empty_or_nonempty with hemp | hne
    · have : (Finset.univ : Finset ↥(binaryAlphabet W₁ W₂ b)) = ∅ := by
        ext x; exfalso; rw [hemp] at x; exact Finset.notMem_empty x.val x.prop
      simp [this, hθ]
    have hWpos : (0 : ℝ) < ((binaryAlphabet W₁ W₂ b).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    calc ∑ x ∈ Finset.univ.filter (fun x : ↥(binaryAlphabet W₁ W₂ b) =>
            (deg2 E'' b x : ℝ) <
              θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ b).card : ℝ)), mu2 E'' b x
        ≤ ∑ _x ∈ Finset.univ.filter (fun x : ↥(binaryAlphabet W₁ W₂ b) =>
            (deg2 E'' b x : ℝ) < θ * (E''.card : ℝ) /
              ((binaryAlphabet W₁ W₂ b).card : ℝ)),
            θ / ((binaryAlphabet W₁ W₂ b).card : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          unfold mu2
          have hlt := (Finset.mem_filter.mp hx).2.le
          calc (deg2 E'' b x : ℝ) / (E''.card : ℝ)
              ≤ (θ * (E''.card : ℝ) /
                ((binaryAlphabet W₁ W₂ b).card : ℝ)) / (E''.card : ℝ) :=
                div_le_div_of_nonneg_right hlt hEpos.le
            _ = θ / ((binaryAlphabet W₁ W₂ b).card : ℝ) := by field_simp
      _ ≤ ∑ _x : ↥(binaryAlphabet W₁ W₂ b), θ /
        ((binaryAlphabet W₁ W₂ b).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => div_nonneg hθ hWpos.le
      _ = ((binaryAlphabet W₁ W₂ b).card : ℝ) * (θ /
        ((binaryAlphabet W₁ W₂ b).card : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = θ := mul_div_cancel₀ θ hWpos.ne'
  intro l
  induction l with
  | zero =>
    intro j σ
    have hbij : ∑ t ∈ Finset.univ.filter (fun t : RawTree2 W₁ W₂ k j 0 =>
          shape2 t = σ ∧ ¬ goodDeg2 hEsub π θ t), prob2Cond hEsub π t =
        ∑ x ∈ Finset.univ.filter (fun x : ↥(binaryAlphabet W₁ W₂ j) =>
          (deg2 E'' j x : ℝ) < θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ j).card : ℝ)),
          mu2 E'' j x := by
      refine Finset.sum_bij (fun t _ => root2 hEsub π t) ?_ ?_ ?_ ?_
      · intro t ht
        cases t with
        | leaf x =>
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            not_le.mp (Finset.mem_filter.mp ht).2.2⟩
      · intro t₁ _ t₂ _ h; cases t₁; cases t₂; cases h; rfl
      · intro x hx
        exact ⟨.leaf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, shape2_zero_eq _ _,
          not_le.mpr (Finset.mem_filter.mp hx).2⟩, rfl⟩
      · intro t _; cases t; rw [prob2Cond, show 2 ^ 0 - 1 = 0 by decide, pow_zero, one_mul]; rfl
    rw [hbij]; simpa [show 2 ^ (0 + 1) - 1 = 1 by decide] using hlow_root j
  | succ l ih =>
    intro j σ
    rcases σ with ⟨i, σ₁, σ₂⟩
    let σ' : Shape2 k (l + 1) := (i, σ₁, σ₂)
    let B := Finset.univ.filter fun t : RawTree2 W₁ W₂ k j (l + 1) =>
      shape2 t = σ' ∧ ¬ goodDeg2 hEsub π θ t
    let B_r := Finset.univ.filter fun t : RawTree2 W₁ W₂ k j (l + 1) =>
      shape2 t = σ' ∧
      (deg2 E'' j (root2 hEsub π t) : ℝ) <
        θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ j).card : ℝ)
    let B_1 := Finset.univ.filter fun t : RawTree2 W₁ W₂ k j (l + 1) =>
      shape2 t = σ' ∧ match t with | .node _ t₁ _ => ¬ goodDeg2 hEsub π θ t₁
    let B_2 := Finset.univ.filter fun t : RawTree2 W₁ W₂ k j (l + 1) =>
      shape2 t = σ' ∧ match t with | .node _ _ t₂ => ¬ goodDeg2 hEsub π θ t₂
    have hnn : ∀ t : RawTree2 W₁ W₂ k j (l + 1), 0 ≤ prob2Cond hEsub π t := fun t =>
      mul_nonneg (by positivity) (prob2_nonneg hEsub π t)
    have hcov : B ⊆ B_r ∪ (B_1 ∪ B_2) := by
      intro t ht
      obtain ⟨hs, hng⟩ := (Finset.mem_filter.mp ht).2
      cases t with
      | node i' t₁ t₂ =>
        change ¬ (_ ∧ _ ∧ _) at hng
        by_cases hr : θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ j).card : ℝ) ≤
            (deg2 E'' j (root2 hEsub π (RawTree2.node (j := j) i' t₁ t₂)) : ℝ)
        · by_cases hleft : goodDeg2 hEsub π θ t₁
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, fun heq_right => hng ⟨hr,
                hleft, heq_right⟩⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hleft⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs,
            not_le.mp hr⟩)
    -- Bound `B_r` by `θ` via `prob2Cond_root_sum`.
    have hBr : ∑ t ∈ B_r, prob2Cond hEsub π t ≤ θ := by
      let Zlow := Finset.univ.filter fun x : ↥(binaryAlphabet W₁ W₂ j) =>
        (deg2 E'' j x : ℝ) < θ * (E''.card : ℝ) / ((binaryAlphabet W₁ W₂ j).card : ℝ)
      have hmaps : ∀ t ∈ B_r, root2 hEsub π t ∈ Zlow := fun t ht =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ x ∈ Zlow,
          ∑ t ∈ B_r.filter (fun t => root2 hEsub π t = x), prob2Cond hEsub π t =
            mu2 E'' j x := by
        intro x hx
        have hfeq : B_r.filter (fun t => root2 hEsub π t = x) =
            Finset.univ.filter (fun t : RawTree2 W₁ W₂ k j (l + 1) =>
              shape2 t = σ' ∧ root2 hEsub π t = x) := by
          ext t; simp only [B_r, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hs, _⟩, hr⟩; exact ⟨hs, hr⟩
          · rintro ⟨hs, hr⟩; exact ⟨⟨hs, hr ▸ (Finset.mem_filter.mp hx).2⟩, hr⟩
        rw [hfeq]; convert prob2Cond_root_sum hEne hEsub hk π (l + 1) j σ' x
      rw [Finset.sum_congr rfl hfib]; exact hlow_root j
    -- Marginal of `t₁` under `prob2Cond (i, σ₁, σ₂)` equals `prob2Cond σ₁ t₁`
    -- identically.
    have hB1 : ∑ t ∈ B_1, prob2Cond hEsub π t ≤ ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * θ := by
      have heq : ∑ t ∈ B_1, prob2Cond hEsub π t =
          ∑ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
            shape2 t₁ = σ₁ ∧ ¬ goodDeg2 hEsub π θ t₁), prob2Cond hEsub π t₁ := by
        let eNode : (Fin k × RawTree2 W₁ W₂ k false l × RawTree2 W₁ W₂ k true l) ≃
            RawTree2 W₁ W₂ k j (l + 1) :=
          { toFun := fun p => .node p.1 p.2.1 p.2.2
            invFun := fun t => match t with | .node i' t₁ t₂ => (i', t₁, t₂)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun t => by cases t; rfl }
        rw [Finset.sum_filter, ← Equiv.sum_comp eNode, Fintype.sum_prod_type]
        have hcol : ∀ i' : Fin k,
            (∑ p : RawTree2 W₁ W₂ k false l × RawTree2 W₁ W₂ k true l,
              if shape2 (RawTree2.node (j := j) i' p.1 p.2) = σ' ∧ ¬ goodDeg2 hEsub π θ p.1
              then prob2Cond hEsub π (RawTree2.node (j := j) i' p.1 p.2) else 0) =
            if i' = i then
              ∑ t₁ : RawTree2 W₁ W₂ k false l,
                if shape2 t₁ = σ₁ ∧ ¬ goodDeg2 hEsub π θ t₁ then
                  ∑ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
                    shape2 t₂ = σ₂ ∧
                      ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E''),
                    prob2Cond hEsub π (RawTree2.node (j := j) i t₁ t₂)
                else 0
            else 0 := by
          intro i'
          by_cases hi : i' = i
          · subst hi; rw [ite_eq_left rfl, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun t₁ _ => ?_
            by_cases hleft : shape2 t₁ = σ₁ ∧ ¬ goodDeg2 hEsub π θ t₁
            · rw [ite_eq_left hleft, Finset.sum_filter]
              refine Finset.sum_congr rfl fun t₂ _ => ?_
              have hsh : shape2 (RawTree2.node (j := j) i' t₁ t₂) = σ' ↔
                  shape2 t₁ = σ₁ ∧ shape2 t₂ = σ₂ := by
                rw [shape2_node]; dsimp only [σ']; rw [shape2_succ_eq_iff]; simp
              by_cases heq_right : shape2 t₂ = σ₂
              · by_cases he : ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E''
                · rw [ite_eq_left ⟨hsh.mpr ⟨hleft.1, heq_right⟩, hleft.2⟩,
                    ite_eq_left ⟨heq_right, he⟩]
                · have hp0 : prob2Cond hEsub π (RawTree2.node (j := j) i' t₁ t₂) = 0 := by
                    simp [prob2Cond, prob2, he]
                  rw [hp0]; split_ifs <;> rfl
              · rw [ite_eq_right fun h => heq_right (hsh.mp h.1).2,
                  ite_eq_right fun h => heq_right h.1]
            · rw [ite_eq_right hleft]
              refine Finset.sum_eq_zero fun t₂ _ => ite_eq_right fun h => ?_
              have hleft' := h.1
              rw [shape2_node] at hleft'; dsimp only [σ'] at hleft'; rw
                [shape2_succ_eq_iff] at hleft'
              exact hleft ⟨hleft'.2.1, h.2⟩
          · rw [ite_eq_right hi]
            refine Finset.sum_eq_zero fun ⟨_, _⟩ _ => ite_eq_right fun h => ?_
            have hleft' := h.1
            rw [shape2_node] at hleft'; dsimp only [σ'] at hleft'; rw
              [shape2_succ_eq_iff] at hleft'
            exact hi hleft'.1
        have hstep1 : (∑ x : Fin k,
            ∑ y : RawTree2 W₁ W₂ k false l × RawTree2 W₁ W₂ k true l,
              if shape2 (eNode (x, y)) = σ' ∧
                match eNode (x, y) with | .node _ t₁ _ => ¬ goodDeg2 hEsub π θ t₁
              then prob2Cond hEsub π (eNode (x, y)) else 0) =
            ∑ i' : Fin k, if i' = i then
              ∑ t₁ : RawTree2 W₁ W₂ k false l,
                if shape2 t₁ = σ₁ ∧ ¬ goodDeg2 hEsub π θ t₁ then
                  ∑ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
                    shape2 t₂ = σ₂ ∧
                      ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E''),
                    prob2Cond hEsub π (RawTree2.node (j := j) i t₁ t₂)
                else 0
            else 0 :=
          Finset.sum_congr rfl fun i' _ =>
            (Finset.sum_congr rfl fun ⟨_, _⟩ _ => if_congr Iff.rfl rfl rfl).trans (hcol i')
        rw [hstep1]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        by_cases hd0 : deg2 E'' false (root2 hEsub π t₁) = 0
        · have hemp : Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
              shape2 t₂ = σ₂ ∧
                ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E'') = ∅ := by
            ext t₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro _ he
            have := (deg2_pos_of_mem he).1; omega
          have hp0 : prob2Cond hEsub π t₁ = 0 := by
            by_contra hne0
            have hpos : 0 < prob2 hEsub π t₁ := by
              have hnn1 := prob2_nonneg hEsub π t₁
              have : prob2 hEsub π t₁ ≠ 0 := fun h => hne0 (by simp [prob2Cond, h])
              exact lt_of_le_of_ne hnn1 this.symm
            have hsum :=
                prob2Cond_root_sum hEne hEsub hk π l false (shape2 t₁) (root2 hEsub π t₁)
            have hle : prob2Cond hEsub π t₁ ≤ mu2 E'' false (root2 hEsub π t₁) := by
              rw [← hsum]
              exact Finset.single_le_sum (fun u _ =>
                mul_nonneg (by positivity) (prob2_nonneg hEsub π u))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)
            have hm0 : mu2 E'' false (root2 hEsub π t₁) = 0 := by unfold mu2; rw [hd0]; simp
            have hcp : 0 < prob2Cond hEsub π t₁ := mul_pos (by positivity) hpos
            linarith
          rw [hemp, Finset.sum_empty, hp0]
        · have hdpos : 0 < deg2 E'' false (root2 hEsub π t₁) := Nat.pos_of_ne_zero hd0
          have hm1_pos : 0 < mu2 E'' false (root2 hEsub π t₁) :=
            div_pos (Nat.cast_pos.mpr hdpos) hEpos
          let N₁ := (Finset.univ : Finset ↥(binaryAlphabet W₁ W₂ true)).filter fun y =>
            ((root2 hEsub π t₁).val, y.val) ∈ E''
          have hmaps : ∀ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
              shape2 t₂ = σ₂ ∧
                ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E''),
              root2 hEsub π t₂ ∈ N₁ := fun t₂ ht₂ =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht₂).2.2⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          have hfib : ∀ y ∈ N₁,
              ∑ t₂ ∈ (Finset.univ.filter fun t₂ : RawTree2 W₁ W₂ k true l =>
                shape2 t₂ = σ₂ ∧
                  ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E'').filter
                (fun t₂ => root2 hEsub π t₂ = y),
                prob2Cond hEsub π (RawTree2.node (j := j) i t₁ t₂) =
              (E''.card : ℝ)⁻¹ *
                (prob2Cond hEsub π t₁ / mu2 E'' false (root2 hEsub π t₁)) := by
            intro y hy
            have hey : ((root2 hEsub π t₁).val, y.val) ∈ E'' := (Finset.mem_filter.mp hy).2
            have hfeq : (Finset.univ.filter fun t₂ : RawTree2 W₁ W₂ k true l =>
                shape2 t₂ = σ₂ ∧
                  ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E'').filter
                (fun t₂ => root2 hEsub π t₂ = y) =
                Finset.univ.filter fun t₂ : RawTree2 W₁ W₂ k true l =>
                  shape2 t₂ = σ₂ ∧ root2 hEsub π t₂ = y := by
              ext t₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨hs, _⟩, hr⟩; exact ⟨hs, hr⟩
              · rintro ⟨hs, hr⟩; exact ⟨⟨hs, hr.symm ▸ hey⟩, hr⟩
            rw [hfeq]
            have hm2_pos : 0 < mu2 E'' true y :=
              div_pos (Nat.cast_pos.mpr (deg2_pos_of_mem hey).2) hEpos
            have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hleft' : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
            have hpow : (k : ℝ) ^ (2 ^ (l + 1) - 1) * (k : ℝ)⁻¹ =
                (k : ℝ) ^ (2 ^ l - 1) * (k : ℝ) ^ (2 ^ l - 1) := by
              rw [← pow_add, show 2 ^ (l + 1) - 1 = (2 ^ l - 1 + (2 ^ l - 1)) + 1 by
                rw [pow_succ']; omega, pow_succ, mul_inv_cancel_right₀ hk0]
            have hterm : ∀ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
                shape2 t₂ = σ₂ ∧ root2 hEsub π t₂ = y),
                prob2Cond hEsub π (RawTree2.node (j := j) i t₁ t₂) =
                ((E''.card : ℝ)⁻¹ *
                  (prob2Cond hEsub π t₁ / mu2 E'' false (root2 hEsub π t₁)) /
                  mu2 E'' true y) * prob2Cond hEsub π t₂ := by
              intro t₂ ht₂
              have hr2 : root2 hEsub π t₂ = y := (Finset.mem_filter.mp ht₂).2.2
              have hnode : prob2 hEsub π (RawTree2.node (j := j) i t₁ t₂) =
                  (k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
                    (prob2 hEsub π t₁ / mu2 E'' false (root2 hEsub π t₁)) *
                    (prob2 hEsub π t₂ / mu2 E'' true y) := by
                simp only [prob2, hr2, hey, ↓reduceIte]
              dsimp only [prob2Cond]
              rw [hnode]
              calc (k : ℝ) ^ (2 ^ (l + 1) - 1) *
                    ((k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
                      (prob2 hEsub π t₁ / mu2 E'' false (root2 hEsub π t₁)) *
                      (prob2 hEsub π t₂ / mu2 E'' true y))
                  = ((k : ℝ) ^ (2 ^ (l + 1) - 1) * (k : ℝ)⁻¹) * (E''.card : ℝ)⁻¹ *
                      (prob2 hEsub π t₁ / mu2 E'' false (root2 hEsub π t₁)) *
                      (prob2 hEsub π t₂ / mu2 E'' true y) := by ring
                _ = _ := by rw [hpow]; ring
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
              prob2Cond_root_sum hEne hEsub hk π l true σ₂ y, div_mul_cancel₀ _ hm2_pos.ne']
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
          have hN1_card : N₁.card = deg2 E'' false (root2 hEsub π t₁) := by
            unfold deg2
            refine Finset.card_bij (fun y _ => ((root2 hEsub π t₁).val, y.val)) ?_ ?_ ?_
            · intro y hy; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩
            · intro _ _ _ _ h; exact Subtype.ext (Prod.mk.inj h).2
            · intro e he
              obtain ⟨heE, hf⟩ := Finset.mem_filter.mp he
              refine ⟨⟨e.2, (Finset.mem_product.mp (hEsub heE)).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hpair : ((root2 hEsub π t₁).val, e.2) = e := Prod.ext hf.symm rfl
                  rwa [hpair]⟩, ?_⟩
              exact Prod.ext hf.symm rfl
          rw [hN1_card]; unfold mu2
          have hdR : (deg2 E'' false (root2 hEsub π t₁) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr hd0
          field_simp
      rw [heq]; exact ih false σ₁
    -- Symmetric bound for `B_2`.
    have hB2 : ∑ t ∈ B_2, prob2Cond hEsub π t ≤ ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * θ := by
      have heq : ∑ t ∈ B_2, prob2Cond hEsub π t =
          ∑ t₂ ∈ Finset.univ.filter (fun t₂ : RawTree2 W₁ W₂ k true l =>
            shape2 t₂ = σ₂ ∧ ¬ goodDeg2 hEsub π θ t₂), prob2Cond hEsub π t₂ := by
        let eNode : (Fin k × RawTree2 W₁ W₂ k true l × RawTree2 W₁ W₂ k false l) ≃
            RawTree2 W₁ W₂ k j (l + 1) :=
          { toFun := fun p => .node p.1 p.2.2 p.2.1
            invFun := fun t => match t with | .node i' t₁ t₂ => (i', t₂, t₁)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun t => by cases t; rfl }
        rw [Finset.sum_filter, ← Equiv.sum_comp eNode, Fintype.sum_prod_type]
        have hcol : ∀ i' : Fin k,
            (∑ p : RawTree2 W₁ W₂ k true l × RawTree2 W₁ W₂ k false l,
              if shape2 (RawTree2.node (j := j) i' p.2 p.1) = σ' ∧ ¬ goodDeg2 hEsub π θ p.1
              then prob2Cond hEsub π (RawTree2.node (j := j) i' p.2 p.1) else 0) =
            if i' = i then
              ∑ t₂ : RawTree2 W₁ W₂ k true l,
                if shape2 t₂ = σ₂ ∧ ¬ goodDeg2 hEsub π θ t₂ then
                  ∑ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
                    shape2 t₁ = σ₁ ∧
                      ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E''),
                    prob2Cond hEsub π (RawTree2.node (j := j) i t₁ t₂)
                else 0
            else 0 := by
          intro i'
          by_cases hi : i' = i
          · subst hi; rw [ite_eq_left rfl, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun t₂ _ => ?_
            by_cases heq_right : shape2 t₂ = σ₂ ∧ ¬ goodDeg2 hEsub π θ t₂
            · rw [ite_eq_left heq_right, Finset.sum_filter]
              refine Finset.sum_congr rfl fun t₁ _ => ?_
              have hsh : shape2 (RawTree2.node (j := j) i' t₁ t₂) = σ' ↔
                  shape2 t₁ = σ₁ ∧ shape2 t₂ = σ₂ := by
                rw [shape2_node]; dsimp only [σ']; rw [shape2_succ_eq_iff]; simp
              by_cases hleft : shape2 t₁ = σ₁
              · by_cases he : ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E''
                · rw [ite_eq_left ⟨hsh.mpr ⟨hleft, heq_right.1⟩, heq_right.2⟩,
                    ite_eq_left ⟨hleft, he⟩]
                · have hp0 : prob2Cond hEsub π (RawTree2.node (j := j) i' t₁ t₂) = 0 := by
                    simp [prob2Cond, prob2, he]
                  rw [hp0]; split_ifs <;> rfl
              · rw [ite_eq_right fun h => hleft (hsh.mp h.1).1, ite_eq_right fun h => hleft h.1]
            · rw [ite_eq_right heq_right]
              refine Finset.sum_eq_zero fun t₁ _ => ite_eq_right fun h => ?_
              have hleft' := h.1
              rw [shape2_node] at hleft'; dsimp only [σ'] at hleft'; rw
                [shape2_succ_eq_iff] at hleft'
              exact heq_right ⟨hleft'.2.2, h.2⟩
          · rw [ite_eq_right hi]
            refine Finset.sum_eq_zero fun ⟨_, _⟩ _ => ite_eq_right fun h => ?_
            have hleft' := h.1
            rw [shape2_node] at hleft'; dsimp only [σ'] at hleft'; rw
              [shape2_succ_eq_iff] at hleft'
            exact hi hleft'.1
        have hstep2 : (∑ x : Fin k,
            ∑ y : RawTree2 W₁ W₂ k true l × RawTree2 W₁ W₂ k false l,
              if shape2 (eNode (x, y)) = σ' ∧
                match eNode (x, y) with | .node _ _ t₂ => ¬ goodDeg2 hEsub π θ t₂
              then prob2Cond hEsub π (eNode (x, y)) else 0) =
            ∑ i' : Fin k, if i' = i then
              ∑ t₂ : RawTree2 W₁ W₂ k true l,
                if shape2 t₂ = σ₂ ∧ ¬ goodDeg2 hEsub π θ t₂ then
                  ∑ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
                    shape2 t₁ = σ₁ ∧
                      ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E''),
                    prob2Cond hEsub π (RawTree2.node (j := j) i t₁ t₂)
                else 0
            else 0 :=
          Finset.sum_congr rfl fun i' _ =>
            (Finset.sum_congr rfl fun ⟨_, _⟩ _ => if_congr Iff.rfl rfl rfl).trans (hcol i')
        rw [hstep2]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        by_cases hd0 : deg2 E'' true (root2 hEsub π t₂) = 0
        · have hemp : Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
              shape2 t₁ = σ₁ ∧
                ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E'') = ∅ := by
            ext t₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro _ he
            have := (deg2_pos_of_mem he).2; omega
          have hp0 : prob2Cond hEsub π t₂ = 0 := by
            by_contra hne0
            have hpos : 0 < prob2 hEsub π t₂ :=
              lt_of_le_of_ne (prob2_nonneg hEsub π t₂) fun h =>
                hne0 (by simp [prob2Cond, h.symm])
            have hsum :=
                prob2Cond_root_sum hEne hEsub hk π l true (shape2 t₂) (root2 hEsub π t₂)
            have hle : prob2Cond hEsub π t₂ ≤ mu2 E'' true (root2 hEsub π t₂) := by
              rw [← hsum]
              exact Finset.single_le_sum (fun u _ =>
                mul_nonneg (by positivity) (prob2_nonneg hEsub π u))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)
            have hm0 : mu2 E'' true (root2 hEsub π t₂) = 0 := by unfold mu2; rw [hd0]; simp
            have hcp : 0 < prob2Cond hEsub π t₂ := mul_pos (by positivity) hpos
            linarith
          rw [hemp, Finset.sum_empty, hp0]
        · let N₂ := (Finset.univ : Finset ↥(binaryAlphabet W₁ W₂ false)).filter fun x =>
            (x.val, (root2 hEsub π t₂).val) ∈ E''
          have hmaps : ∀ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
              shape2 t₁ = σ₁ ∧
                ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E''),
              root2 hEsub π t₁ ∈ N₂ := fun t₁ ht₁ =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht₁).2.2⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          have hfib : ∀ x ∈ N₂,
              ∑ t₁ ∈ (Finset.univ.filter fun t₁ : RawTree2 W₁ W₂ k false l =>
                shape2 t₁ = σ₁ ∧
                  ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E'').filter
                (fun t₁ => root2 hEsub π t₁ = x),
                prob2Cond hEsub π (RawTree2.node (j := j) i t₁ t₂) =
              (E''.card : ℝ)⁻¹ *
                (prob2Cond hEsub π t₂ / mu2 E'' true (root2 hEsub π t₂)) := by
            intro x hx
            have hex : (x.val, (root2 hEsub π t₂).val) ∈ E'' := (Finset.mem_filter.mp hx).2
            have hfeq : (Finset.univ.filter fun t₁ : RawTree2 W₁ W₂ k false l =>
                shape2 t₁ = σ₁ ∧
                  ((root2 hEsub π t₁).val, (root2 hEsub π t₂).val) ∈ E'').filter
                (fun t₁ => root2 hEsub π t₁ = x) =
                Finset.univ.filter fun t₁ : RawTree2 W₁ W₂ k false l =>
                  shape2 t₁ = σ₁ ∧ root2 hEsub π t₁ = x := by
              ext t₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨hs, _⟩, hr⟩; exact ⟨hs, hr⟩
              · rintro ⟨hs, hr⟩; exact ⟨⟨hs, hr.symm ▸ hex⟩, hr⟩
            rw [hfeq]
            have hm1_pos : 0 < mu2 E'' false x :=
              div_pos (Nat.cast_pos.mpr (deg2_pos_of_mem hex).1) hEpos
            have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hleft' : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
            have hpow : (k : ℝ) ^ (2 ^ (l + 1) - 1) * (k : ℝ)⁻¹ =
                (k : ℝ) ^ (2 ^ l - 1) * (k : ℝ) ^ (2 ^ l - 1) := by
              rw [← pow_add, show 2 ^ (l + 1) - 1 = (2 ^ l - 1 + (2 ^ l - 1)) + 1 by
                rw [pow_succ']; omega, pow_succ, mul_inv_cancel_right₀ hk0]
            have hterm : ∀ t₁ ∈ Finset.univ.filter (fun t₁ : RawTree2 W₁ W₂ k false l =>
                shape2 t₁ = σ₁ ∧ root2 hEsub π t₁ = x),
                prob2Cond hEsub π (RawTree2.node (j := j) i t₁ t₂) =
                ((E''.card : ℝ)⁻¹ *
                  (prob2Cond hEsub π t₂ / mu2 E'' true (root2 hEsub π t₂)) /
                  mu2 E'' false x) * prob2Cond hEsub π t₁ := by
              intro t₁ ht₁
              have hr1 : root2 hEsub π t₁ = x := (Finset.mem_filter.mp ht₁).2.2
              have hnode : prob2 hEsub π (RawTree2.node (j := j) i t₁ t₂) =
                  (k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
                    (prob2 hEsub π t₁ / mu2 E'' false x) *
                    (prob2 hEsub π t₂ / mu2 E'' true (root2 hEsub π t₂)) := by
                simp only [prob2, hr1, hex, ↓reduceIte]
              dsimp only [prob2Cond]
              rw [hnode]
              calc (k : ℝ) ^ (2 ^ (l + 1) - 1) *
                    ((k : ℝ)⁻¹ * (E''.card : ℝ)⁻¹ *
                      (prob2 hEsub π t₁ / mu2 E'' false x) *
                      (prob2 hEsub π t₂ / mu2 E'' true (root2 hEsub π t₂)))
                  = ((k : ℝ) ^ (2 ^ (l + 1) - 1) * (k : ℝ)⁻¹) * (E''.card : ℝ)⁻¹ *
                      (prob2 hEsub π t₁ / mu2 E'' false x) *
                      (prob2 hEsub π t₂ / mu2 E'' true (root2 hEsub π t₂)) := by ring
                _ = _ := by rw [hpow]; ring
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
              prob2Cond_root_sum hEne hEsub hk π l false σ₁ x, div_mul_cancel₀ _ hm1_pos.ne']
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
          have hN2_card : N₂.card = deg2 E'' true (root2 hEsub π t₂) := by
            unfold deg2
            refine Finset.card_bij (fun x _ => (x.val, (root2 hEsub π t₂).val)) ?_ ?_ ?_
            · intro x hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩
            · intro _ _ _ _ h; exact Subtype.ext (Prod.mk.inj h).1
            · intro e he
              obtain ⟨heE, hs⟩ := Finset.mem_filter.mp he
              refine ⟨⟨e.1, (Finset.mem_product.mp (hEsub heE)).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hpair : (e.1, (root2 hEsub π t₂).val) = e := Prod.ext rfl hs.symm
                  rwa [hpair]⟩, ?_⟩
              exact Prod.ext rfl hs.symm
          rw [hN2_card]; unfold mu2
          have hdR : (deg2 E'' true (root2 hEsub π t₂) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
          field_simp
      rw [heq]; exact ih true σ₂
    -- Combine `B_r`, `B_1`, `B_2` via union bound.
    have hunion (X Y : Finset (RawTree2 W₁ W₂ k j (l + 1))) :
        ∑ t ∈ X ∪ Y, prob2Cond hEsub π t ≤
          (∑ t ∈ X, prob2Cond hEsub π t) + ∑ t ∈ Y, prob2Cond hEsub π t := by
      have h := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := prob2Cond hEsub π)
      have hi : 0 ≤ ∑ t ∈ X ∩ Y, prob2Cond hEsub π t := Finset.sum_nonneg fun t _ => hnn t
      linarith
    have hsum_le : ∑ t ∈ B, prob2Cond hEsub π t ≤
        (∑ t ∈ B_r, prob2Cond hEsub π t) + (∑ t ∈ B_1, prob2Cond hEsub π t) +
        (∑ t ∈ B_2, prob2Cond hEsub π t) := by
      calc ∑ t ∈ B, prob2Cond hEsub π t
          ≤ ∑ t ∈ B_r ∪ (B_1 ∪ B_2), prob2Cond hEsub π t :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun t _ _ => hnn t
        _ ≤ (∑ t ∈ B_r, prob2Cond hEsub π t) + ∑ t ∈ B_1 ∪ B_2, prob2Cond hEsub π t :=
            hunion _ _
        _ ≤ _ := by linarith [hunion B_1 B_2]
    have hcnt : (1 : ℝ) + ((2 ^ (l + 1) - 1 : ℕ) : ℝ) + ((2 ^ (l + 1) - 1 : ℕ) : ℝ) =
        ((2 ^ (l + 2) - 1 : ℕ) : ℝ) := by
      have hleft : 1 ≤ 2 ^ (l + 1) := Nat.one_le_pow (l + 1) 2 (by decide)
      have hl_eq : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := pow_succ' 2 (l + 1)
      have hnat : 1 + (2 ^ (l + 1) - 1) + (2 ^ (l + 1) - 1) = 2 ^ (l + 2) - 1 := by omega
      exact_mod_cast hnat
    nlinarith [hsum_le, hBr, hB1, hB2, hcnt]

end Tree2Defs

end TripleSums
