/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.WeakLetters

/-!
We repeat the separation and absorption argument until the remaining alphabet satisfies the
required separation bound. (Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section

section OuterCleaning

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]

/-- Clean terminal output of the two-pool cleaning loop. -/
structure CleanState (G : Type) [AddCommGroup G] [DecidableEq G] [Finite G]
    (A : Finset G) (d V_max d_ss tau_pair tau_weak : ℕ) where
  /-- Alphabet of the current cover. -/
  V : Finset G
  /-- Generators of the first error set. -/
  D₀ : Finset G
  /-- Generators of the second error set. -/
  S₁ : Finset G
  /-- Radius of the signed ball on `D₀`. -/
  R₀ : ℕ
  /-- Radius of the signed ball on `S₁`. -/
  R₁ : ℕ
  h0V : (0 : G) ∈ V
  hV_le : V.card ≤ V_max
  hcov : A ⊆ (V + V) + (signedBall R₀ D₀ + signedBall R₁ S₁)
  /-- Nested matching data for shifts in five copies of the alphabet. -/
  suite : NestedMatchings V (signedBall R₀ D₀ + signedBall R₁ S₁) ∅ 6 (7 * d_ss ^ 7)
  /-- Letters set aside before testing the separation of the remaining pairs. -/
  pairSet : Finset G
  /-- Exceptional letters removed from `Y` before selecting neighbours. -/
  weakSet : Finset G
  /-- Letters outside the first exceptional set. -/
  Y : Finset G
  /-- Letters left after both exceptional sets have been removed. -/
  Y' : Finset G
  /-- Separated occupied neighbours for each letter of `Y'`. -/
  partners : G → Finset G
  h0B : (0 : G) ∈ pairSet
  hB_sub : pairSet ⊆ V
  hB_card : pairSet.card ≤ tau_pair + 1
  hY_eq : Y = V \ pairSet
  hU_sub : weakSet ⊆ Y
  hU_card : weakSet.card ≤ tau_pair
  hY'_eq : Y' = Y \ weakSet
  hiso : ∀ y ∈ Y, ∀ v ∈ V, y ≠ v →
    y - v ∉ signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * R₀)
        (groupFractions D₀ (6 ^ d)) +
      signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * (R₁ + 1))
        (groupFractions (S₁ ∪ suite.P₃) (6 ^ d))
  hZy_sub : ∀ y ∈ Y', partners y ⊆ V
  hZy_card : ∀ y ∈ Y', tau_weak ≤ (partners y).card
  hZy_occ : ∀ y ∈ Y', ∀ z ∈ partners y,
    (A ∩ ((signedBall R₀ D₀ + signedBall R₁ S₁).image fun e => y + z + e)).Nonempty
  hZy_sep : ∀ y ∈ Y', ∀ z₁ ∈ partners y, ∀ z₂ ∈ partners y, z₁ ≠ z₂ →
    z₁ - z₂ ∉ (3 * V_max) • ((r3 6) • (signedBall R₀ D₀ + signedBall R₁ S₁) +
      signedBall (r3 6) suite.P₃)

/-- Build a `CleanState` once both `B_raw.card ≤ tau_pair` and `weakSet.card ≤ tau_pair`. -/
private def mkCleanState {A V D₀ S₁ : Finset G} {d V_max d_ss tau_pair tau_weak R₀ R₁ : ℕ}
    (h0V : (0 : G) ∈ V) (hVle : V.card ≤ V_max)
    (hcov : A ⊆ (V + V) + (signedBall R₀ D₀ + signedBall R₁ S₁))
    (suite : NestedMatchings V (signedBall R₀ D₀ + signedBall R₁ S₁) ∅ 6 (7 * d_ss ^ 7))
    (B_raw : Finset G) (hBraw_def : B_raw = V.filter fun v => ∃ w ∈ V, w ≠ v ∧
      v - w ∈ signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * R₀)
        (groupFractions D₀ (6 ^ d)) +
      signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * (R₁ + 1))
        (groupFractions (S₁ ∪ suite.P₃) (6 ^ d)))
    (hBraw_le : B_raw.card ≤ tau_pair)
    (partners : G → Finset G)
    (hZy_occ_sub : ∀ y, partners y ⊆ V.filter fun z =>
      (A ∩ ((signedBall R₀ D₀ + signedBall R₁ S₁).image fun e => y + z + e)).Nonempty)
    (hZy_sep_all : ∀ y, ∀ a ∈ partners y, ∀ b ∈ partners y, a ≠ b →
      a - b ∉ (3 * V_max) • ((r3 6) • (signedBall R₀ D₀ + signedBall R₁ S₁) +
        signedBall (r3 6) suite.P₃))
    (hUweak_le : ((V \ insert 0 B_raw).filter fun y =>
      (partners y).card < tau_weak).card ≤ tau_pair) :
    CleanState G A d V_max d_ss tau_pair tau_weak :=
  let pairSet := insert 0 B_raw
  let Y := V \ pairSet
  let weakSet := Y.filter fun y => (partners y).card < tau_weak
  { V := V, D₀ := D₀, S₁ := S₁, R₀ := R₀, R₁ := R₁,
    h0V := h0V, hV_le := hVle, hcov := hcov, suite := suite,
    pairSet := pairSet, weakSet := weakSet, Y := Y, Y' := Y \ weakSet, partners := partners,
    h0B := mem_insert_self 0 B_raw,
    hB_sub := insert_subset h0V (by rw [hBraw_def]; exact filter_subset _ _),
    hB_card := (card_insert_le 0 B_raw).trans (Nat.add_le_add_right hBraw_le 1),
    hY_eq := rfl, hU_sub := filter_subset _ _, hU_card := hUweak_le, hY'_eq := rfl,
    hiso := fun y hy v hv hne hmem => by
      have hyV : y ∈ V := (mem_sdiff.mp hy).1
      have hyNotB : y ∉ pairSet := (mem_sdiff.mp hy).2
      exact hyNotB (mem_insert_of_mem
        (by rw [hBraw_def]; exact mem_filter.mpr ⟨hyV, v, hv, hne.symm, hmem⟩)),
    hZy_sub := fun y _ => (hZy_occ_sub y).trans (filter_subset _ _),
    hZy_card := fun y hy => by
      have hyY : y ∈ Y := (mem_sdiff.mp hy).1
      have hyNotU : y ∉ weakSet := (mem_sdiff.mp hy).2
      by_contra hlt; push Not at hlt
      exact hyNotU (mem_filter.mpr ⟨hyY, hlt⟩),
    hZy_occ := fun y _ z hz => (mem_filter.mp (hZy_occ_sub y hz)).2,
    hZy_sep := fun y _ => hZy_sep_all y }

/-- `outer_cleaning_loop`. Runs the two-pool packing + weak-absorption cleaning loop for at
most `fuel` rounds (terminating whenever `V.card < (fuel + 1) * ((tau_pair - 1) / 2)`),
returning EITHER a cyclic orbit in a cheap two-pool linear dilate OR a `CleanState` with
explicit geometric bounds on `D₀.card`, `S₁.card`, `R₀`, `R₁`, and `suite.P₃.card`. -/
theorem outer_cleaning_loop
    (A : Finset G) (hU32 : Uniform A 3 2)
    (d V_max c_ss d_ss q_ss tau_pair tau_weak U_stop T_abs : ℕ)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    (hc_pos : 0 < c_ss) (hd_pos : 0 < d_ss)
    (hVmax_cd : V_max ≤ c_ss * d_ss)
    (hVmax_q : V_max ^ 11 * d_ss ^ 7 < 4 ^ q_ss)
    (htau3 : 3 ≤ tau_pair)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hfloor_stop : 24 ≤ absEta r * (U_stop : ℝ))
    (hTabs_dec : (1 - absContractRate) ^ T_abs * ((V_max * tau_weak : ℕ) :
      ℝ) ≤ (U_stop : ℝ)) :
    let k_den := 6 ^ d
    let L_sep := max (684 * 42 ^ d) (4 * (V_max + 1) * 171)
    let R_mult := 13 ^ T_abs * (4 * L_sep + 1)
    let markCost : ℝ :=
      (28 * (q_ss * (2 * c_ss)) : ℕ) +
      (T_abs : ℝ) * markBudget r V_max (V_max * tau_weak) + (U_stop : ℝ)
    let step_drop := (tau_pair - 1) / 2
    ∀ (fuel : ℕ) (V D₀ S₁ : Finset G) (R₀ R₁ : ℕ),
      (0 : G) ∈ V → V.card ≤ V_max → V.card < (fuel + 1) * step_drop →
      A ⊆ (V + V) + (signedBall R₀ D₀ + signedBall R₁ S₁) →
      (∃ D₀' S₁' : Finset G, ∃ R₀' R₁' : ℕ,
        D₀'.card ≤ k_den ^ fuel * D₀.card ∧
        (S₁'.card : ℝ) ≤ (k_den : ℝ) ^ fuel * ((S₁.card : ℝ) +
          (fuel : ℝ) * markCost) ∧
        R₀' ≤ R_mult ^ fuel * R₀ ∧
        R₁' ≤ (2 * R_mult) ^ fuel * (R₁ + 5) ∧
        HasCyclicOrbit A D₀' S₁' R₀' R₁') ∨
      (∃ st : CleanState G A d V_max d_ss tau_pair tau_weak,
        st.D₀.card ≤ k_den ^ fuel * D₀.card ∧
        (st.S₁.card : ℝ) ≤ (k_den : ℝ) ^ fuel * ((S₁.card : ℝ) +
          (fuel : ℝ) * markCost) ∧
        st.R₀ ≤ R_mult ^ fuel * R₀ ∧
        st.R₁ ≤ (2 * R_mult) ^ fuel * (R₁ + 5) ∧
        st.suite.P₃.card ≤ 28 * (q_ss * (2 * c_ss))) := by
  intro k_den L_sep R_mult markCost step_drop fuel
  have hk_ge1 : 1 ≤ k_den := Nat.one_le_pow d 6 (by decide)
  have hP_gt1 : 1 < (Nat.card G).minFac := by
    have : 1 < k_den := one_lt_pow₀ (by decide) hd.ne'
    omega
  have hRmult_ge1 : 1 ≤ R_mult :=
    Nat.mul_pos (pow_pos (by decide) _) (by omega)
  have hM_nn : 0 ≤ markCost := by
    dsimp only [markCost]
    have hmarkBudget_n_left := markBudget_nonneg (r := r) V_max (V_max * tau_weak)
    positivity
  have hstep_pos : 1 ≤ step_drop := by dsimp [step_drop]; omega
  have hstep_le : step_drop ≤ tau_pair := by dsimp [step_drop]; omega
  have hr3_6 : r3 6 = 171 := (r_chain_mono 6).2.2.2.2.2.2
  induction fuel with
  | zero =>
    intro V D₀ S₁ R₀ R₁ h0V hVle hVlt hcov
    let errors := signedBall R₀ D₀ + signedBall R₁ S₁
    have h0E : (0 : G) ∈ errors := zero_mem_twoPoolBall D₀ S₁ R₀ R₁
    have hsymE : ∀ x ∈ errors, -x ∈ errors := fun _ hx => neg_mem_twoPoolBall hx
    obtain ⟨suite, hP3_card⟩ := exists_nested_matchings V errors ∅ h0E hsymE h0V (r₀ := 6)
      (hVle.trans hVmax_cd) hc_pos hd_pos
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hVle 11)) hVmax_q)
    simp only [card_empty, zero_add] at hP3_card
    let D₀_next := groupFractions D₀ k_den
    let S₁_pack := groupFractions (S₁ ∪ suite.P₃) k_den
    let D_star := signedBall (L_sep * R₀) D₀_next + signedBall (L_sep * (R₁ + 1)) S₁_pack
    let B_raw := V.filter fun v => ∃ w ∈ V, w ≠ v ∧ v - w ∈ D_star
    let F₃ := (r3 6) • errors + signedBall (r3 6) suite.P₃
    have h0F3 : (0 : G) ∈ F₃ := by
      simpa using add_mem_add (zero_mem_nsmul_of_zero h0E (r3 6))
        (zero_mem_signedBall (r3 6) suite.P₃)
    have hsymF3 : ∀ x ∈ F₃, -x ∈ F₃ := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
      rw [neg_add]
      exact add_mem_add (neg_mem_nsmul_of_symm hsymE ha) (neg_mem_signedBall hb)
    let B_sep := (3 * V_max) • F₃
    have h0Bs : (0 : G) ∈ B_sep := zero_mem_nsmul_of_zero h0F3 _
    have hsymBs : ∀ x ∈ B_sep, -x ∈ B_sep := fun _ hx => neg_mem_nsmul_of_symm hsymF3 hx
    let Occ (y : G) : Finset G :=
      V.filter fun z => (A ∩ (errors.image fun e => y + z + e)).Nonempty
    have hZ_ex (y : G) : ∃ Z ⊆ Occ y, (∀ a ∈ Z, ∀ b ∈ Z,
      a ≠ b → a - b ∉ B_sep) ∧
        Occ y ⊆ Z + B_sep := exists_max_sep_subset (Occ y) B_sep h0Bs hsymBs
    choose partners hZy_sub_occ hZy_sep_all _ using hZ_ex
    have hBraw_le : B_raw.card ≤ tau_pair := by
      have hcardB_le : B_raw.card ≤ V.card := card_le_card (filter_subset _ _)
      omega
    have hUweak_le :
        ((V \ insert 0 B_raw).filter fun y => (partners y).card < tau_weak).card ≤ tau_pair := by
      have hcard := (card_le_card (filter_subset (fun y => (partners y).card < tau_weak)
        (V \ insert 0 B_raw))).trans (card_le_card sdiff_subset)
      omega
    right
    exact ⟨mkCleanState h0V hVle hcov suite B_raw rfl hBraw_le partners
        hZy_sub_occ hZy_sep_all hUweak_le,
      by simp [mkCleanState], by simp [mkCleanState], by simp [mkCleanState],
      by simp [mkCleanState], hP3_card⟩
  | succ fuel ih =>
    intro V D₀ S₁ R₀ R₁ h0V hVle hVlt hcov
    let errors := signedBall R₀ D₀ + signedBall R₁ S₁
    have h0E : (0 : G) ∈ errors := zero_mem_twoPoolBall D₀ S₁ R₀ R₁
    have hsymE : ∀ x ∈ errors, -x ∈ errors := fun _ hx => neg_mem_twoPoolBall hx
    obtain ⟨suite, hP3_card⟩ := exists_nested_matchings V errors ∅ h0E hsymE h0V (r₀ := 6)
      (hVle.trans hVmax_cd) hc_pos hd_pos
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hVle 11)) hVmax_q)
    simp only [card_empty, zero_add] at hP3_card
    let D₀_next := groupFractions D₀ k_den
    let S₁_pack := groupFractions (S₁ ∪ suite.P₃) k_den
    let D_star := signedBall (L_sep * R₀) D₀_next + signedBall (L_sep * (R₁ + 1)) S₁_pack
    have h0Ds : (0 : G) ∈ D_star := zero_mem_twoPoolBall _ _ _ _
    have hsymDs : ∀ x ∈ D_star, -x ∈ D_star := fun _ hx => neg_mem_twoPoolBall hx
    let B_raw := V.filter fun v => ∃ w ∈ V, w ≠ v ∧ v - w ∈ D_star
    -- Helper lifting inductive bounds from `fuel` to `fuel + 1` given one-step growth bounds.
    have hstep_lift : ∀ (D₀₁ S₁₁ : Finset G) (R₀₁ R₁₁ : ℕ),
        D₀₁.card ≤ k_den * D₀.card →
        (S₁₁.card : ℝ) ≤ (k_den : ℝ) * ((S₁.card : ℝ) + markCost) →
        R₀₁ ≤ R_mult * R₀ →
        R₁₁ + 5 ≤ 2 * R_mult * (R₁ + 5) →
        ∀ (D₀' S₁' : Finset G) (R₀' R₁' : ℕ),
          D₀'.card ≤ k_den ^ fuel * D₀₁.card →
          (S₁'.card : ℝ) ≤ (k_den : ℝ) ^ fuel * ((S₁₁.card :
            ℝ) + (fuel : ℝ) * markCost) →
          R₀' ≤ R_mult ^ fuel * R₀₁ →
          R₁' ≤ (2 * R_mult) ^ fuel * (R₁₁ + 5) →
          D₀'.card ≤ k_den ^ (fuel + 1) * D₀.card ∧
          (S₁'.card : ℝ) ≤
            (k_den : ℝ) ^ (fuel + 1) * ((S₁.card : ℝ) + ((fuel + 1 :
              ℕ) : ℝ) * markCost) ∧
          R₀' ≤ R_mult ^ (fuel + 1) * R₀ ∧
          R₁' ≤ (2 * R_mult) ^ (fuel + 1) * (R₁ + 5) := by
      intro D₀₁ S₁₁ R₀₁ R₁₁ hD1 hS1 hR01 hR11 D₀' S₁'
        R₀' R₁' hD' hS' hR0' hR1'
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc D₀'.card ≤ k_den ^ fuel * (k_den * D₀.card) :=
              hD'.trans (Nat.mul_le_mul_left _ hD1)
          _ = k_den ^ (fuel + 1) * D₀.card := by rw [pow_succ]; ring
      · have hk_r : (1 : ℝ) ≤ (k_den : ℝ) := by exact_mod_cast hk_ge1
        have hkf_nn : (0 : ℝ) ≤ (k_den : ℝ) ^ fuel := by positivity
        have hcardS₁₁_le : (S₁₁.card : ℝ) + (fuel : ℝ) * markCost ≤
            (k_den : ℝ) * ((S₁.card : ℝ) + ((fuel + 1 : ℕ) : ℝ) * markCost) := by
          have hfM : (fuel : ℝ) * markCost ≤ (k_den : ℝ) * ((fuel : ℝ) * markCost) :=
            le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hM_nn) hk_r
          have hcast : ((fuel + 1 : ℕ) : ℝ) * markCost = (fuel : ℝ) *
            markCost + markCost := by
            push_cast; ring
          rw [hcast]
          have hring :
              (k_den : ℝ) * ((S₁.card : ℝ) + ((fuel : ℝ) * markCost + markCost)) =
                (k_den : ℝ) * ((S₁.card : ℝ) + markCost) +
                  (k_den : ℝ) * ((fuel : ℝ) * markCost) := by ring
          linarith only [hS1, hfM, hring]
        calc (S₁'.card : ℝ)
            ≤ (k_den : ℝ) ^ fuel *
                ((k_den : ℝ) * ((S₁.card : ℝ) + ((fuel + 1 : ℕ) : ℝ) * markCost)) :=
              hS'.trans (mul_le_mul_of_nonneg_left hcardS₁₁_le hkf_nn)
          _ = (k_den : ℝ) ^ (fuel + 1) *
                ((S₁.card : ℝ) + ((fuel + 1 : ℕ) : ℝ) * markCost) := by
              rw [pow_succ]; ring
      · calc R₀' ≤ R_mult ^ fuel * (R_mult * R₀) := hR0'.trans (Nat.mul_le_mul_left _ hR01)
          _ = R_mult ^ (fuel + 1) * R₀ := by rw [pow_succ]; ring
      · calc R₁' ≤ (2 * R_mult) ^ fuel * (2 * R_mult * (R₁ + 5)) :=
              hR1'.trans (Nat.mul_le_mul_left _ hR11)
          _ = (2 * R_mult) ^ (fuel + 1) * (R₁ + 5) := by rw [pow_succ]; ring
    let separatedOrCyclic : Prop :=
      (∃ D₀' S₁' : Finset G, ∃ R₀' R₁' : ℕ,
        D₀'.card ≤ k_den ^ (fuel + 1) * D₀.card ∧
        (S₁'.card : ℝ) ≤ (k_den : ℝ) ^ (fuel + 1) * ((S₁.card : ℝ) +
          ((fuel + 1 : ℕ) : ℝ) * markCost) ∧
        R₀' ≤ R_mult ^ (fuel + 1) * R₀ ∧
        R₁' ≤ (2 * R_mult) ^ (fuel + 1) * (R₁ + 5) ∧
        HasCyclicOrbit A D₀' S₁' R₀' R₁') ∨
      (∃ st : CleanState G A d V_max d_ss tau_pair tau_weak,
        st.D₀.card ≤ k_den ^ (fuel + 1) * D₀.card ∧
        (st.S₁.card : ℝ) ≤ (k_den : ℝ) ^ (fuel + 1) * ((S₁.card : ℝ) +
          ((fuel + 1 : ℕ) : ℝ) * markCost) ∧
        st.R₀ ≤ R_mult ^ (fuel + 1) * R₀ ∧
        st.R₁ ≤ (2 * R_mult) ^ (fuel + 1) * (R₁ + 5) ∧
        st.suite.P₃.card ≤ 28 * (q_ss * (2 * c_ss)))
    have repack (hpack : tau_pair < B_raw.card) : separatedOrCyclic := by
      obtain ⟨V_next, h0Vn, hVn_sub, _, hVV_cov, hVn_card⟩ :=
        extend_two_pool_packing V D_star h0Ds hsymDs
      have hVn_subV : V_next ⊆ V := by
        simpa [insert_eq_of_mem h0V] using hVn_sub
      have hVn_le : V_next.card ≤ V_max := (card_le_card hVn_subV).trans hVle
      have hVn_drop : V_next.card + step_drop ≤ V.card := by
        dsimp only [B_raw, step_drop] at hpack hVn_card ⊢; omega
      have hVn_lt : V_next.card < (fuel + 1) * step_drop := by
        have : (fuel + 1 + 1) * step_drop = (fuel + 1) * step_drop + step_drop := by ring
        omega
      let R₀_1 := (4 * L_sep + 1) * R₀
      let R₁_1 := (4 * L_sep + 1) * (R₁ + 1)
      have hcov_next :
          A ⊆ (V_next + V_next) + (signedBall R₀_1 D₀_next +
            signedBall R₁_1 S₁_pack) := by
        intro a ha
        obtain ⟨vv, hvv, e, heE, rfl⟩ := mem_add.mp (hcov ha)
        obtain ⟨vv', hvv', d4, hd4, rfl⟩ := mem_add.mp (hVV_cov hvv)
        rw [nsmul_twoPoolBall] at hd4
        obtain ⟨d₀, hd₀, d₁, hd₁, rfl⟩ := mem_add.mp hd4
        obtain ⟨e₀, he₀, e₁, he₁, rfl⟩ := mem_add.mp heE
        have he₀' : e₀ ∈ signedBall R₀ D₀_next :=
          signedBall_subset_signedBall (groupFractions_subset_self D₀ hk_ge1 hP_gt1) he₀
        have he₁' : e₁ ∈ signedBall (R₁ + 1) S₁_pack :=
          signedBall_subset_signedBall
            (subset_union_left.trans (groupFractions_subset_self _ hk_ge1 hP_gt1))
            (signedBall_mono_radius (by omega) S₁ he₁)
        rw [show vv' + (d₀ + d₁) + (e₀ + e₁) = vv' + ((d₀ +
          e₀) + (d₁ + e₁)) by abel]
        refine add_mem_add hvv' (add_mem_add ?_ ?_)
        · have h := signedBall_add_mem hd₀ he₀'
          rwa [show 4 * (L_sep * R₀) + R₀ = R₀_1 by dsimp [R₀_1]; ring] at h
        · have h := signedBall_add_mem hd₁ he₁'
          rwa [show 4 * (L_sep * (R₁ + 1)) + (R₁ + 1) = R₁_1 by dsimp [R₁_1]; ring] at h
      have hD1 : D₀_next.card ≤ k_den * D₀.card := card_groupFractions_le D₀ k_den
      have hS1 : (S₁_pack.card : ℝ) ≤ (k_den : ℝ) * ((S₁.card : ℝ) + markCost) := by
        have hcardS₁_le : S₁_pack.card ≤ k_den * (S₁.card + 28 * (q_ss * (2 * c_ss))) :=
          (card_groupFractions_le _ _).trans (Nat.mul_le_mul_left k_den
            ((card_union_le S₁ suite.P₃).trans (Nat.add_le_add_left hP3_card S₁.card)))
        have h1r : (S₁_pack.card : ℝ) ≤
            (k_den : ℝ) * ((S₁.card : ℝ) + ((28 * (q_ss * (2 * c_ss)) : ℕ) : ℝ)) := by
          exact_mod_cast hcardS₁_le
        have hq_le : ((28 * (q_ss * (2 * c_ss)) : ℕ) : ℝ) ≤ markCost := by
          dsimp only [markCost]
          have hnn := markBudget_nonneg (r := r) V_max (V_max * tau_weak)
          have : 0 ≤ (T_abs : ℝ) * markBudget r V_max (V_max *
            tau_weak) + (U_stop : ℝ) := by
            positivity
          linarith only [this]
        exact h1r.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq_le) (Nat.cast_nonneg _))
      have hR01 : R₀_1 ≤ R_mult * R₀ :=
        Nat.mul_le_mul_right R₀ (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
      have hR11 : R₁_1 + 5 ≤ 2 * R_mult * (R₁ + 5) := by
        have hL1 : 1 ≤ 4 * L_sep + 1 := by omega
        have hstep : 4 * L_sep + 1 ≤ R_mult := by
          dsimp only [R_mult]
          exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        calc R₁_1 + 5 = (4 * L_sep + 1) * (R₁ + 1) + 5 := rfl
          _ ≤ (4 * L_sep + 1) * (R₁ + 1) + (4 * L_sep + 1) * 5 :=
            Nat.add_le_add_left (by nlinarith only [hL1]) _
          _ = (4 * L_sep + 1) * (R₁ + 6) := by ring
          _ ≤ R_mult * (2 * (R₁ + 5)) := Nat.mul_le_mul hstep (by omega)
          _ = 2 * R_mult * (R₁ + 5) := by ring
      rcases ih V_next D₀_next S₁_pack R₀_1 R₁_1 h0Vn hVn_le hVn_lt hcov_next with
        ⟨D₀', S₁', R₀', R₁', hD', hS', hR0', hR1', horb⟩ |
        ⟨st, hD', hS', hR0', hR1', hP3'⟩
      · left
        have ⟨a, b, c, d⟩ := hstep_lift D₀_next S₁_pack R₀_1 R₁_1 hD1 hS1 hR01 hR11
          D₀' S₁' R₀' R₁' hD' hS' hR0' hR1'
        exact ⟨D₀', S₁', R₀', R₁', a, b, c, d, horb⟩
      · right
        have ⟨a, b, c, d⟩ := hstep_lift D₀_next S₁_pack R₀_1 R₁_1 hD1 hS1 hR01 hR11
          st.D₀ st.S₁ st.R₀ st.R₁ hD' hS' hR0' hR1'
        exact ⟨st, a, b, c, d, hP3'⟩
    have prune (hpack : ¬ tau_pair < B_raw.card) : separatedOrCyclic := by
      have hBraw_le : B_raw.card ≤ tau_pair := by omega
      let pairSet := insert 0 B_raw
      let Y := V \ pairSet
      let F₃ := (r3 6) • errors + signedBall (r3 6) suite.P₃
      have h0F3 : (0 : G) ∈ F₃ := by
        simpa using add_mem_add (zero_mem_nsmul_of_zero h0E (r3 6))
          (zero_mem_signedBall (r3 6) suite.P₃)
      have hsymF3 : ∀ x ∈ F₃, -x ∈ F₃ := by
        intro x hx
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
        rw [neg_add]
        exact add_mem_add (neg_mem_nsmul_of_symm hsymE ha) (neg_mem_signedBall hb)
      let B_sep := (3 * V_max) • F₃
      have h0Bs : (0 : G) ∈ B_sep := zero_mem_nsmul_of_zero h0F3 _
      have hsymBs : ∀ x ∈ B_sep, -x ∈ B_sep := fun _ hx => neg_mem_nsmul_of_symm hsymF3 hx
      let Occ (y : G) : Finset G :=
        V.filter fun z => (A ∩ (errors.image fun e => y + z + e)).Nonempty
      have hZ_ex (y : G) : ∃ Z ⊆ Occ y, (∀ a ∈ Z, ∀ b ∈ Z,
        a ≠ b → a - b ∉ B_sep) ∧
          Occ y ⊆ Z + B_sep := exists_max_sep_subset (Occ y) B_sep h0Bs hsymBs
      choose partners hZy_sub_occ hZy_sep_all hZy_cov using hZ_ex
      let weakSet := Y.filter fun y => (partners y).card < tau_weak
      by_cases hweak : tau_pair < weakSet.card
      · -- Branch 2a: absorb `weakSet` via `weak_absorption_loop` and restart.
        let V_next := V \ weakSet
        have hU_subV : weakSet ⊆ V := (filter_subset _ _).trans sdiff_subset
        have h0Vn : (0 : G) ∈ V_next := by
          refine mem_sdiff.mpr ⟨h0V, fun h0U => ?_⟩
          have h0Y : (0 : G) ∈ Y := (mem_filter.mp h0U).1
          exact (mem_sdiff.mp h0Y).2 (mem_insert_self 0 B_raw)
        have hVn_le : V_next.card ≤ V_max := (card_le_card sdiff_subset).trans hVle
        have hVn_drop : V_next.card + step_drop ≤ V.card := by
          have hsd := card_sdiff_add_card_eq_card hU_subV
          dsimp only [V_next] at hsd ⊢; omega
        have hVn_lt : V_next.card < (fuel + 1) * step_drop := by
          have : (fuel + 1 + 1) * step_drop = (fuel + 1) * step_drop + step_drop := by ring
          omega
        let U : Finset G := weakSet.biUnion fun y => (partners y).image fun z => y + z
        have hU_card : U.card ≤ V_max * tau_weak := by
          calc
            U.card ≤ weakSet.card * tau_weak :=
              card_biUnion_le_card_mul _ _ tau_weak fun y hy =>
                card_image_le.trans (le_of_lt (mem_filter.mp hy).2)
            _ ≤ V_max * tau_weak := Nat.mul_le_mul_right _ ((card_le_card hU_subV).trans hVle)
        let S₁_in := S₁ ∪ suite.P₃
        let R₀_in := L_sep * R₀
        let R₁_in := L_sep * (R₁ + 1)
        let F_in := signedBall R₀_in D₀ + signedBall R₁_in S₁_in
        have hE_in : errors ⊆ F_in := by
          have hL1 : 1 ≤ L_sep := by dsimp [L_sep]; omega
          exact twoPoolBall_mono Subset.rfl subset_union_left
            (Nat.le_mul_of_pos_left R₀ hL1) (by dsimp only [R₁_in]; nlinarith only [hL1])
        have hBE_in : B_sep + errors ⊆ F_in := by
          intro x hx
          obtain ⟨b, hb, e, he, rfl⟩ := mem_add.mp hx
          have hB_exp :
              B_sep = (3 * V_max * r3 6) • errors + signedBall (3 * V_max * r3 6) suite.P₃ := by
            dsimp only [B_sep, F₃]
            rw [nsmul_add, ← mul_nsmul, mul_comm (r3 6), signedBall_nsmul]
          rw [hB_exp] at hb
          obtain ⟨be, hbe, bp, hbp, rfl⟩ := mem_add.mp hb
          have hsum_e : be + e ∈ (3 * V_max * r3 6 + 1) • errors := by
            rw [add_nsmul, one_nsmul]; exact add_mem_add hbe he
          rw [nsmul_twoPoolBall] at hsum_e
          obtain ⟨e₀, he₀, e₁, he₁, hsum_eq⟩ := mem_add.mp hsum_e
          have hcoef : 3 * V_max * r3 6 + 1 ≤ L_sep := by
            have : 4 * (V_max + 1) * 171 ≤ L_sep := le_max_right _ _
            rw [hr3_6]; omega
          have hrew : be + bp + e = e₀ + (e₁ + bp) := by
            calc be + bp + e = (be + e) + bp := by abel
              _ = (e₀ + e₁) + bp := by rw [← hsum_eq]
              _ = e₀ + (e₁ + bp) := by abel
          rw [hrew]
          refine add_mem_add (signedBall_mono_radius (Nat.mul_le_mul_right
            R₀ hcoef) D₀ he₀) ?_
          have he₁' : e₁ ∈ signedBall ((3 * V_max * r3 6 + 1) * R₁) S₁_in :=
            signedBall_subset_signedBall subset_union_left he₁
          have hbp' : bp ∈ signedBall (3 * V_max * r3 6) S₁_in :=
            signedBall_subset_signedBall subset_union_right hbp
          have htot := signedBall_add_mem he₁' hbp'
          exact signedBall_mono_radius (by
            have : (3 * V_max * r3 6 + 1) * R₁ + 3 * V_max * r3 6 ≤
                (3 * V_max * r3 6 + 1) * (R₁ + 1) := by ring_nf; omega
            exact this.trans (Nat.mul_le_mul_right (R₁ + 1) hcoef)) S₁_in htot
        have hcov_in : A ⊆ ((V_next + V_next) + F_in) ∪ (U + F_in) := by
          intro a ha
          obtain ⟨vv, hvv, e, heE, ha_eq⟩ := mem_add.mp (hcov ha)
          obtain ⟨v₁, hv₁V, v₂, hv₂V, rfl⟩ := mem_add.mp hvv
          by_cases hmarkBudget_n_left : v₁ ∈ weakSet
          · have hv₂_occ : v₂ ∈ Occ v₁ :=
              mem_filter.mpr ⟨hv₂V, ⟨a, mem_inter.mpr ⟨ha,
                mem_image.mpr ⟨e, heE, ha_eq⟩⟩⟩⟩
            obtain ⟨z, hzZ, b, hbB, hv₂_eq⟩ := mem_add.mp (hZy_cov v₁ hv₂_occ)
            have huU : v₁ + z ∈ U :=
              mem_biUnion.mpr ⟨v₁, hmarkBudget_n_left, mem_image_of_mem _ hzZ⟩
            refine mem_union_right _ ?_
            rw [← ha_eq, ← hv₂_eq, show v₁ + (z + b) + e = (v₁ + z) + (b + e) by abel]
            exact add_mem_add huU (hBE_in (add_mem_add hbB heE))
          · by_cases hq_le : v₂ ∈ weakSet
            · have hv₁_occ : v₁ ∈ Occ v₂ :=
                mem_filter.mpr ⟨hv₁V, ⟨a, mem_inter.mpr ⟨ha,
                  mem_image.mpr ⟨e, heE, by rw [add_comm v₂ v₁]; exact ha_eq⟩⟩⟩⟩
              obtain ⟨z, hzZ, b, hbB, hv₁_eq⟩ := mem_add.mp (hZy_cov v₂ hv₁_occ)
              have huU : v₂ + z ∈ U :=
                mem_biUnion.mpr ⟨v₂, hq_le, mem_image_of_mem _ hzZ⟩
              refine mem_union_right _ ?_
              rw [← ha_eq, ← hv₁_eq, show z + b + v₂ + e = (v₂ + z) + (b + e) by abel]
              exact add_mem_add huU (hBE_in (add_mem_add hbB heE))
            · refine mem_union_left _ ?_
              rw [← ha_eq]
              exact add_mem_add
                (add_mem_add (mem_sdiff.mpr ⟨hv₁V,
                  hmarkBudget_n_left⟩) (mem_sdiff.mpr ⟨hv₂V,
                  hq_le⟩))
                (hE_in heE)
        have hUdec : (1 - absContractRate) ^ T_abs * (U.card : ℝ) ≤ (U_stop : ℝ) := by
          have hnn : 0 ≤ (1 - absContractRate) ^ T_abs :=
            pow_nonneg (by linarith [absContractRate_le_half]) T_abs
          have hcast : (U.card : ℝ) ≤ ((V_max * tau_weak : ℕ) :
            ℝ) := by exact_mod_cast hU_card
          exact (mul_le_mul_of_nonneg_left hcast hnn).trans hTabs_dec
        rcases weak_absorption_loop A V_next D₀ h0Vn hU32 hr0 hr1 hfloor_stop (V_max * tau_weak)
            T_abs U S₁_in R₀_in R₁_in hU_card hUdec hcov_in with
          ⟨S₁', R₀', R₁', _, hR0', hR1', hSc', horb⟩ |
          ⟨S₁_1, R₀_1, R₁_1, _, hR0_1, hR1_1, hSc_1, hcov_1⟩
        · left
          refine ⟨D₀, S₁', R₀', R₁', ?_, ?_, ?_, ?_, horb⟩
          · exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
          · have hS1in :
                (S₁_in.card : ℝ) ≤ (S₁.card : ℝ) + ((28 * (q_ss *
                  (2 * c_ss)) : ℕ) : ℝ) := by
              exact_mod_cast
                (card_union_le S₁ suite.P₃).trans (Nat.add_le_add_left hP3_card S₁.card)
            have hstep_le' := markBudget_mono hr0 hVn_le (le_refl (V_max * tau_weak))
            have hT_le : (T_abs : ℝ) * markBudget r V_next.card (V_max * tau_weak) ≤
                (T_abs : ℝ) * markBudget r V_max (V_max * tau_weak) :=
              mul_le_mul_of_nonneg_left hstep_le' (Nat.cast_nonneg _)
            have hcardS₁_le : (S₁'.card : ℝ) ≤ (S₁.card : ℝ) + markCost := by
              dsimp only [markCost]
              linarith only [hSc', hS1in, hT_le, Nat.cast_nonneg (α := ℝ) U_stop]
            have hk1 : (1 : ℝ) ≤ (k_den : ℝ) ^ (fuel + 1) := by
              exact_mod_cast Nat.one_le_pow _ _ hk_ge1
            have hf1 : (1 : ℝ) ≤ ((fuel + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos fuel
            have hq_le :
                (S₁.card : ℝ) + markCost ≤ (S₁.card : ℝ) + ((fuel +
                  1 : ℕ) : ℝ) * markCost := by
              nlinarith only [hf1, hM_nn]
            exact hcardS₁_le.trans (hq_le.trans (le_mul_of_one_le_left
              (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hM_nn)) hk1))
          · have hR₀_le : R₀' ≤ R_mult * R₀ := by
              calc R₀' ≤ 13 ^ T_abs * (L_sep * R₀) := hR0'
                _ ≤ 13 ^ T_abs * ((4 * L_sep + 1) * R₀) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right R₀ (by omega))
                _ = R_mult * R₀ := by dsimp [R_mult]; ring
            exact hR₀_le.trans
              (Nat.mul_le_mul_right R₀ (le_self_pow₀ hRmult_ge1 (Nat.succ_ne_zero fuel)))
          · have hR₁_le : R₁' ≤ 2 * R_mult * (R₁ + 5) := by
              have hL1 : L_sep * (R₁ + 1) + 4 ≤ (4 * L_sep + 1) * (R₁ + 5) := by
                have hL : 1 ≤ L_sep := by dsimp [L_sep]; omega
                nlinarith only [hL]
              calc R₁' ≤ 13 ^ T_abs * (L_sep * (R₁ + 1) + 4) := hR1'
                _ ≤ 13 ^ T_abs * ((4 * L_sep + 1) * (R₁ + 5)) := Nat.mul_le_mul_left _ hL1
                _ = R_mult * (R₁ + 5) := by dsimp [R_mult]; ring
                _ ≤ 2 * R_mult * (R₁ + 5) := by
                  rw [show 2 * R_mult * (R₁ + 5) = 2 * (R_mult * (R₁ + 5)) by ring]; omega
            have h2R : 1 ≤ 2 * R_mult := by omega
            exact hR₁_le.trans
              (Nat.mul_le_mul_right (R₁ + 5) (le_self_pow₀ h2R (Nat.succ_ne_zero fuel)))
        · -- Full cover restored: recurse on `fuel`.
          have hD1 : D₀.card ≤ k_den * D₀.card := Nat.le_mul_of_pos_left _ hk_ge1
          have hS1 : (S₁_1.card : ℝ) ≤ (k_den : ℝ) * ((S₁.card : ℝ) + markCost) := by
            have hS1in :
                (S₁_in.card : ℝ) ≤ (S₁.card : ℝ) + ((28 * (q_ss *
                  (2 * c_ss)) : ℕ) : ℝ) := by
              exact_mod_cast
                (card_union_le S₁ suite.P₃).trans (Nat.add_le_add_left hP3_card S₁.card)
            have hT_le : (T_abs : ℝ) * markBudget r V_next.card (V_max * tau_weak) ≤
                (T_abs : ℝ) * markBudget r V_max (V_max * tau_weak) :=
              mul_le_mul_of_nonneg_left (markBudget_mono hr0 hVn_le le_rfl) (Nat.cast_nonneg _)
            have hcardS₁_le : (S₁_1.card : ℝ) ≤ (S₁.card : ℝ) + markCost := by
              dsimp only [markCost]; linarith only [hSc_1, hS1in, hT_le]
            exact hcardS₁_le.trans (le_mul_of_one_le_left (add_nonneg (Nat.cast_nonneg _) hM_nn)
              (by exact_mod_cast hk_ge1))
          have hR01 : R₀_1 ≤ R_mult * R₀ := by
            calc R₀_1 ≤ 13 ^ T_abs * (L_sep * R₀) := hR0_1
              _ ≤ 13 ^ T_abs * ((4 * L_sep + 1) * R₀) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right R₀ (by omega))
              _ = R_mult * R₀ := by dsimp [R_mult]; ring
          have hR11 : R₁_1 + 5 ≤ 2 * R_mult * (R₁ + 5) := by
            have hL1 : L_sep * (R₁ + 1) + 4 ≤ (4 * L_sep + 1) * (R₁ + 5) := by
              have hL : 1 ≤ L_sep := by dsimp [L_sep]; omega
              nlinarith only [hL]
            have hR₁_le : R₁_1 ≤ R_mult * (R₁ + 5) + 1 := by
              calc R₁_1 ≤ 13 ^ T_abs * (L_sep * (R₁ + 1) + 4) + 1 := hR1_1
                _ ≤ 13 ^ T_abs * ((4 * L_sep + 1) * (R₁ + 5)) + 1 :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left _ hL1) 1
                _ = R_mult * (R₁ + 5) + 1 := by dsimp [R_mult]; ring
            have hconst_le : 6 ≤ R_mult * (R₁ + 5) := by
              have hRm6 : 6 ≤ R_mult := by
                have hGrowthPos : 1 ≤ 13 ^ T_abs := Nat.one_le_pow _ _ (by decide)
                have hL : 684 ≤ L_sep := by
                  have hRadiusPos : 1 ≤ 42 ^ d := Nat.one_le_pow _ _ (by decide)
                  exact (by nlinarith only [hRadiusPos] : 684 ≤ 684 *
                    42 ^ d).trans (le_max_left _ _)
                dsimp only [R_mult]
                nlinarith only [hGrowthPos, hL]
              nlinarith only [hRm6]
            calc R₁_1 + 5 ≤ R_mult * (R₁ + 5) + 6 := by omega
              _ ≤ R_mult * (R₁ + 5) + R_mult * (R₁ + 5) := Nat.add_le_add_left hconst_le _
              _ = 2 * R_mult * (R₁ + 5) := by ring
          rcases ih V_next D₀ S₁_1 R₀_1 R₁_1 h0Vn hVn_le hVn_lt hcov_1 with
            ⟨D₀', S₁', R₀', R₁', hD', hS', hR0', hR1', horb⟩ |
            ⟨st, hD', hS', hR0', hR1', hP3'⟩
          · left
            have ⟨a, b, c, d⟩ := hstep_lift D₀ S₁_1 R₀_1 R₁_1 hD1 hS1 hR01 hR11
              D₀' S₁' R₀' R₁' hD' hS' hR0' hR1'
            exact ⟨D₀', S₁', R₀', R₁', a, b, c, d, horb⟩
          · right
            have ⟨a, b, c, d⟩ := hstep_lift D₀ S₁_1 R₀_1 R₁_1 hD1 hS1 hR01 hR11
              st.D₀ st.S₁ st.R₀ st.R₁ hD' hS' hR0' hR1'
            exact ⟨st, a, b, c, d, hP3'⟩
      · -- Branch 2b: `B_raw.card ≤ tau_pair` AND `weakSet.card ≤ tau_pair`: CLEAN TERMINATION.
        have hUweak_le : weakSet.card ≤ tau_pair := by omega
        right
        refine ⟨mkCleanState h0V hVle hcov suite B_raw rfl hBraw_le partners
            hZy_sub_occ hZy_sep_all hUweak_le,
          ?_, ?_, ?_, ?_, hP3_card⟩
        · exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
        · have hk1 : (1 : ℝ) ≤ (k_den : ℝ) ^ (fuel + 1) := by
            exact_mod_cast Nat.one_le_pow _ _ hk_ge1
          have hadd : (S₁.card : ℝ) ≤ (S₁.card : ℝ) + ((fuel +
            1 : ℕ) : ℝ) * markCost := by
            have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (fuel + 1)) hM_nn
            linarith only [this]
          exact hadd.trans (le_mul_of_one_le_left
            (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hM_nn)) hk1)
        · exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
        · dsimp only [mkCleanState]
          have h2R : 1 ≤ (2 * R_mult) ^ (fuel + 1) := Nat.one_le_pow _ _ (by omega)
          nlinarith only [h2R]
    exact Classical.byCases repack prune

end OuterCleaning

end

end TripleSums
