/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Slices

/-!
We iterate the absorption argument of Section 3, keeping track of the density loss and the
number of marks at each application.
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section

/-- Per-recursion-step density loss factor `2 * (h_max + 1) ^ (2 * h_max)`. -/
def densityFactor (h_max : ℕ) : ℝ :=
  2 * (h_max + 1 : ℝ) ^ (2 * h_max)

lemma densityFactor_pos (h_max : ℕ) : 0 < densityFactor h_max := by
  unfold densityFactor; positivity

lemma densityFactor_ge_one (h_max : ℕ) : 1 ≤ densityFactor h_max := by
  unfold densityFactor
  have hh_one : (1 : ℝ) ≤ (h_max + 1 : ℝ) := by
    have : (0 : ℝ) ≤ (h_max : ℝ) := Nat.cast_nonneg _
    linarith
  have hh_one' : (1 : ℝ) ≤ (h_max + 1 : ℝ) ^ (2 * h_max) := one_le_pow₀ hh_one
  linarith

/-- Monotone upper bound on `M / |Y|` parameterized by `(h_max, c_min)`. -/
def hitLossConst (h_max : ℕ) (c_min : ℝ) : ℝ :=
  let nI := 2 * h_max
  let tI : ℕ := 2 ^ nI
  let chI : ℝ := (nI : ℝ) * (2 : ℝ) ^ tI
  let C₁ : ℝ := max 1 (16 / c_min)
  max C₁ ((2 * chI * C₁) * ((2 : ℝ) ^ tI * (16 * chI * C₁)))

/-- Monotone upper bound on `|M_hit|` parameterized by `(h_max, c_min, r, M)`. -/
def hitMarkBudget (h_max : ℕ) (c_min r M : ℝ) : ℝ :=
  let ρ_min := c_min / 8 * r ^ (2 * h_max)
  let C₁_max := max (1 : ℝ) (16 / c_min)
  let nI := 2 * h_max
  let tI : ℝ := (2 : ℝ) ^ nI
  max (2 * Real.sqrt (C₁_max * M / ρ_min))
    (tI * (nI : ℝ) * ((1 + 4 * C₁_max) * tI * (16 * Real.sqrt (M / ρ_min)) + 1))

private lemma card_finset_sum_le (h' l h_max : ℕ) (hle : h' + l ≤ 2 * h_max) :
    let I := Fin h' ⊕ Fin l
    Fintype.card I ≤ 2 * h_max ∧
    Fintype.card (Finset I) ≤ 2 ^ (2 * h_max) ∧
    (Fintype.card (I × Finset (Finset I)) : ℝ) ≤
      ((2 * h_max : ℕ) : ℝ) * (2 : ℝ) ^ (2 ^ (2 * h_max)) := by
  intro I
  have hI : Fintype.card I = h' + l := by simp [I]
  have hI_le : Fintype.card I ≤ 2 * h_max := hI ▸ hle
  have htI : Fintype.card (Finset I) = 2 ^ Fintype.card I := Fintype.card_finset
  have htI_le : Fintype.card (Finset I) ≤ 2 ^ (2 * h_max) := by
    rw [htI]
    exact Nat.pow_le_pow_right (by decide) hI_le
  have hch : Fintype.card (I × Finset (Finset I)) =
      Fintype.card I * 2 ^ Fintype.card (Finset I) := by
    rw [Fintype.card_prod, Fintype.card_finset]
  refine ⟨hI_le, htI_le, ?_⟩
  rw [hch, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hcard_le : (Fintype.card I : ℝ) ≤ ((2 * h_max : ℕ) : ℝ) := by exact_mod_cast hI_le
  have hcard_le' : (2 : ℝ) ^ Fintype.card (Finset I) ≤ (2 : ℝ) ^ (2 ^ (2 * h_max)) :=
    pow_le_pow_right₀ (by norm_num) htI_le
  exact mul_le_mul hcard_le hcard_le' (by positivity) (by positivity)

private lemma two_scale_bounds_mono {h' l h_max : ℕ} (hle : h' + l ≤ 2 * h_max)
    {C₁ ρ c_min r M : ℝ} (hM : 0 ≤ M) (hc_min : 0 < c_min) (hr0 : 0 < r)
    (hC₁_pos : 0 < C₁) (hC₁_le : C₁ ≤ max (1 : ℝ) (16 / c_min))
    (hρ_ge : c_min / 8 * r ^ (2 * h_max) ≤ ρ) :
    let I := Fin h' ⊕ Fin l
    let typesI := Fintype.card (Finset I)
    let choicesI := Fintype.card (I × Finset (Finset I))
    max (2 * Real.sqrt (C₁ * M / ρ))
      ((typesI : ℝ) * (Fintype.card I : ℝ) *
        ((1 + 4 * C₁) * (typesI : ℝ) * (16 * Real.sqrt (M / ρ)) + 1)) ≤
      hitMarkBudget h_max c_min r M ∧
    max C₁ ((2 * (choicesI : ℝ) * C₁) * ((2 : ℝ) ^ typesI * (16 *
      (choicesI : ℝ) * C₁))) ≤
      hitLossConst h_max c_min := by
  intro I typesI choicesI
  obtain ⟨hI_le, htI_le, hch_le⟩ := card_finset_sum_le h' l h_max hle
  set ρ_min := c_min / 8 * r ^ (2 * h_max)
  set C₁_max := max (1 : ℝ) (16 / c_min)
  have hρ_min_pos : 0 < ρ_min := by positivity
  have hC₁_max_pos : 0 < C₁_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htI_r : (typesI : ℝ) ≤ (2 : ℝ) ^ (2 * h_max) := by exact_mod_cast htI_le
  have hI_r : (Fintype.card I : ℝ) ≤ ((2 * h_max : ℕ) : ℝ) := by exact_mod_cast hI_le
  constructor
  · unfold hitMarkBudget
    refine max_le_max ?_ ?_
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hC₁_le hM) hρ_min_pos hρ_ge
    · have hsq : Real.sqrt (M / ρ) ≤ Real.sqrt (M / ρ_min) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hM hρ_min_pos hρ_ge)
      gcongr
  · unfold hitLossConst
    refine max_le_max hC₁_le ?_
    have hpow2 : (2 : ℝ) ^ typesI ≤ (2 : ℝ) ^ (2 ^ (2 * h_max)) :=
      pow_le_pow_right₀ (by norm_num) htI_le
    gcongr

open scoped Classical in
/-- Absorb `Y` from `two_scale_hit_finset` given a set of already-marked free indices
`P_mark ⊆ F_act` such that at most `2` unmarked `C`-letters remain per hit tuple. -/
private lemma absorb_from_hit {G I_in I_out I_free : Type}
    [AddCommGroup G] [DecidableEq G] [Fintype I_out]
    {C U E M_extra : Finset G} (h0C : (0 : G) ∈ C)
    {A_act K : Finset I_in} (hKA : K ⊆ A_act) {F_act : Finset I_free}
    {V_bound : I_in → ↥U → Finset G}
    (hVb : ∀ a ∈ K, ∀ x : ↥U, V_bound a x ⊆ C)
    {W : Finset (A_act → ↥U)}
    {u : (A_act → ↥U) → I_out → ↥U}
    {b : (A_act → ↥U) → I_in → G}
    {f : (A_act → ↥U) → I_free → G}
    (heq : ∀ w ∈ W, (∀ a (ha : a ∈ K), b w a ∈ V_bound a (w ⟨a, hKA ha⟩)) ∧
      (∀ p ∈ F_act, f w p ∈ C) ∧
      (∑ a : A_act, (w a : G)) - (∑ j : I_out, (u w j : G)) -
        (∑ a ∈ K, b w a) - (∑ p ∈ F_act, f w p) ∈ E)
    {a_hit : A_act} {M_hit Y : Finset ↥U}
    {P_mark : (A_act → ↥U) → Finset I_free}
    (hPsub : ∀ w ∈ W, P_mark w ⊆ F_act)
    (hPmem : ∀ w ∈ W, ∀ p ∈ P_mark w, f w p ∈ M_extra)
    (hrem : ∀ w ∈ W, (K = ∅ ∧ (F_act \ P_mark w).card ≤ 2) ∨
      (K.Nonempty ∧ (F_act \ P_mark w).card ≤ 1))
    (hhit : ∀ x ∈ Y, ∃ w ∈ W, w a_hit = x ∧ (∀ a' : A_act,
      a' ≠ a_hit → w a' ∈ M_hit) ∧
      (∀ j : I_out, u w j ∈ M_hit)) :
    let S_mark : Finset G :=
      M_extra ∪ M_hit.image Subtype.val ∪ (K.biUnion fun a =>
        M_hit.biUnion fun x => V_bound a x)
    ∀ x ∈ Y, (x : G) ∈ (2 : ℕ) • C +
      (E + signedBall (A_act.card + Fintype.card I_out + K.card + F_act.card) S_mark) := by
  intro S_mark x hx
  obtain ⟨w, hwW, hwx, hrest, haux⟩ := hhit x hx
  obtain ⟨hb_mem, hf_mem, hsum_E⟩ := heq w hwW
  have hMval_sub : M_hit.image Subtype.val ⊆ S_mark :=
    subset_union_right.trans subset_union_left
  have hMext_sub : M_extra ⊆ S_mark :=
    subset_union_left.trans subset_union_left
  have hMbnd_sub : (K.biUnion fun a => M_hit.biUnion fun z => V_bound a z) ⊆ S_mark :=
    subset_union_right
  -- Split `∑ a : A_act, w a = x + ∑ a ≠ a_hit, w a`.
  have hsum_A : (∑ a : A_act, (w a : G)) = (x : G) + ∑ a ∈ univ.erase a_hit, (w a : G) := by
    rw [← hwx, ← Finset.add_sum_erase _ _ (mem_univ a_hit)]
  have hball_A : (∑ a ∈ univ.erase a_hit, (w a : G)) ∈ signedBall A_act.card S_mark := by
    have hcard_er : (univ.erase a_hit).card ≤ A_act.card := by
      rw [card_erase_of_mem (mem_univ a_hit), card_univ, Fintype.card_coe]; omega
    exact signedBall_mono_radius hcard_er S_mark (sum_mem_signedBall_card _ _ S_mark fun a ha =>
      hMval_sub (mem_image_of_mem Subtype.val (hrest a (mem_erase.mp ha).1)))
  have hball_out : (∑ j : I_out, (u w j : G)) ∈ signedBall (Fintype.card I_out) S_mark := by
    have hcard : (univ : Finset I_out).card = Fintype.card I_out := card_univ
    rw [← hcard]
    exact sum_mem_signedBall_card univ (fun j => (u w j : G)) S_mark fun j _ =>
      hMval_sub (mem_image_of_mem Subtype.val (haux j))
  have hball_P : (∑ p ∈ P_mark w, f w p) ∈ signedBall F_act.card S_mark := by
    refine signedBall_mono_radius (card_le_card (hPsub w hwW)) S_mark ?_
    exact sum_mem_signedBall_card _ _ S_mark fun p hp => hMext_sub (hPmem w hwW p hp)
  have hball_K_erase : (∑ a ∈ K.erase a_hit.1, b w a) ∈ signedBall K.card S_mark := by
    refine signedBall_mono_radius (card_erase_le (s := K) (a := a_hit.1)) S_mark ?_
    refine sum_mem_signedBall_card _ _ S_mark fun a ha => ?_
    obtain ⟨hne, haK⟩ := mem_erase.mp ha
    have ha_ne : (⟨a, hKA haK⟩ : A_act) ≠ a_hit := fun h => hne (congrArg Subtype.val h)
    have hwa_hit : w ⟨a, hKA haK⟩ ∈ M_hit := hrest ⟨a, hKA haK⟩ ha_ne
    exact hMbnd_sub (mem_biUnion.mpr ⟨a, haK, mem_biUnion.mpr ⟨w ⟨a,
      hKA haK⟩, hwa_hit, hb_mem a haK⟩⟩)
  -- Split `F_act = P_mark w ⊔ (F_act \ P_mark w)`.
  have hF_split : (∑ p ∈ F_act, f w p) =
      (∑ p ∈ P_mark w, f w p) + (∑ p ∈ F_act \ P_mark w, f w p) := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (hPsub w hwW)]
  -- Combine all marked sums into `signedBall (A_act.card + l + K.card + F_act.card) S_mark`.
  have hmarked_ball :
      (∑ j : I_out, (u w j : G)) + (∑ a ∈ K.erase a_hit.1,
        b w a) + (∑ p ∈ P_mark w, f w p) -
        (∑ a ∈ univ.erase a_hit, (w a : G)) ∈
        signedBall (A_act.card + Fintype.card I_out + K.card + F_act.card) S_mark := by
    have hadd' := signedBall_add_mem hball_out hball_K_erase
    have hadd := signedBall_add_mem hadd' hball_P
    have hsub := signedBall_sub_mem hadd hball_A
    refine signedBall_mono_radius (by omega) S_mark hsub
  have hE_comb (c_rem : G)
      (hrel : (x : G) - c_rem =
        ((∑ a : A_act, (w a : G)) - (∑ j : I_out, (u w j : G)) -
          (∑ a ∈ K, b w a) - (∑ p ∈ F_act, f w p)) +
        ((∑ j : I_out, (u w j : G)) + (∑ a ∈ K.erase a_hit.1,
          b w a) + (∑ p ∈ P_mark w, f w p) -
          (∑ a ∈ univ.erase a_hit, (w a : G)))) :
      (x : G) - c_rem ∈
        E + signedBall (A_act.card + Fintype.card I_out + K.card + F_act.card) S_mark := by
    rw [hrel]
    exact add_mem_add hsum_E hmarked_ball
  rcases hrem w hwW with ⟨rfl, hrem2⟩ | ⟨_, hrem1⟩
  · -- `K = ∅` and at most `2` remaining free letters.
    refine mem_two_smul_of_sum_le_two h0C hrem2
      (fun p hp => hf_mem p (mem_sdiff.mp hp).1) (hE_comb _ ?_)
    rw [hsum_A, hF_split]
    simp only [erase_empty, sum_empty]
    abel
  · -- `K` nonempty, at most `1` remaining free letter.
    by_cases haK : a_hit.1 ∈ K
    · have hK_split : (∑ a ∈ K, b w a) = b w a_hit.1 + ∑ a ∈ K.erase a_hit.1, b w a :=
        (Finset.add_sum_erase K (b w) haK).symm
      have hbC : b w a_hit.1 ∈ C := hVb a_hit.1 haK (w a_hit) (hb_mem a_hit.1 haK)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrem1 with hzero | hadd'
      · refine mem_two_smul_add_of_sub hbC h0C ?_
        have hrel := hE_comb (b w a_hit.1) (by
          rw [hsum_A, hK_split, hF_split, card_eq_zero.mp hzero, sum_empty, add_zero]
          abel)
        simpa using hrel
      · obtain ⟨p₀, hp₀⟩ := card_eq_one.mp hadd'
        have hp₀_mem : p₀ ∈ F_act \ P_mark w := by rw [hp₀]; exact mem_singleton_self p₀
        have hp₀F : p₀ ∈ F_act := (mem_sdiff.mp hp₀_mem).1
        refine mem_two_smul_add_of_sub hbC (hf_mem p₀ hp₀F) ?_
        have hrel := hE_comb (b w a_hit.1 + f w p₀) (by
          rw [hsum_A, hK_split, hF_split, hp₀, sum_singleton]
          abel)
        simpa [sub_sub] using hrel
    · have hK_er : K.erase a_hit.1 = K := erase_eq_of_notMem haK
      refine mem_two_smul_of_sum_le_two h0C (by omega : (F_act \ P_mark w).card ≤ 2)
        (fun p hp => hf_mem p (mem_sdiff.mp hp).1) (hE_comb _ ?_)
      rw [hsum_A, hK_er, hF_split]
      abel

open scoped Classical in
private lemma recursive_absorb_base
    {G I_in I_out I_free : Type} [AddCommGroup G] [DecidableEq G]
    [Fintype I_out]
    (h_max : ℕ) (hh_max : 1 ≤ h_max)
    (C : Finset G) (h0C : (0 : G) ∈ C)
    (U : Finset G) (hUne : U.Nonempty)
    {r B_bound : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hB0 : 1 ≤ B_bound)
    (N : ℕ) (A_act K : Finset I_in) (F_act : Finset I_free)
    (E : Finset G) (c₀ : ℝ)
    (T : Finset (A_act → ↥U))
    (V_bound : I_in → ↥U → Finset G)
    (u : (A_act → ↥U) → I_out → ↥U)
    (b : (A_act → ↥U) → I_in → G)
    (f : (A_act → ↥U) → I_free → G)
    (hAh : A_act.card ≤ h_max)
    (hKA : K ⊆ A_act)
    (hl : Fintype.card I_out < A_act.card)
    (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hdense : c₀ * (U.card : ℝ) ^ A_act.card ≤ (T.card : ℝ))
    (hVb : ∀ a ∈ K, ∀ x : ↥U, V_bound a x ⊆ C ∧ ((V_bound a x).card : ℝ) ≤ B_bound)
    (heq : ∀ w ∈ T, (∀ a (ha : a ∈ K), b w a ∈ V_bound a (w ⟨a, hKA ha⟩)) ∧
      (∀ p ∈ F_act, f w p ∈ C) ∧
      (∑ a : A_act, (w a : G)) - (∑ j : I_out, (u w j : G)) -
        (∑ a ∈ K, b w a) - (∑ p ∈ F_act, f w p) ∈ E)
    (hbase : (K = ∅ ∧ F_act.card ≤ 2) ∨ (K.Nonempty ∧ F_act.card ≤ 1)) :
    ∃ (S_mark : Finset G) (Y : Finset ↥U),
      (S_mark.card : ℝ) ≤
        ((N + 1 : ℕ) : ℝ) * (1 + 2 * B_bound) +
        (2 * (h_max : ℝ)) *
          (2 * r * (C.card : ℝ) + 256 * (2 * (h_max : ℝ)) / (c₀ /
            densityFactor h_max ^ (N + 1))) +
        (1 + (h_max : ℝ) * B_bound) *
          hitMarkBudget h_max (c₀ / densityFactor h_max ^ (N + 1)) r (U.card : ℝ) ∧
      (U.card : ℝ) ≤
        max (1 / (c₀ / densityFactor h_max ^ (N + 1)))
          (hitLossConst h_max (c₀ / densityFactor h_max ^ (N + 1))) * (Y.card : ℝ) ∧
      ∀ x ∈ Y, (x : G) ∈ (2 : ℕ) • C + (E + signedBall (5 *
        (A_act.card + F_act.card)) S_mark) := by
  have hMpos_nat : 0 < U.card := card_pos.mpr hUne
  have hMpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hMpos_nat
  have : Nonempty ↥U := Nonempty.to_subtype hUne
  have hcardU : Fintype.card ↥U = U.card := Fintype.card_coe U
  set c_min := c₀ / densityFactor h_max ^ (N + 1)
  have hc_min_pos : 0 < c_min := by
    have := densityFactor_pos h_max
    positivity
  have hc_min_le : c_min ≤ c₀ :=
    div_le_self hc₀0.le (one_le_pow₀ (densityFactor_ge_one h_max))
  have hcard_I_le : A_act.card + Fintype.card I_out ≤ 2 * h_max := by omega
  have hrad_le : A_act.card + Fintype.card I_out + K.card + F_act.card ≤
      5 * (A_act.card + F_act.card) := by
    have hK_le : K.card ≤ A_act.card := card_le_card hKA
    omega
  have hbud_nonneg : 0 ≤ hitMarkBudget h_max c_min r (U.card : ℝ) := by
    unfold hitMarkBudget
    refine le_trans ?_ (le_max_left _ _)
    positivity
  by_cases hA1 : A_act.card = 1
  · have hl0 : Fintype.card I_out = 0 := by omega
    obtain ⟨a₀, ha₀_eq⟩ := card_eq_one.mp hA1
    let a₀' : A_act := ⟨a₀, by simp [ha₀_eq]⟩
    let Y : Finset ↥U := T.image fun w => w a₀'
    have hY_card : (U.card : ℝ) ≤ (1 / c₀) * (Y.card : ℝ) := by
      have hinj : Set.InjOn (fun w : A_act → ↥U => w a₀') (T : Set (A_act → ↥U)) := by
        intro w₁ _ w₂ _ he
        funext ⟨a, ha⟩
        have ha_eq : a = a₀ := by simpa [ha₀_eq] using ha
        subst ha_eq
        exact he
      rw [card_image_of_injOn hinj]
      rw [hA1, pow_one] at hdense
      rw [one_div_mul_eq_div, le_div_iff₀ hc₀0]
      linarith
    refine ⟨∅, Y, ?_, ?_, ?_⟩
    · simp only [card_empty, Nat.cast_zero]
      have hN_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) * (1 + 2 * B_bound) := by positivity
      have hh_nn : 0 ≤ (2 * (h_max : ℝ)) *
          (2 * r * (C.card : ℝ) + 256 * (2 * (h_max : ℝ)) / c_min) := by positivity
      have hcardh_nn : 0 ≤ (1 + (h_max : ℝ) * B_bound) *
        hitMarkBudget h_max c_min r (U.card : ℝ) :=
        mul_nonneg (by positivity) hbud_nonneg
      linarith
    · have hle_c : 1 / c₀ ≤ 1 / c_min := one_div_le_one_div_of_le hc_min_pos hc_min_le
      exact hY_card.trans (mul_le_mul_of_nonneg_right
        (hle_c.trans (le_max_left _ _)) (Nat.cast_nonneg _))
    · intro x hx
      obtain ⟨w, hwT, rfl⟩ := mem_image.mp hx
      obtain ⟨hb_mem, hf_mem, hsum_E⟩ := heq w hwT
      have hsum_A : (∑ a : A_act, (w a : G)) = (w a₀' : G) := by
        have huniv_eq : (univ : Finset A_act) = {a₀'} := by
          ext ⟨a, ha⟩
          simp only [mem_univ, mem_singleton, true_iff]
          exact Subtype.ext (by simpa [ha₀_eq] using ha)
        rw [huniv_eq, sum_singleton]
      have hsum_out : (∑ j : I_out, (u w j : G)) = 0 := by
        have : IsEmpty I_out := Fintype.card_eq_zero_iff.mp hl0
        simp
      rw [hsum_A, hsum_out, sub_zero] at hsum_E
      have hE_sub : E ⊆ E + signedBall (5 * (A_act.card + F_act.card)) ∅ := fun e he => by
        simpa using add_mem_add he (zero_mem_signedBall _ ∅)
      rcases hbase with ⟨rfl, hF2⟩ | ⟨hKne, hF1⟩
      · rw [sum_empty, sub_zero] at hsum_E
        exact mem_two_smul_of_sum_le_two h0C hF2 hf_mem (hE_sub hsum_E)
      · have hK_eq : K = {a₀} := by
          apply Finset.eq_of_subset_of_card_le (by rwa [ha₀_eq] at hKA)
          rw [card_singleton]
          exact card_pos.mpr hKne
        have ha₀K : a₀ ∈ K := by simp [hK_eq]
        have hbC : b w a₀ ∈ C := (hVb a₀ ha₀K (w a₀')).1 (hb_mem a₀ ha₀K)
        rw [hK_eq, sum_singleton] at hsum_E
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF1 with hF0 | hF1'
        · rw [card_eq_zero.mp hF0, sum_empty, sub_zero] at hsum_E
          exact mem_two_smul_add_of_sub hbC h0C (by simpa using hE_sub hsum_E)
        · obtain ⟨p₀, hp₀⟩ := card_eq_one.mp hF1'
          have hp₀_mem : p₀ ∈ F_act := by simp [hp₀]
          rw [hp₀, sum_singleton] at hsum_E
          exact mem_two_smul_add_of_sub hbC (hf_mem p₀ hp₀_mem) (hE_sub hsum_E)
  · -- Base case with `2 ≤ A_act.card`: apply the two-scale hitting bound with `ρ = c₀`,
    have hC₁_ge1 : 1 ≤ 1 / c₀ := (one_le_div hc₀0).mpr hc₀1
    have hslice_base (a : A_act) (x : ↥U) :
        ((T.filter fun w => w a = x).card : ℝ) ≤
          (1 / c₀) * c₀ * (Fintype.card ↥U : ℝ) ^ (A_act.card - 1) := by
      rw [one_div_mul_cancel hc₀0.ne', one_mul]
      let g (w : A_act → ↥U) : ↥((univ : Finset A_act).erase a) → ↥U := fun j => w j.val
      have hinj : Set.InjOn g (T.filter fun w => w a = x) := by
        intro w₁ hw₁ w₂ hw₂ hge
        funext j
        by_cases hj : j = a
        · subst hj; exact (mem_filter.mp hw₁).2.trans (mem_filter.mp hw₂).2.symm
        · exact congrFun hge ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩⟩
      have hle := (card_image_of_injOn hinj).symm.le.trans (card_le_univ _)
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
        card_erase_of_mem (mem_univ a), card_univ, Fintype.card_coe] at hle
      rw [hcardU]
      exact_mod_cast hle
    obtain ⟨a_hit, M_hit, Y, hM_hit, hY_hit, hhit⟩ :=
      two_scale_hit_finset A_act hl T u hc₀0 hc₀1 hC₁_ge1 (by rw [hcardU]; exact hdense)
        (fun a x => by convert hslice_base a x)
    have hmono := two_scale_bounds_mono (ρ := c₀) hcard_I_le hMpos.le hc_min_pos hr0
      (by positivity : 0 < 1 / c₀)
      ((show 1 / c₀ ≤ 16 / c_min by rw [div_le_div_iff₀ hc₀0 hc_min_pos]; linarith).trans
        (le_max_right _ _))
      (by
        have hrpow : r ^ (2 * h_max) ≤ 1 := pow_le_one₀ hr0.le hr1.le
        have : c_min / 8 ≤ c₀ := by linarith
        nlinarith [show 0 ≤ c_min / 8 by positivity])
    let S_mark : Finset G :=
      ∅ ∪ M_hit.image Subtype.val ∪ (K.biUnion fun a => M_hit.biUnion fun x => V_bound a x)
    have hS_card : (S_mark.card : ℝ) ≤ (1 + (h_max : ℝ) * B_bound) * (M_hit.card : ℝ) := by
      have hcardS_le : S_mark.card ≤ (M_hit.image Subtype.val).card +
          (K.biUnion fun a => M_hit.biUnion fun x => V_bound a x).card := by
        simpa [S_mark] using card_union_le (M_hit.image Subtype.val)
          (K.biUnion fun a => M_hit.biUnion fun x => V_bound a x)
      have hcardM_le : (M_hit.image Subtype.val).card ≤ M_hit.card := card_image_le
      have hcardK_le : ((K.biUnion fun a => M_hit.biUnion fun x => V_bound a x).card : ℝ) ≤
          (K.card : ℝ) * ((M_hit.card : ℝ) * B_bound) := by
        calc
          ((K.biUnion fun a => M_hit.biUnion fun x => V_bound a x).card : ℝ)
              ≤ ∑ a ∈ K, ((M_hit.biUnion fun x => V_bound a x).card : ℝ) := by
            exact_mod_cast card_biUnion_le
          _ ≤ ∑ a ∈ K, ∑ x ∈ M_hit, ((V_bound a x).card : ℝ) := by
            refine sum_le_sum fun a _ => ?_
            exact_mod_cast card_biUnion_le
          _ ≤ ∑ _a ∈ K, ∑ _x ∈ M_hit, B_bound :=
            sum_le_sum fun a ha => sum_le_sum fun x _ => (hVb a ha x).2
          _ = (K.card : ℝ) * ((M_hit.card : ℝ) * B_bound) := by simp
      have hK_le : (K.card : ℝ) ≤ (h_max : ℝ) := by
        exact_mod_cast (card_le_card hKA).trans hAh
      have hMarksBound : (S_mark.card : ℝ) ≤ (M_hit.card : ℝ) +
          ((K.biUnion fun a => M_hit.biUnion fun x => V_bound a x).card : ℝ) := by
        exact_mod_cast hcardS_le.trans (Nat.add_le_add_right hcardM_le _)
      have hmul := mul_le_mul_of_nonneg_right hK_le (show 0 ≤ (M_hit.card :
        ℝ) * B_bound by positivity)
      linarith
    refine ⟨S_mark, Y, ?_, ?_, ?_⟩
    · rw [hcardU] at hM_hit
      have hM_le : (M_hit.card : ℝ) ≤ hitMarkBudget h_max c_min r (U.card : ℝ) :=
        hM_hit.trans hmono.1
      have hcardS_le : (S_mark.card : ℝ) ≤ (1 + (h_max : ℝ) * B_bound) *
          hitMarkBudget h_max c_min r (U.card : ℝ) :=
        hS_card.trans (mul_le_mul_of_nonneg_left hM_le (by positivity))
      have hN_nn' : 0 ≤ ((N + 1 : ℕ) : ℝ) * (1 + 2 * B_bound) := by positivity
      have hh_nn' : 0 ≤ (2 * (h_max : ℝ)) *
          (2 * r * (C.card : ℝ) + 256 * (2 * (h_max : ℝ)) / c_min) := by positivity
      linarith
    · rw [hcardU] at hY_hit
      exact hY_hit.trans (mul_le_mul_of_nonneg_right
        (hmono.2.trans (le_max_right _ _)) (Nat.cast_nonneg _))
    · intro x hx
      have habs := absorb_from_hit h0C hKA (fun a ha x => (hVb a ha x).1) heq
        (M_extra := ∅) (P_mark := fun _ => ∅)
        (fun _ _ => empty_subset _) (by simp)
        (fun _ _ => by simpa using hbase) hhit x hx
      have hball_sub : E + signedBall (A_act.card + Fintype.card I_out +
        K.card + F_act.card) S_mark ⊆
          E + signedBall (5 * (A_act.card + F_act.card)) S_mark :=
        add_subset_add_left (signedBall_mono_radius hrad_le S_mark)
      exact add_subset_add_left hball_sub habs

open scoped Classical in
private lemma recursive_absorb_assigned
    {G I_in I_out I_free : Type} [AddCommGroup G] [DecidableEq G]
    [Fintype I_out]
    (h_max : ℕ) (hh_max : 1 ≤ h_max)
    (C : Finset G) (h0C : (0 : G) ∈ C)
    (U : Finset G) (hUne : U.Nonempty)
    {r η B_bound : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hB0 : 1 ≤ B_bound)
    (N : ℕ) (A_act K : Finset I_in) (F_act : Finset I_free)
    (E : Finset G) (c₀ : ℝ)
    (T : Finset (A_act → ↥U))
    (V_bound : I_in → ↥U → Finset G)
    (u : (A_act → ↥U) → I_out → ↥U)
    (b : (A_act → ↥U) → I_in → G)
    (f : (A_act → ↥U) → I_free → G)
    (hAh : A_act.card ≤ h_max) (hFh : F_act.card ≤ 2 * h_max)
    (hKA : K ⊆ A_act) (hl : Fintype.card I_out < A_act.card)
    (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hΛ_small : ∀ (k : ℕ), 2 ≤ k → k ≤ h_max →
      8 * (h_max : ℝ) * (2 * (h_max : ℝ)) * (Nat.ceil (η * (U.card : ℝ) ^ (k - 1)) : ℝ) ≤
        (c₀ / densityFactor h_max ^ (N + 1)) * r ^ (2 * h_max) * (U.card : ℝ) ^ (k - 1))
    (hdense : c₀ * (U.card : ℝ) ^ A_act.card ≤ (T.card : ℝ))
    (hVb : ∀ a ∈ K, ∀ x : ↥U, V_bound a x ⊆ C ∧ ((V_bound a x).card : ℝ) ≤ B_bound)
    (heq : ∀ w ∈ T, (∀ a (ha : a ∈ K), b w a ∈ V_bound a (w ⟨a, hKA ha⟩)) ∧
      (∀ p ∈ F_act, f w p ∈ C) ∧
      (∑ a : A_act, (w a : G)) - (∑ j : I_out, (u w j : G)) -
        (∑ a ∈ K, b w a) - (∑ p ∈ F_act, f w p) ∈ E)
    (hnotbase : (K = ∅ ∧ 3 ≤ F_act.card) ∨ (K.Nonempty ∧ 2 ≤ F_act.card))
    (hA2 : 2 ≤ A_act.card)
    (eIn : A_act ≃ Fin A_act.card) (eFr : F_act ≃ Fin F_act.card)
    (T_ass_fin : Finset (Fin A_act.card → ↥U))
    (pickFin : (Fin A_act.card → ↥U) → Finset (Fin F_act.card))
    (loadFin : Fin A_act.card → ↥U → ↥C → ℕ)
    (hTass_sub : T_ass_fin ⊆ T.image fun w j => w (eIn.symm j))
    (hpick_card : ∀ w ∈ T_ass_fin,
      (pickFin w).card = if K = ∅ then F_act.card - 2 else F_act.card - 1)
    (hload_le : ∀ a x v, loadFin a x v ≤ Nat.ceil (η * (U.card : ℝ) ^ (A_act.card - 1)))
    (hload_eq : ∀ a x v,
      ∑ w ∈ T_ass_fin.filter (fun w => w a = x),
        ((pickFin w).filter fun p =>
          (if h : f (fun a => w (eIn a)) (eFr.symm p).1 ∈ C then
            ⟨f (fun a => w (eIn a)) (eFr.symm p).1, h⟩ else ⟨0, h0C⟩) = v).card =
        loadFin a x v)
    (hass : (T.card : ℝ) / 2 ≤ (T_ass_fin.card : ℝ)) :
    ∃ (S_mark : Finset G) (Y : Finset ↥U),
      (S_mark.card : ℝ) ≤
        ((N + 1 : ℕ) : ℝ) * (1 + 2 * B_bound) +
        (2 * (h_max : ℝ)) *
          (2 * r * (C.card : ℝ) + 256 * (2 * (h_max : ℝ)) / (c₀ /
            densityFactor h_max ^ (N + 1))) +
        (1 + (h_max : ℝ) * B_bound) *
          hitMarkBudget h_max (c₀ / densityFactor h_max ^ (N + 1)) r (U.card : ℝ) ∧
      (U.card : ℝ) ≤
        max (1 / (c₀ / densityFactor h_max ^ (N + 1)))
          (hitLossConst h_max (c₀ / densityFactor h_max ^ (N + 1))) * (Y.card : ℝ) ∧
      ∀ x ∈ Y, (x : G) ∈ (2 : ℕ) • C + (E + signedBall (5 *
        (A_act.card + F_act.card)) S_mark) := by
  have hMpos_nat : 0 < U.card := card_pos.mpr hUne
  have hMpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hMpos_nat
  have : Nonempty ↥U := Nonempty.to_subtype hUne
  have hcardU : Fintype.card ↥U = U.card := Fintype.card_coe U
  set c_min := c₀ / densityFactor h_max ^ (N + 1)
  have hc_min_pos : 0 < c_min := by
    have := densityFactor_pos h_max
    positivity
  have hc_min_le : c_min ≤ c₀ :=
    div_le_self hc₀0.le (one_le_pow₀ (densityFactor_ge_one h_max))
  have hcard_I_le : A_act.card + Fintype.card I_out ≤ 2 * h_max := by omega
  have hrad_le : A_act.card + Fintype.card I_out + K.card + F_act.card ≤
      5 * (A_act.card + F_act.card) := by
    have hK_le : K.card ≤ A_act.card := card_le_card hKA
    omega
  let dV : ℕ := if K = ∅ then F_act.card - 2 else F_act.card - 1
  have hdV_pos : 0 < dV := by
    dsimp [dV]; rcases hnotbase with ⟨rfl, hthird⟩ | ⟨hKne, hle_right⟩
    · simp; omega
    · simp only [hKne.ne_empty, ↓reduceIte]; omega
  have hdV_le_F : dV ≤ F_act.card := by dsimp [dV]; split_ifs <;> omega
  have hdV_le_2h : dV ≤ 2 * h_max := hdV_le_F.trans hFh
  let Λ : ℕ := Nat.ceil (η * (U.card : ℝ) ^ (A_act.card - 1))
  let toFin (w : A_act → ↥U) : Fin A_act.card → ↥U := fun j => w (eIn.symm j)
  let fromFin (w : Fin A_act.card → ↥U) : A_act → ↥U := fun a => w (eIn a)
  have hto_from : Function.LeftInverse fromFin toFin := fun w => by
    funext a; simp [fromFin, toFin]
  let fFin (w : Fin A_act.card → ↥U) (j : Fin F_act.card) : ↥C :=
    if h : f (fromFin w) (eFr.symm j).1 ∈ C then ⟨f (fromFin w) (eFr.symm j).1,
      h⟩ else ⟨0, h0C⟩
  have hfFin_val (w : A_act → ↥U) (hw : w ∈ T) (j : Fin F_act.card) :
      (fFin (toFin w) j).1 = f w (eFr.symm j).1 := by
    have hmem : f w (eFr.symm j).1 ∈ C := (heq w hw).2.1 _ (eFr.symm j).2
    simp [fFin, hto_from w, hmem]
  have hdV_dense : (c₀ / 2) * (Fintype.card ↥U : ℝ) ^ A_act.card ≤
    (T_ass_fin.card : ℝ) := by
    rw [hcardU]; linarith
  let P_idx (w : Fin A_act.card → ↥U) : Fin dV → Fin F_act.card :=
    fun q => if h : (pickFin w).card = dV then
      ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,
        h] : Fintype.card ↥(pickFin w) = dV)).symm q).1
    else ⟨0, by omega⟩
  let P_fn (w : Fin A_act.card → ↥U) (q : Fin dV) : ↥C := fFin w (P_idx w q)
  have hcap_P (j : Fin A_act.card) (x : ↥U) (v : ↥C) :
      ∑ w ∈ T_ass_fin.filter (fun w => w j = x),
        (univ.filter fun q : Fin dV => P_fn w q = v).card ≤ Λ := by
    have hterm (w : Fin A_act.card → ↥U) (hw : w ∈ T_ass_fin.filter fun w => w j = x) :
        (univ.filter fun q : Fin dV => P_fn w q = v).card =
          ((pickFin w).filter fun p => fFin w p = v).card := by
      have hpc : (pickFin w).card = dV := hpick_card w (mem_filter.mp hw).1
      let eP : ↥(pickFin w) ≃ Fin dV :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hpc])
      refine Finset.card_bij (fun q _ => (eP.symm q).1) ?_ ?_ ?_
      · intro q hq
        have hq' := (mem_filter.mp hq).2
        refine mem_filter.mpr ⟨(eP.symm q).2, ?_⟩
        simpa [P_fn, P_idx, hpc, eP] using hq'
      · intro q₁ _ q₂ _ heq'
        exact eP.symm.injective (Subtype.ext heq')
      · intro p hp
        obtain ⟨hp_in, hfp⟩ := mem_filter.mp hp
        refine ⟨eP ⟨p, hp_in⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        simpa [P_fn, P_idx, hpc, eP] using hfp
    rw [sum_congr rfl hterm, hload_eq j x v]
    exact hload_le j x v
  have hΛ_cond : 8 * (A_act.card : ℝ) * (dV : ℝ) * (Λ : ℝ) ≤
      c₀ * r ^ dV * (Fintype.card ↥U : ℝ) ^ (A_act.card - 1) := by
    have hbase_Λ := hΛ_small A_act.card hA2 hAh
    have hleft : 8 * (A_act.card : ℝ) * (dV : ℝ) * (Λ : ℝ) ≤
        8 * (h_max : ℝ) * (2 * (h_max : ℝ)) * (Λ : ℝ) := by
      have ha_r : (A_act.card : ℝ) ≤ (h_max : ℝ) := by exact_mod_cast hAh
      have hd_r : (dV : ℝ) ≤ 2 * (h_max : ℝ) := by exact_mod_cast hdV_le_2h
      gcongr
    have hc_le : c_min * r ^ (2 * h_max) ≤ c₀ * r ^ dV := by
      have hrp : r ^ (2 * h_max) ≤ r ^ dV := pow_le_pow_of_le_one hr0.le hr1.le hdV_le_2h
      exact mul_le_mul hc_min_le hrp (by positivity) hc₀0.le
    rw [hcardU]
    exact hleft.trans (hbase_Λ.trans (mul_le_mul_of_nonneg_right hc_le (by positivity)))
  obtain ⟨R_sub, W'_fin, hR_card, hW'_sub, hW'_hit, hW'_dense, hW'_slice⟩ :=
    bernoulli_slice_extract (by omega) hdV_pos (by rw [hcardU]; exact hMpos_nat)
      T_ass_fin P_fn hc₀0 hr0 hr1 hdV_dense hcap_P hΛ_cond
  let W' : Finset (A_act → ↥U) := W'_fin.image fromFin
  have hW'_sub_T : W' ⊆ T := by
    intro w hw
    obtain ⟨wf, hwf, rfl⟩ := mem_image.mp hw
    have hwfT : wf ∈ T.image toFin := hTass_sub (hW'_sub hwf)
    obtain ⟨w₀, hw₀T, rfl⟩ := mem_image.mp hwfT
    rwa [hto_from w₀]
  have hinj_from : Set.InjOn fromFin (W'_fin : Set (Fin A_act.card → ↥U)) := by
    intro w₁ _ w₂ _ he
    funext j
    have := congrFun he (eIn.symm j)
    simpa [fromFin] using this
  have hW'_card : W'.card = W'_fin.card := card_image_of_injOn hinj_from
  let ρ : ℝ := (c₀ / 8) * r ^ dV
  let C₁ : ℝ := 16 / c₀
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    have hrp : r ^ dV ≤ 1 := pow_le_one₀ hr0.le hr1.le
    dsimp only [ρ]
    nlinarith
  have hC₁1 : 1 ≤ C₁ := by
    rw [show C₁ = 16 / c₀ from rfl, one_le_div hc₀0]; linarith
  have hW'_dense' : ρ * (Fintype.card ↥U : ℝ) ^ A_act.card ≤ (W'.card : ℝ) := by
    rw [hW'_card]; simpa [ρ, mul_assoc] using hW'_dense
  have hW'_slice' (a : A_act) (x : ↥U) :
      ((W'.filter fun w => w a = x).card : ℝ) ≤
        C₁ * ρ * (Fintype.card ↥U : ℝ) ^ (A_act.card - 1) := by
    have heq_f : (W'.filter fun w => w a = x) =
        (W'_fin.filter fun wf => wf (eIn a) = x).image fromFin := by
      ext w
      simp only [W', mem_filter, mem_image]
      constructor
      · rintro ⟨⟨wf, hwf, rfl⟩, hwx⟩
        exact ⟨wf, ⟨hwf, hwx⟩, rfl⟩
      · rintro ⟨wf, ⟨hwf, hwfx⟩, rfl⟩
        exact ⟨⟨wf, hwf, rfl⟩, hwfx⟩
    rw [heq_f, card_image_of_injOn (hinj_from.mono (filter_subset _ _))]
    have hC₁ρ : C₁ * ρ = 2 * r ^ dV := by
      dsimp [C₁, ρ]; field_simp [hc₀0.ne']; ring
    rw [hC₁ρ]
    exact hW'_slice (eIn a) x
  obtain ⟨a_hit, M_hit, Y, hM_hit, hY_hit, hhit⟩ :=
    two_scale_hit_finset A_act hl W' u hρ0 hρ1 hC₁1 hW'_dense'
      (fun a x => by convert hW'_slice' a x)
  let R_mark : Finset G := (univ.biUnion R_sub).image Subtype.val
  let S_mark : Finset G :=
    R_mark ∪ M_hit.image Subtype.val ∪ (K.biUnion fun a => M_hit.biUnion fun x => V_bound a x)
  have hmono := two_scale_bounds_mono (ρ := ρ) hcard_I_le hMpos.le hc_min_pos hr0
    (by positivity : 0 < C₁)
    ((show 16 / c₀ ≤ 16 / c_min by rw [div_le_div_iff₀ hc₀0 hc_min_pos]; linarith).trans
      (le_max_right _ _))
    (by
      have hrp : r ^ (2 * h_max) ≤ r ^ dV := pow_le_pow_of_le_one hr0.le hr1.le hdV_le_2h
      exact mul_le_mul (by linarith) hrp (by positivity) (by positivity))
  refine ⟨S_mark, Y, ?_, ?_, ?_⟩
  · have hR_le : (R_mark.card : ℝ) ≤
        (2 * (h_max : ℝ)) * (2 * r * (C.card : ℝ) + 256 * (2 * (h_max : ℝ)) / c_min) := by
      have hleft : (R_mark.card : ℝ) ≤ ((univ.biUnion R_sub).card : ℝ) := by
        exact_mod_cast card_image_le
      have hcard := hleft.trans hR_card
      rw [Fintype.card_coe] at hcard
      have hdV_r : (dV : ℝ) ≤ 2 * (h_max : ℝ) := by exact_mod_cast hdV_le_2h
      have hdiv : 256 * (dV : ℝ) / c₀ ≤ 256 * (2 * (h_max : ℝ)) / c_min :=
        div_le_div₀ (by positivity) (by linarith only [hdV_r]) hc_min_pos hc_min_le
      have hcarddV_le : (dV : ℝ) * (2 * r * (C.card : ℝ) + 256 * (dV : ℝ) / c₀) ≤
          (2 * (h_max : ℝ)) * (2 * r * (C.card : ℝ) + 256 * (2 * (h_max : ℝ)) / c_min) :=
        mul_le_mul hdV_r (add_le_add le_rfl hdiv)
          (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0.le) (Nat.cast_nonneg _))
            (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hc₀0.le))
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      exact hcard.trans hcarddV_le
    have hS_split : (S_mark.card : ℝ) ≤ (R_mark.card : ℝ) +
        (1 + (h_max : ℝ) * B_bound) * (M_hit.card : ℝ) := by
      have hleft : S_mark.card ≤ R_mark.card + (M_hit.image Subtype.val).card +
          (K.biUnion fun a => M_hit.biUnion fun x => V_bound a x).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have hcardM_le : (M_hit.image Subtype.val).card ≤ M_hit.card := card_image_le
      have hcardK_le : ((K.biUnion fun a => M_hit.biUnion fun x => V_bound a x).card : ℝ) ≤
          (K.card : ℝ) * ((M_hit.card : ℝ) * B_bound) := by
        calc
          ((K.biUnion fun a => M_hit.biUnion fun x => V_bound a x).card : ℝ)
              ≤ ∑ a ∈ K, ((M_hit.biUnion fun x => V_bound a x).card : ℝ) := by
            exact_mod_cast card_biUnion_le
          _ ≤ ∑ a ∈ K, ∑ x ∈ M_hit, ((V_bound a x).card : ℝ) := by
            refine sum_le_sum fun a _ => ?_
            exact_mod_cast card_biUnion_le
          _ ≤ ∑ _a ∈ K, ∑ _x ∈ M_hit, B_bound :=
            sum_le_sum fun a ha => sum_le_sum fun x _ => (hVb a ha x).2
          _ = (K.card : ℝ) * ((M_hit.card : ℝ) * B_bound) := by
            simp only [sum_const, nsmul_eq_mul]
      have hK_le : (K.card : ℝ) ≤ (h_max : ℝ) := by
        exact_mod_cast (card_le_card hKA).trans hAh
      have hMarksBound : (S_mark.card : ℝ) ≤ (R_mark.card : ℝ) + (M_hit.card : ℝ) +
          ((K.biUnion fun a => M_hit.biUnion fun x => V_bound a x).card : ℝ) := by
        exact_mod_cast hleft.trans (Nat.add_le_add_right (Nat.add_le_add_left hcardM_le _) _)
      have hmul := mul_le_mul_of_nonneg_right hK_le
        (mul_nonneg (Nat.cast_nonneg M_hit.card) (by linarith only [hB0]))
      linarith only [hMarksBound, hcardK_le, hmul]
    rw [hcardU] at hM_hit
    have hM_le : (M_hit.card : ℝ) ≤ hitMarkBudget h_max c_min r (U.card : ℝ) :=
      hM_hit.trans hmono.1
    have hN0 : 0 ≤ ((N + 1 : ℕ) : ℝ) * (1 + 2 * B_bound) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith only [hB0])
    have hmul_M := mul_le_mul_of_nonneg_left hM_le
      (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg h_max) (by linarith only [hB0])))
    linarith only [hR_le, hS_split, hN0, hmul_M]
  · rw [hcardU] at hY_hit
    exact hY_hit.trans (mul_le_mul_of_nonneg_right
      (hmono.2.trans (le_max_right _ _)) (Nat.cast_nonneg _))
  · intro x hx
    let P_mark (w : A_act → ↥U) : Finset I_free :=
      (pickFin (toFin w)).image fun j => (eFr.symm j).1
    have hW'_toFin : ∀ w ∈ W', toFin w ∈ W'_fin := by
      intro w hw
      obtain ⟨wf, hwf, rfl⟩ := mem_image.mp hw
      have htf : toFin (fromFin wf) = wf := by funext j; simp [toFin, fromFin]
      rwa [htf]
    have habs := absorb_from_hit h0C hKA (fun a ha z => (hVb a ha z).1)
      (fun w hw => heq w (hW'_sub_T hw))
      (M_extra := R_mark) (P_mark := P_mark)
      (fun w _ p hp => by
        obtain ⟨j, _, rfl⟩ := mem_image.mp hp
        exact (eFr.symm j).2)
      (fun w hw p hp => by
        obtain ⟨j, hj_in, rfl⟩ := mem_image.mp hp
        have hwf : toFin w ∈ W'_fin := hW'_toFin w hw
        have hpc : (pickFin (toFin w)).card = dV := hpick_card _ (hW'_sub hwf)
        let eP : ↥(pickFin (toFin w)) ≃ Fin dV :=
          Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hpc])
        let q : Fin dV := eP ⟨j, hj_in⟩
        have hq_hit : P_fn (toFin w) q ∈ R_sub q := hW'_hit _ hwf q
        have hval_eq : (P_fn (toFin w) q).1 = f w (eFr.symm j).1 := by
          have hidx : P_idx (toFin w) q = j := by simp [P_idx, hpc, q, eP]
          dsimp [P_fn]
          rw [hidx]
          exact hfFin_val w (hW'_sub_T hw) j
        rw [← hval_eq]
        exact mem_image_of_mem Subtype.val (mem_biUnion.mpr ⟨q, mem_univ q, hq_hit⟩))
      (fun w hw => by
        have hwf : toFin w ∈ W'_fin := hW'_toFin w hw
        have hpc : (pickFin (toFin w)).card = dV := hpick_card _ (hW'_sub hwf)
        have hinj_p : Function.Injective (fun j : Fin F_act.card => (eFr.symm j).1) :=
          Subtype.val_injective.comp eFr.symm.injective
        have hPcard : (P_mark w).card = dV := by
          dsimp [P_mark]; rw [card_image_of_injective _ hinj_p, hpc]
        have hPsub : P_mark w ⊆ F_act := fun p hp => by
          obtain ⟨j, _, rfl⟩ := mem_image.mp hp; exact (eFr.symm j).2
        have hsdiff : (F_act \ P_mark w).card = F_act.card - dV := by
          rw [card_sdiff_of_subset hPsub, hPcard]
        rcases hnotbase with ⟨rfl, hF3⟩ | ⟨hKne, hF2⟩
        · left; refine ⟨rfl, ?_⟩; dsimp [dV] at hsdiff; omega
        · right; refine ⟨hKne, ?_⟩
          dsimp [dV] at hsdiff; simp only [hKne.ne_empty, ↓reduceIte] at hsdiff; omega)
      hhit x hx
    have hball_sub : E + signedBall (A_act.card + Fintype.card I_out +
      K.card + F_act.card) S_mark ⊆
        E + signedBall (5 * (A_act.card + F_act.card)) S_mark :=
      add_subset_add_left (signedBall_mono_radius hrad_le S_mark)
    exact add_subset_add_left hball_sub habs

open scoped Classical in
/-- Recursive bound-and-free load-capping absorption theorem. Full induction on `N ≥ A_act.card
+ F_act.card` proving absorption of a subset `Y ⊆ U` of size `Ω_{h_max, c₀, N}(|U|)`
(independent of `r` and `η`) into `2 C + E + signedBall (4 * h_max) S_mark`. -/
theorem recursive_absorb
    {G I_in I_out I_free : Type} [AddCommGroup G] [DecidableEq G]
    [Fintype I_out]
    (h_max : ℕ) (hh_max : 1 ≤ h_max)
    (C : Finset G) (h0C : (0 : G) ∈ C)
    (U : Finset G) (hUne : U.Nonempty)
    {r η B_bound : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hη0 : 0 < η) (hB0 : 1 ≤ B_bound)
    (hB_heavy : ∀ (dV : ℕ), dV ≤ 2 * h_max → 2 * (dV : ℝ) / η ≤ B_bound)
    (hΛ_floor : ∀ (k : ℕ), 2 ≤ k → k ≤ h_max →
      4 * h_max ≤ Nat.ceil (η * (U.card : ℝ) ^ (k - 1))) :
    ∀ (N : ℕ) (A_act K : Finset I_in) (F_act : Finset I_free)
      (E : Finset G) (c₀ : ℝ)
      (T : Finset (A_act → ↥U))
      (V_bound : I_in → ↥U → Finset G)
      (u : (A_act → ↥U) → I_out → ↥U)
      (b : (A_act → ↥U) → I_in → G)
      (f : (A_act → ↥U) → I_free → G),
      A_act.card + F_act.card ≤ N →
      A_act.card ≤ h_max →
      F_act.card ≤ 2 * h_max →
      (hKA : K ⊆ A_act) →
      Fintype.card I_out < A_act.card →
      K.card + F_act.card ≤ 2 * (A_act.card - Fintype.card I_out) →
      0 < c₀ → c₀ ≤ 1 →
      (∀ (k : ℕ), 2 ≤ k → k ≤ h_max →
        8 * (h_max : ℝ) * (2 * (h_max : ℝ)) * (Nat.ceil (η * (U.card :
          ℝ) ^ (k - 1)) : ℝ) ≤
          (c₀ / densityFactor h_max ^ N) * r ^ (2 * h_max) * (U.card : ℝ) ^ (k - 1)) →
      c₀ * (U.card : ℝ) ^ A_act.card ≤ (T.card : ℝ) →
      (∀ a ∈ K, ∀ x : ↥U, V_bound a x ⊆ C ∧ ((V_bound a x).card : ℝ) ≤ B_bound) →
      (∀ w ∈ T, (∀ a (ha : a ∈ K), b w a ∈ V_bound a (w ⟨a, hKA ha⟩)) ∧
        (∀ p ∈ F_act, f w p ∈ C) ∧
        (∑ a : A_act, (w a : G)) - (∑ j : I_out, (u w j : G)) -
          (∑ a ∈ K, b w a) - (∑ p ∈ F_act, f w p) ∈ E) →
      ∃ (S_mark : Finset G) (Y : Finset ↥U),
        (S_mark.card : ℝ) ≤
          (N : ℝ) * (1 + 2 * B_bound) +
          (2 * (h_max : ℝ)) *
            (2 * r * (C.card : ℝ) + 256 * (2 * (h_max : ℝ)) / (c₀ /
              densityFactor h_max ^ N)) +
          (1 + (h_max : ℝ) * B_bound) *
            hitMarkBudget h_max (c₀ / densityFactor h_max ^ N) r (U.card : ℝ) ∧
        (U.card : ℝ) ≤
          max (1 / (c₀ / densityFactor h_max ^ N))
            (hitLossConst h_max (c₀ / densityFactor h_max ^ N)) * (Y.card : ℝ) ∧
        ∀ x ∈ Y, (x : G) ∈ (2 : ℕ) • C + (E + signedBall (5 *
          (A_act.card + F_act.card)) S_mark) := by
  intro N
  induction N with
  | zero =>
    intro A_act K F_act E c₀ T V_bound u b f hN _ _ _ hl _ _ _ _ _ _ _
    omega
  | succ N ih =>
    intro A_act K F_act E c₀ T V_bound u b f hN hAh hFh hKA hl hinv hc₀0 hc₀1
      hΛ_small hdense hVb heq
    have hMpos_nat : 0 < U.card := card_pos.mpr hUne
    have hMpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hMpos_nat
    have : Nonempty ↥U := Nonempty.to_subtype hUne
    have hcardU : Fintype.card ↥U = U.card := Fintype.card_coe U
    set c_min := c₀ / densityFactor h_max ^ (N + 1)
    have hc_min_pos : 0 < c_min := by
      have := densityFactor_pos h_max
      positivity
    have hc_min_le : c_min ≤ c₀ :=
      div_le_self hc₀0.le (one_le_pow₀ (densityFactor_ge_one h_max))
    have hcard_I_le : A_act.card + Fintype.card I_out ≤ 2 * h_max := by omega
    have hrad_le : A_act.card + Fintype.card I_out + K.card + F_act.card ≤
        5 * (A_act.card + F_act.card) := by
      have hK_le : K.card ≤ A_act.card := card_le_card hKA
      omega
    have hbud_nonneg : 0 ≤ hitMarkBudget h_max c_min r (U.card : ℝ) := by
      unfold hitMarkBudget
      refine le_trans ?_ (le_max_left _ _)
      positivity
    by_cases hbase : (K = ∅ ∧ F_act.card ≤ 2) ∨ (K.Nonempty ∧ F_act.card ≤ 1)
    · exact recursive_absorb_base h_max hh_max C h0C U hUne hr0 hr1 hB0
        N A_act K F_act E c₀ T V_bound u b f hAh hKA hl hc₀0 hc₀1 hdense hVb heq hbase
    · -- Use the distribution of heavy letters.
      have hnotbase : (K = ∅ ∧ 3 ≤ F_act.card) ∨ (K.Nonempty ∧ 2 ≤ F_act.card) := by
        rcases K.eq_empty_or_nonempty with hK0 | hKne
        · left; refine ⟨hK0, ?_⟩; by_contra hlt; exact hbase (.inl ⟨hK0, by omega⟩)
        · right; refine ⟨hKne, ?_⟩; by_contra hlt; exact hbase (.inr ⟨hKne, by omega⟩)
      have hhl2 : Fintype.card I_out + 2 ≤ A_act.card := by
        by_contra hlt
        have heq1 : A_act.card - Fintype.card I_out = 1 := by omega
        rw [heq1] at hinv
        rcases hnotbase with ⟨rfl, hF3⟩ | ⟨hKne, hF2⟩
        · simp at hinv; omega
        · have := card_pos.mpr hKne; omega
      have hA2 : 2 ≤ A_act.card := by omega
      let dV : ℕ := if K = ∅ then F_act.card - 2 else F_act.card - 1
      have hdV_pos : 0 < dV := by
        dsimp [dV]; rcases hnotbase with ⟨rfl, hVhSpec⟩ | ⟨hKne, hright⟩
        · simp; omega
        · rw [ite_eq_right hKne.ne_empty]; omega
      have hdV_le_F : dV ≤ F_act.card := by dsimp [dV]; split_ifs <;> omega
      have hdV_le_2h : dV ≤ 2 * h_max := hdV_le_F.trans hFh
      let Λ : ℕ := Nat.ceil (η * (U.card : ℝ) ^ (A_act.card - 1))
      have hΛ_ge : 4 * h_max ≤ Λ := hΛ_floor A_act.card hA2 hAh
      have hΛ_2dV : 2 * dV ≤ Λ := by omega
      have hΛ_pos : 0 < Λ := by omega
      let eIn : A_act ≃ Fin A_act.card := Fintype.equivFinOfCardEq (Fintype.card_coe A_act)
      let eFr : F_act ≃ Fin F_act.card := Fintype.equivFinOfCardEq (Fintype.card_coe F_act)
      let toFin (w : A_act → ↥U) : Fin A_act.card → ↥U := fun j => w (eIn.symm j)
      let fromFin (w : Fin A_act.card → ↥U) : A_act → ↥U := fun a => w (eIn a)
      have hto_from : Function.LeftInverse fromFin toFin := fun w => by
        funext a; simp [fromFin, toFin]
      have hinj_to : Function.Injective toFin := hto_from.injective
      let Tfin : Finset (Fin A_act.card → ↥U) := T.image toFin
      let fFin (w : Fin A_act.card → ↥U) (j : Fin F_act.card) : ↥C :=
        if h : f (fromFin w) (eFr.symm j).1 ∈ C then ⟨f (fromFin w) (eFr.symm j).1,
          h⟩ else ⟨0, h0C⟩
      have hfFin_val (w : A_act → ↥U) (hw : w ∈ T) (j : Fin F_act.card) :
          (fFin (toFin w) j).1 = f w (eFr.symm j).1 := by
        have hmem : f w (eFr.symm j).1 ∈ C := (heq w hw).2.1 _ (eFr.symm j).2
        simp [fFin, hto_from w, hmem]
      obtain ⟨T_ass_fin, T_un_fin, pickFin, loadFin, hdisj, hunion, hpick_card, hload_le,
        hload_eq, hload_sum, hun_cond⟩ := greedy_load_cap_sweep Tfin fFin Λ
      have hTcard_split : T_ass_fin.card + T_un_fin.card = T.card := by
        rw [← card_union_of_disjoint hdisj, hunion, card_image_of_injective T hinj_to]
      by_cases hass : (T.card : ℝ) / 2 ≤ (T_ass_fin.card : ℝ)
      · exact recursive_absorb_assigned h_max hh_max C h0C U hUne hr0 hr1
          hB0 N A_act K F_act E c₀ T V_bound u b f hAh hFh hKA hl hc₀0
            hc₀1 hΛ_small hdense hVb heq hnotbase hA2 eIn eFr T_ass_fin pickFin loadFin
              (subset_union_left.trans hunion.le) hpick_card hload_le hload_eq hass
      · -- Use the distribution of heavy letters.
        push Not at hass
        have hun_dense : (c₀ / 2) * (U.card : ℝ) ^ A_act.card ≤ (T_un_fin.card : ℝ) := by
          have : (T.card : ℝ) / 2 ≤ (T_un_fin.card : ℝ) := by
            have hcast : (T_ass_fin.card : ℝ) + (T_un_fin.card : ℝ) = (T.card : ℝ) := by
              exact_mod_cast hTcard_split
            linarith
          linarith
        let V_heavy (a : I_in) (x : ↥U) : Finset G :=
          if ha : a ∈ A_act then
            (univ.filter fun v : ↥C => Λ - dV < loadFin (eIn ⟨a, ha⟩) x v).image Subtype.val
          else ∅
        have hVh_sub (a : I_in) (x : ↥U) : V_heavy a x ⊆ C := by
          intro g hg
          dsimp [V_heavy] at hg
          split_ifs at hg with ha
          · obtain ⟨v, _, rfl⟩ := mem_image.mp hg; exact v.2
          · simp at hg
        have hVh_card (a : I_in) (x : ↥U) : ((V_heavy a x).card : ℝ) ≤ B_bound := by
          dsimp [V_heavy]
          split_ifs with ha
          · have hslice_le : (T_ass_fin.filter fun w => w (eIn ⟨a, ha⟩) = x).card ≤
                U.card ^ (A_act.card - 1) := by
              let g (w : Fin A_act.card →
                ↥U) : ↥((univ : Finset (Fin A_act.card)).erase (eIn ⟨a, ha⟩)) → ↥U :=
                fun j => w j.val
              have hinj : Set.InjOn g (T_ass_fin.filter fun w => w (eIn ⟨a, ha⟩) = x) := by
                intro w₁ hw₁ w₂ hw₂ hge
                funext j
                by_cases hj : j = eIn ⟨a, ha⟩
                · subst hj; exact (mem_filter.mp hw₁).2.trans (mem_filter.mp hw₂).2.symm
                · exact congrFun hge ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩⟩
              have hle := (card_image_of_injOn hinj).symm.le.trans (card_le_univ _)
              rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
                card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle
              exact hle
            have hsum_le : ∑ v : ↥C, loadFin (eIn ⟨a,
              ha⟩) x v ≤ dV * U.card ^ (A_act.card - 1) := by
              rw [hload_sum (eIn ⟨a, ha⟩) x]
              exact Nat.mul_le_mul_left dV hslice_le
            have hhc := load_cap_heavy_card (loadFin (eIn ⟨a,
              ha⟩) x) dV Λ (U.card ^ (A_act.card - 1))
              hsum_le hΛ_2dV
            have hΛ_lb : η * (U.card : ℝ) ^ (A_act.card - 1) ≤ (Λ : ℝ) := Nat.le_ceil _
            have hcard_le : ((V_heavy a x).card : ℝ) ≤
                ((univ.filter fun v : ↥C => Λ - dV < loadFin (eIn ⟨a,
                  ha⟩) x v).card : ℝ) := by
              dsimp [V_heavy]; rw [dite_eq_left ha]; exact_mod_cast card_image_le
            have hreal : ((univ.filter fun v : ↥C => Λ - dV < loadFin (eIn ⟨a,
              ha⟩) x v).card : ℝ) *
                (η * (U.card : ℝ) ^ (A_act.card - 1)) ≤
                2 * (dV : ℝ) * (U.card : ℝ) ^ (A_act.card - 1) := by
              have huniv_lt : ((univ.filter fun v : ↥C => Λ - dV < loadFin (eIn ⟨a,
                ha⟩) x v).card : ℝ) *
                  (Λ : ℝ) ≤ 2 * (dV : ℝ) * (U.card : ℝ) ^ (A_act.card - 1) := by
                exact_mod_cast hhc
              have hright := mul_le_mul_of_nonneg_left hΛ_lb
                (Nat.cast_nonneg (univ.filter fun v : ↥C =>
                  Λ - dV < loadFin (eIn ⟨a, ha⟩) x v).card)
              linarith
            have hdiv : ((univ.filter fun v : ↥C => Λ - dV < loadFin (eIn ⟨a,
              ha⟩) x v).card : ℝ) ≤
                2 * (dV : ℝ) / η := by
              rw [le_div_iff₀ hη0]
              have hpow_pos : 0 < (U.card : ℝ) ^ (A_act.card - 1) := by positivity
              apply le_of_mul_le_mul_right _ hpow_pos
              linarith
            have hcard_le' : (((univ.filter fun v : ↥C =>
              Λ - dV < loadFin (eIn ⟨a, ha⟩) x v).image Subtype.val).card : ℝ) ≤
                ((univ.filter fun v : ↥C => Λ - dV < loadFin (eIn ⟨a,
                  ha⟩) x v).card : ℝ) := by
              exact_mod_cast card_image_le
            exact hcard_le'.trans (hdiv.trans (hB_heavy dV hdV_le_2h))
          · simp; linarith
        let T_un : Finset (A_act → ↥U) := T_un_fin.image fromFin
        have hTun_sub : T_un ⊆ T := by
          intro w hw
          obtain ⟨wf, hwf, rfl⟩ := mem_image.mp hw
          have hwfT : wf ∈ Tfin := hunion ▸ mem_union_right T_ass_fin hwf
          obtain ⟨w₀, hw₀T, rfl⟩ := mem_image.mp hwfT
          rwa [hto_from w₀]
        have hinj_from : Set.InjOn fromFin (T_un_fin : Set (Fin A_act.card → ↥U)) := by
          intro w₁ _ w₂ _ he
          funext j
          have := congrFun he (eIn.symm j)
          simpa [fromFin] using this
        have hTun_card : T_un.card = T_un_fin.card := card_image_of_injOn hinj_from
        let target : ℕ := if K = ∅ then 3 else 2
        have htarget_eq : F_act.card - dV + 1 = target := by
          dsimp [dV, target]
          rcases hnotbase with ⟨rfl, hVhSpec⟩ | ⟨hKne, hright⟩
          · simp; omega
          · rw [ite_eq_right hKne.ne_empty, ite_eq_right hKne.ne_empty]; omega
        have hex_pat (w : A_act → ↥U) (hw : w ∈ T_un) :
            ∃ pat : F_act → Option A_act,
              (univ.filter fun p : F_act => (pat p).isSome).card = target ∧
              ∀ (p : F_act) (a : A_act), pat p = some a → f w p.1 ∈ V_heavy a.1 (w a) := by
          obtain ⟨wf, hwf, rfl⟩ := mem_image.mp hw
          have hheavy := load_cap_unassigned_heavy A_act.card F_act.card dV Λ hdV_le_F (by omega)
            (fun j v => loadFin j (wf j) v) (fun j v => hload_le j (wf j) v)
            (fFin wf) (fun P hP => by convert hun_cond wf hwf P hP)
          rw [htarget_eq] at hheavy
          obtain ⟨P_sub, hPsub, hPcard⟩ := exists_subset_card_eq hheavy
          have hpick_a (p : Fin F_act.card) (hp : p ∈ P_sub) :
              ∃ j : Fin A_act.card, Λ - dV < loadFin j (wf j) (fFin wf p) :=
            (mem_filter.mp (hPsub hp)).2
          let pat (p : F_act) : Option A_act :=
            if hp : eFr p ∈ P_sub then
              some (eIn.symm (Classical.choose (hpick_a (eFr p) hp)))
            else none
          refine ⟨pat, ?_, ?_⟩
          · have hfilt : (univ.filter fun p : F_act => (pat p).isSome) = P_sub.image eFr.symm := by
              ext p
              simp only [pat, mem_filter, mem_univ, true_and, mem_image]
              constructor
              · intro hs
                by_cases hp : eFr p ∈ P_sub
                · exact ⟨eFr p, hp, by simp⟩
                · simp [hp] at hs
              · rintro ⟨j, hj, rfl⟩
                simp [hj]
            rw [hfilt, card_image_of_injective _ eFr.symm.injective, hPcard]
          · intro p a hpa
            dsimp [pat] at hpa
            split_ifs at hpa with hp
            · have ha_eq : eIn.symm (Classical.choose (hpick_a (eFr p) hp)) = a :=
                Option.some.inj hpa
              have hlt := Classical.choose_spec (hpick_a (eFr p) hp)
              have hmem_T : fromFin wf ∈ T := hTun_sub hw
              have htf : toFin (fromFin wf) = wf := by funext j; simp [toFin, fromFin]
              have hfv : (fFin wf (eFr p)).1 = f (fromFin wf) p.1 := by
                have := hfFin_val (fromFin wf) hmem_T (eFr p)
                simpa [htf] using this
              dsimp [V_heavy]
              rw [dite_eq_left a.2]
              refine mem_image.mpr ⟨fFin wf (eFr p), mem_filter.mpr ⟨mem_univ _, ?_⟩, hfv⟩
              have hj : eIn a = Classical.choose (hpick_a (eFr p) hp) := by
                rw [← ha_eq]; simp
              have hwx : fromFin wf a = wf (eIn a) := rfl
              rw [hwx, hj]
              exact hlt
        let patOf (w : A_act → ↥U) : F_act → Option A_act :=
          if hw : w ∈ T_un then Classical.choose (hex_pat w hw) else fun _ => none
        let bucket (pat : F_act → Option A_act) : Finset (A_act → ↥U) :=
          T_un.filter fun w => patOf w = pat
        have hpat_card : Fintype.card (F_act → Option A_act) ≤ (h_max + 1) ^ (2 * h_max) := by
          rw [Fintype.card_fun, Fintype.card_option, Fintype.card_coe, Fintype.card_coe]
          exact (Nat.pow_le_pow_left (by omega) F_act.card).trans
            (Nat.pow_le_pow_right (by omega) hFh)
        have hcov : T_un ⊆ univ.biUnion bucket := fun w hw =>
          mem_biUnion.mpr ⟨patOf w, mem_univ _, mem_filter.mpr ⟨hw, rfl⟩⟩
        obtain ⟨pat, _, hmax⟩ := exists_max_image (univ : Finset (F_act → Option A_act))
          (fun p => (bucket p).card) univ_nonempty
        have hT1_mul := (card_le_card hcov).trans (card_biUnion_le.trans (sum_le_sum hmax))
        rw [sum_const, card_univ, smul_eq_mul] at hT1_mul
        let T₁ := bucket pat
        have hT1_sub : T₁ ⊆ T := (filter_subset _ _).trans hTun_sub
        have hT1_dense : (c₀ / densityFactor h_max) * (U.card :
          ℝ) ^ A_act.card ≤ (T₁.card : ℝ) := by
          have hcardT_le : (T_un.card : ℝ) ≤ ((h_max + 1 : ℝ) ^ (2 * h_max)) *
            (T₁.card : ℝ) := by
            have hcast : (T_un.card : ℝ) ≤ (Fintype.card (F_act →
              Option A_act) : ℝ) * (T₁.card : ℝ) := by
              exact_mod_cast hT1_mul
            have hp : (Fintype.card (F_act →
              Option A_act) : ℝ) ≤ (h_max + 1 : ℝ) ^ (2 * h_max) := by
              exact_mod_cast hpat_card
            exact hcast.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
          have hright : (c₀ / 2) * (U.card : ℝ) ^ A_act.card ≤ (T_un.card : ℝ) := by
            rw [hTun_card]; exact hun_dense
          have hstep_pos : 0 < densityFactor h_max := densityFactor_pos h_max
          rw [div_mul_eq_mul_div, div_le_iff₀ hstep_pos]
          unfold densityFactor
          linarith
        have hT1_ne : T₁.Nonempty := by
          apply card_pos.mp
          have : 0 < (c₀ / densityFactor h_max) * (U.card : ℝ) ^ A_act.card := by
            have := densityFactor_pos h_max; positivity
          exact_mod_cast lt_of_lt_of_le this hT1_dense
        obtain ⟨w_rep, hw_rep⟩ := hT1_ne
        have hw_rep_un : w_rep ∈ T_un := (mem_filter.mp hw_rep).1
        have hpat_eq : Classical.choose (hex_pat w_rep hw_rep_un) = pat := by
          have := (mem_filter.mp hw_rep).2
          simpa [patOf, hw_rep_un] using this
        have hpat_spec := hpat_eq ▸ Classical.choose_spec (hex_pat w_rep hw_rep_un)
        have hpat_mem : ∀ w ∈ T₁, ∀ (p : F_act) (a : A_act), pat p = some a →
            f w p.1 ∈ V_heavy a.1 (w a) := by
          intro w hw p a hpa
          have hw_un : w ∈ T_un := (mem_filter.mp hw).1
          have hp_eq : Classical.choose (hex_pat w hw_un) = pat := by
            have := (mem_filter.mp hw).2
            simpa [patOf, hw_un] using this
          exact (hp_eq ▸ Classical.choose_spec (hex_pat w hw_un)).2 p a hpa
        let K_fin : Finset (Fin A_act.card) := K.attach.image fun a => eIn ⟨a.1, hKA a.2⟩
        have hKfin_card : K_fin.card = K.card := by
          have hinj : Function.Injective (fun a : ↥K => eIn ⟨a.1,
            hKA a.2⟩) := fun a₁ a₂ h => by
            apply Subtype.ext
            exact congrArg (fun x : A_act => x.1) (eIn.injective h)
          rw [card_image_of_injective _ hinj, card_attach]
        have hKfin_mem (a : A_act) : eIn a ∈ K_fin ↔ a.1 ∈ K := by
          simp only [K_fin, mem_image, mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨x, hxK, hx⟩
            have : (⟨x, hKA hxK⟩ : A_act) = a := eIn.injective hx
            simpa [← this] using hxK
          · intro haK
            exact ⟨a.1, haK, rfl⟩
        have hKfin_empty : K_fin = ∅ ↔ K = ∅ := by
          rw [← card_eq_zero, ← card_eq_zero, hKfin_card]
        let owners (j : Fin A_act.card) : ℕ :=
          (univ.filter fun p : F_act => pat p = some (eIn.symm j)).card
        have howners_sum : ∑ j : Fin A_act.card, owners j = if K_fin = ∅ then 3 else 2 := by
          have hfib : (univ.filter fun p : F_act => (pat p).isSome).card =
              ∑ j : Fin A_act.card, owners j := by
            have hcard := card_eq_sum_card_fiberwise
              (s := univ.filter fun p : F_act => (pat p).isSome)
              (t := (univ : Finset (Fin A_act.card)))
              (f := fun p => match pat p with | some a => eIn a | none => ⟨0, by omega⟩)
              (fun _ _ => mem_univ _)
            rw [hcard]
            refine sum_congr rfl fun j _ => congrArg card ?_
            ext p
            simp only [mem_filter, mem_univ, true_and]
            cases hpp : pat p with
            | none => simp
            | some a =>
              simp only [Option.isSome_some, true_and, Option.some.injEq]
              constructor
              · intro he; exact ((eIn.symm_apply_eq).mpr he.symm).symm
              · intro he; rw [he]; simp
          rw [← hfib, hpat_spec.1]
          dsimp [target]
          by_cases hK0 : K = ∅
          · simp [hK0, hKfin_empty.mpr hK0]
          · simp [hK0, (not_iff_not.mpr hKfin_empty).mpr hK0]
        have hdich := load_cap_ownership_dichotomy A_act.card (Fintype.card I_out) F_act.card K_fin
          hl (by rwa [hKfin_card])
          (by
            rcases hnotbase with ⟨hzero, hVhSpec⟩ | ⟨hne, hright⟩
            · exact .inl ⟨hKfin_empty.mpr hzero, hVhSpec⟩
            · exact .inr ⟨card_pos.mp (by rw [hKfin_card]; exact card_pos.mpr hne), hright⟩)
          owners howners_sum
        have hc1_pos : 0 < c₀ / densityFactor h_max :=
          div_pos hc₀0 (densityFactor_pos h_max)
        have hc1_le1 : c₀ / densityFactor h_max ≤ 1 :=
          (div_le_self hc₀0.le (densityFactor_ge_one h_max)).trans hc₀1
        have hc_eq : (c₀ / densityFactor h_max) / densityFactor h_max ^ N = c_min := by
          dsimp [c_min]; rw [div_div, ← pow_succ']
        let absorbed : Prop :=
          ∃ (S_mark : Finset G) (Y : Finset ↥U),
            (S_mark.card : ℝ) ≤
              ((N + 1 : ℕ) : ℝ) * (1 + 2 * B_bound) +
              (2 * (h_max : ℝ)) *
                (2 * r * (C.card : ℝ) + 256 * (2 * (h_max : ℝ)) / c_min) +
              (1 + (h_max : ℝ) * B_bound) *
                hitMarkBudget h_max c_min r (U.card : ℝ) ∧
            (U.card : ℝ) ≤
              max (1 / c_min)
                (hitLossConst h_max c_min) * (Y.card : ℝ) ∧
            ∀ x ∈ Y, (x : G) ∈ (2 : ℕ) • C + (E + signedBall (5 *
              (A_act.card + F_act.card)) S_mark)
        rcases hdich with hfixed | howners
        · have absorbFixed : absorbed := by
            obtain ⟨j_star, hj_own, hl_new, hinv_new, hdec_new⟩ := hfixed
            let a_star : A_act := eIn.symm j_star
            let O_set : Finset I_free :=
              F_act.attach.filter (fun p => pat p = some a_star) |>.image Subtype.val
            have hO_sub : O_set ⊆ F_act := fun p hp => by
              obtain ⟨q, _, rfl⟩ := mem_image.mp hp; exact q.2
            have hO_card : O_set.card = owners j_star := by
              rw [card_image_of_injective _ Subtype.val_injective]
              refine Finset.card_bij (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
              · intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
              · intro p hp; exact ⟨p, mem_filter.mpr ⟨mem_attach _ _,
                  (mem_filter.mp hp).2⟩, rfl⟩
            have hfib_gen : ∀ (S_set : Finset (A_act → ↥U)),
                ∑ x : ↥U, (S_set.filter fun w => w a_star = x).card = S_set.card := fun S_set =>
              (card_eq_sum_card_fiberwise (s := S_set) (f := fun w => w a_star)
                (fun _ _ => mem_univ _)).symm
            have hfib_sum : ∑ x : ↥U, (T₁.filter fun w => w a_star = x).card = T₁.card :=
              hfib_gen T₁
            obtain ⟨x_star, _, hx_max⟩ := exists_max_image (univ : Finset ↥U)
              (fun x => (T₁.filter fun w => w a_star = x).card) univ_nonempty
            have hx_dense : (c₀ / densityFactor h_max) * (U.card : ℝ) ^ (A_act.card - 1) ≤
                ((T₁.filter fun w => w a_star = x_star).card : ℝ) := by
              have hcardT₁_le : (T₁.card : ℝ) ≤ (U.card : ℝ) * ((T₁.filter fun w =>
                w a_star = x_star).card : ℝ) := by
                have hnat : T₁.card ≤ U.card * (T₁.filter fun w => w a_star =
                  x_star).card := by
                  rw [← hfib_sum]
                  calc
                    ∑ x : ↥U, (T₁.filter fun w => w a_star = x).card
                        ≤ ∑ _x : ↥U, (T₁.filter fun w =>
                          w a_star = x_star).card := sum_le_sum hx_max
                    _ = U.card * (T₁.filter fun w => w a_star = x_star).card := by
                      simp
                exact_mod_cast hnat
              have hpow : (U.card : ℝ) * (U.card : ℝ) ^ (A_act.card -
                1) = (U.card : ℝ) ^ A_act.card := by
                conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ A_act.card by omega), pow_succ']
              apply le_of_mul_le_mul_left _ hMpos
              calc
                (U.card : ℝ) * ((c₀ / densityFactor h_max) * (U.card :
                  ℝ) ^ (A_act.card - 1))
                    = (c₀ / densityFactor h_max) * ((U.card : ℝ) *
                      (U.card : ℝ) ^ (A_act.card - 1)) := by ring
                _ = (c₀ / densityFactor h_max) * (U.card : ℝ) ^ A_act.card := by rw [hpow]
                _ ≤ (T₁.card : ℝ) := hT1_dense
                _ ≤ (U.card : ℝ) * ((T₁.filter fun w => w a_star = x_star).card : ℝ) :=
                  hcardT₁_le
            let A_act' : Finset I_in := A_act.erase a_star.1
            let K' : Finset I_in := K.erase a_star.1
            let F_act' : Finset I_free := F_act \ O_set
            have hA'_card : A_act'.card = A_act.card - 1 := card_erase_of_mem a_star.2
            have hF'_card : F_act'.card = F_act.card - owners j_star := by
              rw [card_sdiff_of_subset hO_sub, hO_card]
            have hK'_card : K'.card = (K_fin.erase j_star).card := by
              by_cases haK : a_star.1 ∈ K
              · have hjK : j_star ∈ K_fin := by
                  have := (hKfin_mem a_star).mpr haK
                  simpa [a_star] using this
                rw [card_erase_of_mem haK, card_erase_of_mem hjK, hKfin_card]
              · have hjK : j_star ∉ K_fin := by
                  intro h
                  exact haK ((hKfin_mem a_star).mp (by simpa [a_star] using h))
                dsimp only [K']
                rw [erase_eq_of_notMem haK, erase_eq_of_notMem hjK, hKfin_card]
            let chosen : Finset G :=
              {x_star.1} ∪ (if a_star.1 ∈ K then V_bound a_star.1 x_star else ∅) ∪
                V_heavy a_star.1 x_star
            have hChosen_card : (chosen.card : ℝ) ≤ 1 + 2 * B_bound := by
              have hcardS_le : chosen.card ≤ 1 +
                  (if a_star.1 ∈ K then V_bound a_star.1 x_star else ∅).card +
                  (V_heavy a_star.1 x_star).card := by
                calc
                  chosen.card ≤ ({x_star.1} ∪ (if a_star.1 ∈
                    K then V_bound a_star.1 x_star else ∅)).card +
                      (V_heavy a_star.1 x_star).card := card_union_le _ _
                  _ ≤ ({x_star.1} : Finset G).card +
                      (if a_star.1 ∈ K then V_bound a_star.1 x_star else ∅).card +
                      (V_heavy a_star.1 x_star).card := Nat.add_le_add_right (card_union_le _ _) _
                  _ = _ := by simp
              have hright : ((if a_star.1 ∈ K then V_bound a_star.1 x_star else ∅).card :
                ℝ) ≤ B_bound := by
                split_ifs with haK
                · exact (hVb a_star.1 haK x_star).2
                · simp; linarith
              have hcard := hVh_card a_star.1 x_star
              have h1r : (chosen.card : ℝ) ≤ 1 +
                  ((if a_star.1 ∈ K then V_bound a_star.1 x_star else ∅).card : ℝ) +
                  ((V_heavy a_star.1 x_star).card : ℝ) := by exact_mod_cast hcardS_le
              linarith
            let E_new : Finset G := E + signedBall (2 + O_set.card) chosen
            let restrict (w : A_act → ↥U) : A_act' → ↥U := fun a =>
              w ⟨a.1, mem_of_mem_erase a.2⟩
            let extend (w' : A_act' → ↥U) : A_act → ↥U := fun a =>
              if h : a.1 = a_star.1 then x_star else w' ⟨a.1, mem_erase.mpr ⟨h, a.2⟩⟩
            have hExt_res (w : A_act → ↥U) (hwx : w a_star = x_star) :
              extend (restrict w) = w := by
              funext a
              dsimp [extend, restrict]
              split_ifs with h
              · have ha_eq : a = a_star := Subtype.ext h
                rw [ha_eq, hwx]
              · rfl
            let T' : Finset (A_act' → ↥U) := (T₁.filter fun w =>
              w a_star = x_star).image restrict
            have hT'_card : T'.card = (T₁.filter fun w => w a_star = x_star).card := by
              apply card_image_of_injOn
              intro w₁ hw₁ w₂ hw₂ hre
              rw [← hExt_res w₁ (mem_filter.mp hw₁).2,
                ← hExt_res w₂ (mem_filter.mp hw₂).2, hre]
            obtain ⟨S_rec, Y, hSrec_card, hY_rec, habs_rec⟩ :=
              ih A_act' K' F_act' E_new (c₀ / densityFactor h_max) T' V_bound
                (fun w' j => u (extend w') j) (fun w' a => b (extend w') a) (fun w' p =>
                  f (extend w') p)
                (by rw [hA'_card, hF'_card]; omega)
                (by rw [hA'_card]; omega)
                (by rw [hF'_card]; omega)
                (erase_subset_erase a_star.1 hKA)
                (by rw [hA'_card]; exact hl_new)
                (by rw [hA'_card, hF'_card, hK'_card]; exact hinv_new)
                hc1_pos hc1_le1
                (by intro k hk2 hkh; rw [hc_eq]; exact hΛ_small k hk2 hkh)
                (by rw [hT'_card, hA'_card]; exact hx_dense)
                (fun a ha x => hVb a (mem_of_mem_erase ha) x)
                (fun w' hw' => by
                  obtain ⟨w, hw_filt, rfl⟩ := mem_image.mp hw'
                  obtain ⟨hwT1, hwx⟩ := mem_filter.mp hw_filt
                  have hex_eq : extend (restrict w) = w := hExt_res w hwx
                  obtain ⟨hb_m, hf_m, hsum_E⟩ := heq w (hT1_sub hwT1)
                  refine ⟨fun a ha => ?_, fun p hp => ?_, ?_⟩
                  · rw [hex_eq]
                    exact hb_m a (mem_of_mem_erase ha)
                  · rw [hex_eq]
                    exact hf_m p (mem_sdiff.mp hp).1
                  · rw [hex_eq]
                    -- Move `x_star`, `b w a_star` (if `a_star ∈ K`), and `∑_{p ∈ O_set} f w
                    -- p` into `signedBall`.
                    have hsum_A : (∑ a : A_act, (w a : G)) =
                        (x_star : G) + ∑ a : A_act', (restrict w a : G) := by
                      rw [← hwx, ← Finset.add_sum_erase _ _ (mem_univ a_star)]
                      congr 1
                      refine Finset.sum_bij (fun a _ => ⟨a.1,
                        mem_erase.mpr ⟨fun h => (mem_erase.mp ‹_›).1 (Subtype.ext h),
                          a.2⟩⟩)
                        ?_ ?_ ?_ ?_
                      · intro a _; exact mem_univ _
                      · intro a₁ _ a₂ _ h; exact Subtype.ext (congrArg (fun x :
                          A_act' => x.1) h)
                      · intro a' _
                        refine ⟨⟨a'.1, mem_of_mem_erase a'.2⟩,
                          mem_erase.mpr ⟨?_, mem_univ _⟩, rfl⟩
                        intro h; exact (mem_erase.mp a'.2).1 (congrArg Subtype.val h)
                      · intro a _; rfl
                    have hsum_F : (∑ p ∈ F_act, f w p) =
                        (∑ p ∈ F_act', f w p) + ∑ p ∈ O_set, f w p := by
                      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hO_sub]
                    have hball_x : (x_star : G) ∈ signedBall 1 chosen :=
                      mem_signedBall_one (mem_union_left _ (mem_union_left _
                        (mem_singleton_self _)))
                    have hball_O : (∑ p ∈ O_set, f w p) ∈ signedBall O_set.card chosen := by
                      refine sum_mem_signedBall_card O_set (f w) chosen fun p hp => ?_
                      obtain ⟨⟨q, hqF⟩, hq_filt, rfl⟩ := mem_image.mp hp
                      have hqpat : pat ⟨q, hqF⟩ = some a_star := (mem_filter.mp hq_filt).2
                      have hvh : f w q ∈ V_heavy a_star.1 (w a_star) :=
                        hpat_mem w hwT1 ⟨q, hqF⟩ a_star hqpat
                      rw [hwx] at hvh
                      exact mem_union_right _ hvh
                    by_cases haK : a_star.1 ∈ K
                    · have hsum_K : (∑ a ∈ K, b w a) = b w a_star.1 + ∑ a ∈ K', b w a :=
                        (Finset.add_sum_erase K (b w) haK).symm
                      have hball_b : b w a_star.1 ∈ signedBall 1 chosen := by
                        apply mem_signedBall_one
                        refine mem_union_left _ (mem_union_right _ ?_)
                        rw [ite_eq_left haK, ← hwx]
                        exact hb_m a_star.1 haK
                      have hcomb : b w a_star.1 + (∑ p ∈ O_set, f w p) - (x_star : G) ∈
                          signedBall (2 + O_set.card) chosen := by
                        have hadd := signedBall_add_mem hball_b hball_O
                        have hright := signedBall_sub_mem hadd hball_x
                        exact signedBall_mono_radius (by omega) chosen hright
                      have hrel :
                          (∑ a : A_act', (restrict w a : G)) - (∑ j : I_out, (u w j : G)) -
                            (∑ a ∈ K', b w a) - (∑ p ∈ F_act', f w p) =
                          ((∑ a : A_act, (w a : G)) - (∑ j : I_out, (u w j : G)) -
                            (∑ a ∈ K, b w a) - (∑ p ∈ F_act, f w p)) +
                          (b w a_star.1 + (∑ p ∈ O_set, f w p) - (x_star : G)) := by
                        rw [hsum_A, hsum_K, hsum_F]; abel
                      rw [hrel]
                      exact add_mem_add hsum_E hcomb
                    · have hK'_eq : K' = K := erase_eq_of_notMem haK
                      have hcomb : (∑ p ∈ O_set, f w p) - (x_star : G) ∈
                          signedBall (2 + O_set.card) chosen :=
                        signedBall_mono_radius (by omega) chosen (signedBall_sub_mem
                          hball_O hball_x)
                      have hrel :
                          (∑ a : A_act', (restrict w a : G)) - (∑ j : I_out, (u w j : G)) -
                            (∑ a ∈ K', b w a) - (∑ p ∈ F_act', f w p) =
                          ((∑ a : A_act, (w a : G)) - (∑ j : I_out, (u w j : G)) -
                            (∑ a ∈ K, b w a) - (∑ p ∈ F_act, f w p)) +
                          ((∑ p ∈ O_set, f w p) - (x_star : G)) := by
                        rw [hsum_A, hK'_eq, hsum_F]; abel
                      rw [hrel]
                      exact add_mem_add hsum_E hcomb)
            let S_mark : Finset G := chosen ∪ S_rec
            refine ⟨S_mark, Y, ?_, ?_, ?_⟩
            · rw [hc_eq] at hSrec_card
              have hcardS_le : (S_mark.card : ℝ) ≤ (chosen.card : ℝ) +
                (S_rec.card : ℝ) := by
                exact_mod_cast card_union_le chosen S_rec
              have hN1 : ((N + 1 : ℕ) : ℝ) * (1 + 2 * B_bound) =
                  (1 + 2 * B_bound) + (N : ℝ) * (1 + 2 * B_bound) := by push_cast; ring
              linarith
            · rwa [hc_eq] at hY_rec
            · intro x hx
              have huniv_lt := habs_rec x hx
              have hsub_E : E_new + signedBall (5 * (A_act'.card + F_act'.card)) S_rec ⊆
                  E + signedBall (5 * (A_act.card + F_act.card)) S_mark := by
                intro z hz
                obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := mem_add.mp hz
                obtain ⟨e, he, s₁, hs₁, rfl⟩ := mem_add.mp hz₁
                have hs₁' : s₁ ∈ signedBall (2 + O_set.card) S_mark :=
                  signedBall_subset_signedBall subset_union_left hs₁
                have hs₂' : z₂ ∈ signedBall (5 * (A_act'.card + F_act'.card)) S_mark :=
                  signedBall_subset_signedBall subset_union_right hz₂
                have hrad : (2 + O_set.card) + 5 * (A_act'.card + F_act'.card) ≤
                    5 * (A_act.card + F_act.card) := by
                  have hown_le : owners j_star ≤ F_act.card := by
                    rw [← hO_card]; exact card_le_card hO_sub
                  rw [hO_card, hA'_card, hF'_card]
                  omega
                refine mem_add.mpr ⟨e, he, s₁ + z₂,
                  signedBall_mono_radius hrad S_mark (signedBall_add_mem hs₁' hs₂'), by abel⟩
              exact add_subset_add_left hsub_E huniv_lt
          exact absorbFixed
        · have absorbOwners : absorbed := by
            obtain ⟨hK0_own, hnotK1, hdisj_add, hcard_add2, hinv_add, hdec_add⟩ := howners
            let K_add_fin : Finset (Fin A_act.card) := univ.filter fun j => owners j = 1
            let K_add : Finset I_in := K_add_fin.image fun j => (eIn.symm j).1
            have hKadd_sub : K_add ⊆ A_act := fun a ha => by
              obtain ⟨j, _, rfl⟩ := mem_image.mp ha; exact (eIn.symm j).2
            have hKadd_card : K_add.card = K_add_fin.card :=
              card_image_of_injective _ (Subtype.val_injective.comp eIn.symm.injective)
            have hK_disj_add : Disjoint K K_add := by
              rw [disjoint_left]
              intro a haK haAdd
              obtain ⟨j, hj, rfl⟩ := mem_image.mp haAdd
              have hjK : j ∈ K_fin := by
                have := (hKfin_mem (eIn.symm j)).mpr haK
                simpa using this
              exact disjoint_left.mp hdisj_add hjK hj
            have hex_p (a : I_in) (ha : a ∈ K_add) :
                ∃ p : F_act, pat p = some ⟨a, hKadd_sub ha⟩ := by
              obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
              have huniv_eq : (univ.filter fun p : F_act => pat p = some (eIn.symm j)).card = 1 :=
                (mem_filter.mp hj).2
              obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (univ.filter fun p : F_act =>
                pat p = some (eIn.symm j)).card)
              exact ⟨p, (mem_filter.mp hp).2⟩
            let p_of (a : I_in) : Option I_free :=
              if ha : a ∈ K_add then some (Classical.choose (hex_p a ha)).1 else none
            let F_used : Finset I_free := K_add.attach.image fun a =>
              (Classical.choose (hex_p a.1 a.2)).1
            have hFused_sub : F_used ⊆ F_act := fun p hp => by
              obtain ⟨a, _, rfl⟩ := mem_image.mp hp; exact (Classical.choose (hex_p a.1 a.2)).2
            have hp_inj : Function.Injective (fun a : ↥K_add =>
              (Classical.choose (hex_p a.1 a.2)).1) := by
              intro a₁ a₂ heq'
              have hp_eq : Classical.choose (hex_p a₁.1 a₁.2) =
                Classical.choose (hex_p a₂.1 a₂.2) :=
                Subtype.ext heq'
              have huniv_lt := Classical.choose_spec (hex_p a₁.1 a₁.2)
              have hright := Classical.choose_spec (hex_p a₂.1 a₂.2)
              rw [hp_eq] at huniv_lt
              have ha_eq : (⟨a₁.1, hKadd_sub a₁.2⟩ : A_act) = ⟨a₂.1,
                hKadd_sub a₂.2⟩ :=
                Option.some.inj (huniv_lt.symm.trans hright)
              exact Subtype.ext (congrArg (fun x : A_act => x.1) ha_eq)
            have hFused_card : F_used.card = K_add.card := by
              rw [card_image_of_injective _ hp_inj, card_attach]
            let K' : Finset I_in := K ∪ K_add
            let F_act' : Finset I_free := F_act \ F_used
            have hF'_card : F_act'.card = F_act.card - K_add_fin.card := by
              rw [card_sdiff_of_subset hFused_sub, hFused_card, hKadd_card]
            have hK'_card : K'.card = (K_fin ∪ K_add_fin).card := by
              rw [card_union_of_disjoint hK_disj_add, card_union_of_disjoint hdisj_add,
                hKfin_card, hKadd_card]
            let V_bound' (a : I_in) (x : ↥U) : Finset G :=
              if a ∈ K then V_bound a x else V_heavy a x
            let b' (w : A_act → ↥U) (a : I_in) : G :=
              if ha : a ∈ K then b w a
              else if ha2 : a ∈ K_add then f w (Classical.choose (hex_p a ha2)).1
              else 0
            obtain ⟨S_rec, Y, hSrec_card, hY_rec, habs_rec⟩ :=
              ih A_act K' F_act' E (c₀ / densityFactor h_max) T₁ V_bound' u b' f
                (by rw [hF'_card]; dsimp only [K_add_fin]; omega)
                hAh
                (by rw [hF'_card]; omega)
                (union_subset hKA hKadd_sub)
                hl
                (by rw [hK'_card, hF'_card]; exact hinv_add)
                hc1_pos hc1_le1
                (by intro k hk2 hkh; rw [hc_eq]; exact hΛ_small k hk2 hkh)
                hT1_dense
                (fun a ha x => by
                  dsimp [V_bound']
                  split_ifs with haK
                  · exact hVb a haK x
                  · exact ⟨hVh_sub a x, hVh_card a x⟩)
                (fun w hwT1 => by
                  obtain ⟨hb_m, hf_m, hsum_E⟩ := heq w (hT1_sub hwT1)
                  refine ⟨fun a ha => ?_, fun p hp => hf_m p (mem_sdiff.mp hp).1, ?_⟩
                  · dsimp [b', V_bound']
                    by_cases haK : a ∈ K
                    · simp [haK, hb_m a haK]
                    · have ha2 : a ∈ K_add := (mem_union.mp ha).resolve_left haK
                      simp only [haK, ↓reduceDIte, ↓reduceIte, ha2]
                      exact hpat_mem w hwT1 (Classical.choose (hex_p a ha2)) ⟨a, hKadd_sub ha2⟩
                        (Classical.choose_spec (hex_p a ha2))
                  · -- Exact identity: `∑_{K ∪ K_add} b' w + ∑_{F_act \ F_used} f w = ∑_K
                    -- b w + ∑_{F_act} f w`.
                    have hsum_K' : (∑ a ∈ K', b' w a) = (∑ a ∈ K,
                      b w a) + ∑ p ∈ F_used, f w p := by
                      rw [sum_union hK_disj_add]
                      congr 1
                      · exact sum_congr rfl fun a haK => by simp [b', haK]
                      · calc
                          ∑ a ∈ K_add, b' w a
                              = ∑ a ∈ K_add.attach,
                                f w (Classical.choose (hex_p a.1 a.2)).1 := by
                            rw [← sum_attach K_add (b' w)]
                            refine sum_congr rfl fun a _ => ?_
                            have hnotK : a.1 ∉ K := disjoint_right.mp hK_disj_add a.2
                            simp [b', hnotK, a.2]
                          _ = ∑ p ∈ F_used, f w p := by
                            symm
                            exact Finset.sum_image (f := f w) hp_inj.injOn
                    have hsum_F : (∑ p ∈ F_act, f w p) =
                        (∑ p ∈ F_act', f w p) + ∑ p ∈ F_used, f w p := by
                      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hFused_sub]
                    have hrel :
                        (∑ a : A_act, (w a : G)) - (∑ j : I_out, (u w j : G)) -
                          (∑ a ∈ K', b' w a) - (∑ p ∈ F_act', f w p) =
                        (∑ a : A_act, (w a : G)) - (∑ j : I_out, (u w j : G)) -
                          (∑ a ∈ K, b w a) - (∑ p ∈ F_act, f w p) := by
                      rw [hsum_K', hsum_F]; abel
                    rwa [hrel])
            refine ⟨S_rec, Y, ?_, ?_, ?_⟩
            · rw [hc_eq] at hSrec_card
              have hB_nn : 0 ≤ 1 + 2 * B_bound := by positivity
              have hN1 : ((N + 1 : ℕ) : ℝ) * (1 + 2 * B_bound) =
                  (1 + 2 * B_bound) + (N : ℝ) * (1 + 2 * B_bound) := by push_cast; ring
              linarith
            · rwa [hc_eq] at hY_rec
            · intro x hx
              have hrad : 5 * (A_act.card + F_act'.card) ≤ 5 * (A_act.card + F_act.card) := by
                rw [hF'_card]; omega
              exact add_subset_add_left (add_subset_add_left
                (signedBall_mono_radius hrad S_rec)) (habs_rec x hx)
          exact absorbOwners

end

end TripleSums
