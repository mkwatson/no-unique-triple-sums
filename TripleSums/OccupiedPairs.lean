/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Compression
public import TripleSums.Digits
public import TripleSums.SinglePoolMatching

/-!
We compare two representations of an occupied pair and bound the cost of the exceptional
letters. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise

/-! ### Explicit real and algebraic inequalities -/

section Inequalities

/-- Elementary bound `Real.log y ≤ 2 * Real.sqrt y` for all `y > 0`. -/
lemma log_le_sqrt_mul_two {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hlogsqrt_le : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at hlogsqrt_le
  linarith

/-- Small-alphabet ball volume bound: given `K_N ≥ 1` and `δ > 0`, there exists `H₀ ≥ 1` such
that any set `W` of size `|W| ≤ s / H₀` has `log |ballOn W (K_N * s)| ≤ δ * s`. -/
lemma exists_small_ball_ratio (K_N : ℕ) (hK : 1 ≤ K_N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ H₀ : ℕ, 1 ≤ H₀ ∧
      ∀ (H : Type*) [AddCommGroup H] [DecidableEq H] (W : Finset H) (s : ℕ),
        1 ≤ s → W.card * H₀ ≤ s →
        Real.log ((ballOn W (K_N * s)).card : ℝ) ≤ δ * (s : ℝ) := by
  let m : ℕ := Nat.ceil (6 * ((K_N : ℝ) + 1) / δ) + 2
  have hm2 : 2 ≤ m := by omega
  have hm_ge : 6 * ((K_N : ℝ) + 1) / δ ≤ (m : ℝ) := by
    have hleft := Nat.le_ceil (6 * ((K_N : ℝ) + 1) / δ)
    dsimp only [m]
    push_cast
    linarith
  refine ⟨m ^ 2, by nlinarith, ?_⟩
  intro H _ _ W s hs hW
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hBpos : (0 : ℝ) < (s : ℝ) / (m : ℝ) ^ 2 := by positivity
  have hMpos : (0 : ℝ) < (K_N : ℝ) * (s : ℝ) := by
    have : (0 : ℝ) < K_N := by exact_mod_cast hK
    positivity
  have hWB : (W.card : ℝ) ≤ (s : ℝ) / (m : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hW
  have hlog := log_card_signedBall_le_of_le (Q := W) (N := K_N * s) hBpos hMpos hWB
    (by push_cast; exact le_rfl)
  have hratio : (K_N : ℝ) * (s : ℝ) / (2 * ((s : ℝ) / (m : ℝ) ^ 2)) =
      (K_N : ℝ) * (m : ℝ) ^ 2 / 2 := by
    field_simp
  rw [hratio] at hlog
  have harg_le : 1 + (K_N : ℝ) * (m : ℝ) ^ 2 / 2 ≤ (((K_N : ℝ) + 1) * (m : ℝ)) ^ 2 := by
    have hKpos : (1 : ℝ) ≤ K_N := by exact_mod_cast hK
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hleft : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hK_le : (K_N : ℝ) ≤ (K_N : ℝ) ^ 2 := by nlinarith
    have hK_le' : (K_N : ℝ) * (m : ℝ) ^ 2 ≤ (K_N : ℝ) ^ 2 * (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hK_le (sq_nonneg (m : ℝ))
    nlinarith [sq_nonneg (m : ℝ)]
  have hlog_arg : Real.log (1 + (K_N : ℝ) * (m : ℝ) ^ 2 / 2) ≤ 2 *
    ((K_N : ℝ) + 1) * (m : ℝ) := by
    have hleft : Real.log (1 + (K_N : ℝ) * (m : ℝ) ^ 2 / 2) ≤
        2 * Real.sqrt (1 + (K_N : ℝ) * (m : ℝ) ^ 2 / 2) :=
      log_le_sqrt_mul_two (by positivity)
    have hsqrtK_le : Real.sqrt (1 + (K_N : ℝ) * (m : ℝ) ^ 2 / 2) ≤ ((K_N :
      ℝ) + 1) * (m : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, harg_le⟩
    linarith
  have hcoeff : 2 * ((s : ℝ) / (m : ℝ) ^ 2) * (1 + 2 * ((K_N : ℝ) + 1) * (m : ℝ)) ≤
      δ * (s : ℝ) := by
    have hleft : 1 + 2 * ((K_N : ℝ) + 1) * (m : ℝ) ≤ 3 * ((K_N : ℝ) + 1) * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hK1 : (1 : ℝ) ≤ K_N := by exact_mod_cast hK
      nlinarith
    have hK_le : 6 * ((K_N : ℝ) + 1) ≤ δ * (m : ℝ) := by
      rw [mul_comm δ (m : ℝ)]; exact (div_le_iff₀ hδ).mp hm_ge
    have hK_le' : 2 * (1 + 2 * ((K_N : ℝ) + 1) * (m : ℝ)) ≤ δ * (m : ℝ) ^ 2 := by nlinarith
    calc 2 * ((s : ℝ) / (m : ℝ) ^ 2) * (1 + 2 * ((K_N : ℝ) + 1) * (m : ℝ))
        = (s : ℝ) * (2 * (1 + 2 * ((K_N : ℝ) + 1) * (m : ℝ)) / (m : ℝ) ^ 2) := by ring
      _ ≤ (s : ℝ) * (δ * (m : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hK_le' (by
            positivity)) hspos.le
      _ = δ * (s : ℝ) := by field_simp
  calc Real.log ((ballOn W (K_N * s)).card : ℝ)
      ≤ 2 * ((s : ℝ) / (m : ℝ) ^ 2) * (1 + Real.log (1 + (K_N : ℝ) *
        (m : ℝ) ^ 2 / 2)) := hlog
    _ ≤ 2 * ((s : ℝ) / (m : ℝ) ^ 2) * (1 + 2 * ((K_N : ℝ) + 1) * (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ δ * (s : ℝ) := hcoeff

/-- Logarithmic wrapper around `signed_growth`: splits `log |ballOn V N|` into the
radix-product term `∑_{V \ R₀} log (k x)`, the small root ball `log |ballOn R₁ T|`, and the
error ball `log |ballOn P (T * (R_max + 1) ^ d * L)|` (`T = 2 * N + R_max * V.card`). -/
lemma log_signedBall_of_normalized {H : Type*} [AddCommGroup H] [DecidableEq H]
    {V R₀ P : Finset H} {R_max d L N : ℕ} {k : H → ℕ}
    (hRmax : 1 ≤ R_max) (hd : 1 ≤ d)
    (hR₀sub : R₀ ⊆ V) (h0R₀ : 0 ∈ R₀)
    (hk_lo : ∀ x, 1 ≤ k x)
    (hk_hi : ∀ x, k x ≤ R_max)
    (hrule : ∀ x ∈ V \ R₀, ∃ y, y ≠ x ∧ DigitLinks k V P L x y)
    (hsep : ∀ x ∈ V \ R₀, ∀ a ∈ V, x ≠ a → ∀ j : ℕ,
      1 ≤ j → j ≤ R_max ^ d →
      j • (x - a) ∉ ballOn P (2 * (R_max ^ d * (R_max + 1) ^ d * L))) :
    ∃ R₁ ⊆ V, d * R₁.card ≤ 2 * V.card + d * (R₀.card + 1) ∧
      let T := 2 * N + R_max * V.card
      Real.log ((ballOn V N).card : ℝ) ≤
        (∑ x ∈ V \ R₀, Real.log (k x : ℝ)) +
        Real.log ((ballOn R₁ T).card : ℝ) +
        Real.log ((ballOn P (T * (R_max + 1) ^ d * L)).card : ℝ) := by
  obtain ⟨R₁, hR₁V, _, hR₁card, hbound_all⟩ :=
    digit_growth (hR₀sub h0R₀) hR₀sub hk_lo hk_hi hRmax hd hrule hsep
  have hbound := hbound_all N
  let T := 2 * N + R_max * V.card
  refine ⟨R₁, hR₁V, hR₁card, ?_⟩
  have hposV : (0 : ℝ) < (ballOn V N).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_ballOn V N⟩)
  have hposR₁ : (0 : ℝ) < (ballOn R₁ T).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_ballOn R₁ _⟩)
  have hposP : (0 : ℝ) < (ballOn P (T * (R_max + 1) ^ d * L)).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_ballOn P _⟩)
  have hposProd : (0 : ℝ) < ∏ x ∈ V \ R₀, (k x : ℝ) :=
    Finset.prod_pos fun x _ => Nat.cast_pos.mpr (hk_lo x)
  have hreal : ((ballOn V N).card : ℝ) ≤
      (∏ x ∈ V \ R₀, (k x : ℝ)) *
      ((ballOn R₁ T).card : ℝ) *
      ((ballOn P (T * (R_max + 1) ^ d * L)).card : ℝ) := by
    exact_mod_cast hbound
  have hlog := Real.log_le_log hposV hreal
  rw [Real.log_mul (mul_ne_zero hposProd.ne' hposR₁.ne') hposP.ne',
    Real.log_mul hposProd.ne' hposR₁.ne',
    Real.log_prod fun x _ => (Nat.cast_pos.mpr (hk_lo x)).ne'] at hlog
  exact hlog

end Inequalities

/-! ### Coarse packing and one-step collapse -/

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

end

/-! ### Six-stage nested `ShortSum` preparation -/

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Output bundle of one six-stage nested `ShortSum` preparation on alphabet `V` (`0 ∈ V`) and
initial ball `(E, rE)`. Radius multipliers are fixed constants independent of `s`. -/
structure MatchingBalls (V E : Finset G) (rE d : ℕ) where
  /-- Mark set (`q ≤ 6` exchange test). -/
  P₁₁ : Finset G
  /-- Mark set (`q ≤ 5` exchange test). -/
  P₁₂ : Finset G
  /-- Mark set (`q ≤ 4` exchange test). -/
  P₁₃ : Finset G
  /-- Mark set (`q = 3` triple-admissibility test). -/
  P₂ₐ : Finset G
  /-- Mark set (`q = 2` unique-pairs test). -/
  P₂b : Finset G
  /-- Mark set (single-letter comparison test). -/
  P₃ : Finset G
  /-- Radius for the six-letter test. -/
  r₁₁ : ℕ
  /-- Radius for the five-letter test. -/
  r₁₂ : ℕ
  /-- Radius for the four-letter test. -/
  r₁₃ : ℕ
  /-- Radius for the triple test. -/
  r₂ₐ : ℕ
  /-- Radius for the pair test. -/
  r₂b : ℕ
  /-- Radius for the single-letter test. -/
  r₃ : ℕ
  sub_E : E ⊆ P₁₁
  sub_11 : P₁₁ ⊆ P₁₂
  sub_12 : P₁₂ ⊆ P₁₃
  sub_13 : P₁₃ ⊆ P₂ₐ
  sub_2a : P₂ₐ ⊆ P₂b
  sub_2b : P₂b ⊆ P₃
  eq_r11 : r₁₁ = 20 * rE + 7
  eq_r12 : r₁₂ = 4 * r₁₁ + 6
  eq_r13 : r₁₃ = 4 * r₁₂ + 5
  eq_r2a : r₂ₐ = 200 * r₁₃ + 4
  eq_r2b : r₂b = 20 * r₂ₐ + 3
  eq_r3 : r₃ = 200 * r₂b + 2
  match11 : ∀ h ∈ 5 • V, ∀ n ≤ 6, MatchesOn V E P₁₁ 6 (10 * rE) (7 * d ^ 7) n h
  match12 : ∀ h ∈ 5 • V, ∀ n ≤ 5,
    MatchesOn V P₁₁ P₁₂ 5 (2 * r₁₁) (6 * d ^ 6) n h
  match13 : ∀ h ∈ 5 • V, ∀ n ≤ 4,
    MatchesOn V P₁₂ P₁₃ 4 (2 * r₁₂) (5 * d ^ 5) n h
  match2a : ∀ h ∈ 2 • V, ∀ n ≤ 3,
    MatchesOn V P₁₃ P₂ₐ 3 (100 * r₁₃) (4 * d ^ 4) n h
  match2b : ∀ h ∈ V, ∀ n ≤ 2, MatchesOn V P₂ₐ P₂b 2 (10 * r₂ₐ) (3 * d ^ 3) n h
  match3 : ∀ h ∈ V, ∀ n ≤ 1, MatchesOn V P₂b P₃ 1 (100 * r₂b) (2 * d ^ 2) n h

/-- `|n • V| ≤ |V| ^ n`. -/
lemma card_nsmul_le_card_pow (V : Finset G) (n : ℕ) : (n • V).card ≤ V.card ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact Finset.card_add_le.trans (Nat.mul_le_mul_right _ ih)

/-- `|(H - qMax • V)| ≤ H.card * V.card ^ qMax`. -/
private lemma card_sub_nsmul_le (H V : Finset G) (qMax : ℕ) :
    (H - qMax • V).card ≤ H.card * V.card ^ qMax := by
  calc (H - qMax • V).card ≤ H.card * (qMax • V).card := Finset.card_sub_le
    _ ≤ H.card * V.card ^ qMax := Nat.mul_le_mul_left _ (card_nsmul_le_card_pow V qMax)

/-- Six-stage nested `ShortSum` preparation (`P₁₁ ⊆ P₁₂ ⊆ P₁₃ ⊆ P₂ₐ ⊆
  P₂b ⊆ P₃`) for the second
packing step, adding at most `84 * q * c` marks in total. -/
lemma exists_matchingBalls (V E : Finset G) (rE c d q : ℕ) (hV_mem : 0 ∈ V)
    (hc : V.card ≤ c * d) (pc : 0 < c) (pd : 0 < d)
    (hq : V.card ^ 11 * d ^ 7 < 4 ^ q) :
    ∃ B : MatchingBalls V E rE d, B.P₃.card ≤ E.card + 84 * q * c := by
  have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨0, hV_mem⟩
  have hq_bound : ∀ a b : ℕ, a ≤ 5 → b ≤ 6 →
      ((a • V) - b • V).card * d ^ (b + 1) < 4 ^ q := by
    intro a b ha hb
    have hcarda_le : ((a • V) - b • V).card ≤ V.card ^ (a + b) := by
      calc ((a • V) - b • V).card
          ≤ (a • V).card * V.card ^ b := card_sub_nsmul_le _ _ _
        _ ≤ V.card ^ a * V.card ^ b := Nat.mul_le_mul_right _ (card_nsmul_le_card_pow V a)
        _ = V.card ^ (a + b) := (pow_add _ _ _).symm
    have hcardV_le : V.card ^ (a + b) ≤ V.card ^ 11 := Nat.pow_le_pow_right hVpos (by omega)
    have hd_le : d ^ (b + 1) ≤ d ^ 7 := Nat.pow_le_pow_right pd (by omega)
    exact (Nat.mul_le_mul (hcarda_le.trans hcardV_le) hd_le).trans_lt hq
  obtain ⟨D₁₁, hD₁₁, hm₁₁⟩ :=
    short_sum_matching V (5 • V) E 6 (10 * rE) c d q hV_mem hc pc pd
    (hq_bound 5 6 le_rfl le_rfl)
  let P₁₁ := E ∪ D₁₁
  let r₁₁ := 20 * rE + 7
  obtain ⟨D₁₂, hD₁₂, hm₁₂⟩ :=
    short_sum_matching V (5 • V) P₁₁ 5 (2 * r₁₁) c d q hV_mem hc pc pd
    (hq_bound 5 5 le_rfl (by omega))
  let P₁₂ := P₁₁ ∪ D₁₂
  let r₁₂ := 4 * r₁₁ + 6
  obtain ⟨D₁₃, hD₁₃, hm₁₃⟩ :=
    short_sum_matching V (5 • V) P₁₂ 4 (2 * r₁₂) c d q hV_mem hc pc pd
    (hq_bound 5 4 le_rfl (by omega))
  let P₁₃ := P₁₂ ∪ D₁₃
  let r₁₃ := 4 * r₁₂ + 5
  obtain ⟨D₂ₐ, hD₂ₐ, hm₂ₐ⟩ :=
    short_sum_matching V (2 • V) P₁₃ 3 (100 * r₁₃) c d q hV_mem hc pc pd
    (hq_bound 2 3 (by omega) (by omega))
  let P₂ₐ := P₁₃ ∪ D₂ₐ
  let r₂ₐ := 200 * r₁₃ + 4
  have h1V : (1 : ℕ) • V = V := one_nsmul V
  obtain ⟨D₂b, hD₂b, hm₂b⟩ := short_sum_matching V V P₂ₐ 2 (10 *
    r₂ₐ) c d q hV_mem hc pc pd
    (by simpa [h1V] using hq_bound 1 2 (by omega) (by omega))
  let P₂b := P₂ₐ ∪ D₂b
  let r₂b := 20 * r₂ₐ + 3
  obtain ⟨D₃, hD₃, hm₃⟩ := short_sum_matching V V P₂b 1 (100 *
    r₂b) c d q hV_mem hc pc pd
    (by simpa [h1V] using hq_bound 1 1 (by omega) (by omega))
  let P₃ := P₂b ∪ D₃
  let r₃ := 200 * r₂b + 2
  refine ⟨{
    P₁₁ := P₁₁, P₁₂ := P₁₂, P₁₃ := P₁₃, P₂ₐ :=
      P₂ₐ, P₂b := P₂b, P₃ := P₃,
    r₁₁ := r₁₁, r₁₂ := r₁₂, r₁₃ := r₁₃, r₂ₐ :=
      r₂ₐ, r₂b := r₂b, r₃ := r₃,
    sub_E := subset_union_left,
    sub_11 := subset_union_left,
    sub_12 := subset_union_left,
    sub_13 := subset_union_left,
    sub_2a := subset_union_left,
    sub_2b := subset_union_left,
    eq_r11 := rfl, eq_r12 := rfl, eq_r13 := rfl, eq_r2a := rfl, eq_r2b := rfl, eq_r3 := rfl,
    match11 := hm₁₁, match12 := hm₁₂, match13 := hm₁₃,
    match2a := hm₂ₐ, match2b := hm₂b, match3 := hm₃ }, ?_⟩
  have hc1 := Finset.card_union_le E D₁₁
  have hc2 := Finset.card_union_le P₁₁ D₁₂
  have hc3 := Finset.card_union_le P₁₂ D₁₃
  have hc4 := Finset.card_union_le P₁₃ D₂ₐ
  have hc5 := Finset.card_union_le P₂ₐ D₂b
  have hc6 := Finset.card_union_le P₂b D₃
  have hsum : D₁₁.card + D₁₂.card + D₁₃.card + D₂ₐ.card +
    D₂b.card + D₃.card ≤ 84 * q * c := by
    nlinarith [hD₁₁, hD₁₂, hD₁₃, hD₂ₐ, hD₂b, hD₃]
  dsimp only [P₃, P₂b, P₂ₐ, P₁₃, P₁₂, P₁₁] at hc1 hc2 hc3 hc4 hc5 hc6 ⊢
  omega

/-- Constant upper bound on `B.r₃` in terms of `rE` (assuming `1 ≤ rE`). -/
lemma matching_radius_le {V E : Finset G} {rE d : ℕ} (hr : 1 ≤ rE) (B :
    MatchingBalls V E rE d) :
    B.r₃ ≤ 2 ^ 29 * rE := by
  have hleft := B.eq_r11
  have hright := B.eq_r12
  have hthird := B.eq_r13
  have hfourth := B.eq_r2a
  have hfifth := B.eq_r2b
  have hsixth := B.eq_r3
  omega

/-- Occupied-pair triple exchange with occupied outputs by projection and Pascal domination:
same as `triple_pair_exchange`, and also returns the witness `∃ x ∈ A, x -
  (a i + b i) ∈ ballOn
E rE` for each output pair `i : Fin 3`. -/
lemma triple_pair_exchange_of_occupied {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]
    {A W V E : Finset H} {rE s : ℕ} (hs : 1 ≤ s)
    (hunif : Uniform A 3 2)
    (hcov : ∀ x ∈ A, ∃ w ∈ W, ∃ v ∈ V, x - (w + v) ∈ ballOn E rE)
    (hEdom : 2 * Real.log ((ballOn E (20 * s * rE)).card : ℝ) <
      ((20 * s : ℕ) : ℝ) * Real.log (3 / 2 : ℝ))
    (hEP : Real.log ((ballOn E (3 * (20 * s) * rE)).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ))
    (t : Fin 3 → H) (htWV : ∀ i, t i ∈ W + V)
    (htocc : ∀ i, ∃ x ∈ A, x - t i ∈ ballOn E rE) :
    ∃ a b : Fin 3 → H, (∀ i, a i ∈ W ∧ b i ∈ V) ∧
      (∀ i, ∃ x ∈ A, x - (a i + b i) ∈ ballOn E rE) ∧
      (↑(List.ofFn fun i : Fin 3 => a i + b i) : Multiset H) ≠ ↑(List.ofFn t) ∧
      (∑ i : Fin 3, t i) - (∑ i : Fin 3, (a i + b i)) ∈ ballOn E (6 * rE) := by
  let R := (W + V).filter fun z => (A.filter fun x => x - z ∈ ballOn E rE).Nonempty
  have hcovR : ∀ x ∈ A, ∃ z ∈ R, x - z ∈ ballOn E rE := by
    intro x hx
    obtain ⟨w, hw, v, hv, herr⟩ := hcov x hx
    exact ⟨w + v, Finset.mem_filter.mpr ⟨Finset.add_mem_add hw hv,
      ⟨x, Finset.mem_filter.mpr ⟨hx, herr⟩⟩⟩, herr⟩
  have hnoBox : ∀ r : Fin 3 → R,
      ¬ ClosedBox (fun i : Fin 3 => A.filter fun x => x - (r i).val ∈ ballOn E rE) := by
    intro r hclosed
    have hne : ∀ i : Fin 3, (A.filter fun x => x - (r i).val ∈ ballOn E rE).Nonempty :=
      fun i => (Finset.mem_filter.mp (r i).prop).2
    have hsub : ∀ i : Fin 3,
        (A.filter fun x => x - (r i).val ∈ ballOn E rE) ⊆
        {(r i).val} + (ballOn (∅ : Finset H) 1 + ballOn E rE +
          ballOn (∅ : Finset H) 1) := by
      intro i x hx
      have herr := (Finset.mem_filter.mp hx).2
      refine Finset.mem_add.mpr ⟨(r i).val, Finset.mem_singleton_self _,
        x - (r i).val, ?_, by abel⟩
      have hballOn_mem' : (0 : H) ∈ ballOn (∅ : Finset H) 1 := zero_mem_ballOn ∅ 1
      have hballOn_mem : x - (r i).val ∈ ballOn (∅ : Finset H) 1 + ballOn E rE := by
        simpa using Finset.add_mem_add hballOn_mem' herr
      simpa using Finset.add_mem_add hballOn_mem hballOn_mem'
    have hempty_log : ∀ n : ℕ, Real.log ((ballOn (∅ : Finset H) n).card : ℝ) = 0 := by
      intro n
      have hcard : (ballOn (∅ : Finset H) n).card = 1 := by
        have hgen : ({0} ∪ (∅ : Finset H) ∪ -(∅ : Finset H)) = {0} := by simp
        have hns : ∀ m : ℕ, m • ({0} : Finset H) = {0} := by
          intro m
          induction m with
          | zero => ext z; simp [Finset.mem_zero]
          | succ m ih => rw [succ_nsmul, ih]; ext z; simp
        rw [ballOn_eq_nsmul, hgen, hns n, Finset.card_singleton]
      rw [hcard]; simp
    refine contradiction_of_compressed_box (k := 20 * s) (by omega) hne hclosed hsub ?_ ?_
    · rw [hempty_log, zero_add, add_zero]; exact hEdom
    · rw [hempty_log, zero_add, add_zero]; exact hEP
  let tR : Fin 3 → R := fun i =>
    ⟨t i, Finset.mem_filter.mpr ⟨htWV i, let ⟨x, hxA, hxE⟩ := htocc i;
      ⟨x, Finset.mem_filter.mpr ⟨hxA, hxE⟩⟩⟩⟩
  obtain ⟨u, hubag, huerr⟩ := proj_triple (neg_ballOn E rE) hunif hcovR hnoBox tR
  have hmemWV : ∀ i : Fin 3, ∃ w ∈ W, ∃ v ∈ V, w + v = (u i).val := fun i =>
    Finset.mem_add.mp (Finset.mem_filter.mp (u i).prop).1
  choose a ha b hb hab using hmemWV
  refine ⟨a, b, fun i => ⟨ha i, hb i⟩, fun i => ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (u i).prop).2
    exact ⟨x, (Finset.mem_filter.mp hx).1, hab i ▸ (Finset.mem_filter.mp hx).2⟩
  · intro heq
    apply hubag
    have hmap : ∀ f : Fin 3 → R,
        (bag f).map Subtype.val = ↑(List.ofFn fun i : Fin 3 => (f i).val) := by
      intro f
      simp [bag]
    have heq_map : (bag u).map Subtype.val = (bag tR).map Subtype.val := by
      rw [hmap u, hmap tR]
      simpa [hab, tR] using heq
    exact Multiset.map_injective Subtype.val_injective heq_map
  · rw [nsmul_ballOn] at huerr
    have hneg := ballOn_sub_symm huerr
    simpa [hab, tR] using hneg

/-- Occupied-pair triple exchange by projection and Pascal domination: given a `(3, 2)`-uniform
set `A` covered by `W + V + ballOn E rE` with cheap error ball (`log |ballOn E (60 * rE * s)| <
min (log P) (10 * s * log (3 / 2))`), any three occupied pairs `t : Fin 3 → G` in `W + V` (each
meeting `A + ballOn E rE`) exchange to three pairs `(a i, b i) ∈ W × V` whose sum multiset
strictly differs from `t` and whose total sum matches `t` within `ballOn E (6 * rE)`. -/
lemma triple_pair_exchange {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]
    {A W V E : Finset H} {rE s : ℕ} (hs : 1 ≤ s)
    (hunif : Uniform A 3 2)
    (hcov : ∀ x ∈ A, ∃ w ∈ W, ∃ v ∈ V, x - (w + v) ∈ ballOn E rE)
    (hEdom : 2 * Real.log ((ballOn E (20 * s * rE)).card : ℝ) <
      ((20 * s : ℕ) : ℝ) * Real.log (3 / 2 : ℝ))
    (hEP : Real.log ((ballOn E (3 * (20 * s) * rE)).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ))
    (t : Fin 3 → H) (htWV : ∀ i, t i ∈ W + V)
    (htocc : ∀ i, ∃ x ∈ A, x - t i ∈ ballOn E rE) :
    ∃ a b : Fin 3 → H, (∀ i, a i ∈ W ∧ b i ∈ V) ∧
      (↑(List.ofFn fun i : Fin 3 => a i + b i) : Multiset H) ≠ ↑(List.ofFn t) ∧
      (∑ i : Fin 3, t i) - (∑ i : Fin 3, (a i + b i)) ∈ ballOn E (6 * rE) := by
  obtain ⟨a, b, hab, _, hne, herr⟩ :=
    triple_pair_exchange_of_occupied hs hunif hcov hEdom hEP t htWV htocc
  exact ⟨a, b, hab, hne, herr⟩

end

end TripleSums
