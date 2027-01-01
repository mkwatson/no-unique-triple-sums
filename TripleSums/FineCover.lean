/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Rigidity
public import TripleSums.ThinRectangles

/-!
We restrict rigidity to the fine cover and bound the loss of degree when exceptional letters
are removed. (Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

variable {s : ℝ}
lemma shifts_size {A H : Finset G} {n d q : ℕ} (hn : 3 ≤ n)
    (hH : H.card ≤ n) (hA : A.card ≤ n ^ 2) (hd : 0 < d) (hq : n ^ 11 * d ^ 7 < 4 ^ q) :
    ((5 : ℕ) • (H ∪ A ∪ -A) - (6 : ℕ) • H).card * d ^ 7 < 4 ^ (2 * q) := by
  have hS : (H ∪ A ∪ -A).card ≤ n ^ 3 := by
    have h := (card_union_le (H ∪ A) (-A)).trans
      (Nat.add_le_add_right (card_union_le H A) _)
    rw [card_neg] at h
    have h' := Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ 2 by decide)
    rw [pow_one] at h'
    nlinarith only [h, hH, hA, h', Nat.mul_le_mul_right (n ^ 2) hn]
  have hN : 0 < n := by omega
  calc
    _ ≤ ((n ^ 3) ^ 5 * n ^ 6) * d ^ 7 :=
      Nat.mul_le_mul_right _ (card_sub_le.trans (Nat.mul_le_mul
        ((card_sumset_le_pow _ _).trans (Nat.pow_le_pow_left hS _))
        ((card_sumset_le_pow _ _).trans (Nat.pow_le_pow_left hH _))))
    _ ≤ (n ^ 11 * d ^ 7) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_add, ← pow_mul, ← pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hN (by decide))
        (Nat.pow_le_pow_right hd (by decide))
    _ < _ := by rw [mul_comm 2, pow_mul]; exact Nat.pow_lt_pow_left hq (by decide)

lemma wing_scales (eb : LargeScaleBounds s) {A H : Finset G}
    (hsq : s ^ 2 = (A.card : ℝ)) (hH : (H.card : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) + 1) :
    ∃ c d q : ℕ, 0 < c ∧ 0 < d ∧ H.card ≤ c * d ∧
      ((5 : ℕ) • (H ∪ A ∪ -A) - (6 : ℕ) • H).card * d ^ 7 < 4 ^ q ∧
      ((28 * q * c : ℕ) : ℝ) ≤ s ^ (0.99991 : ℝ) ∧
      (((2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ s ^ (0.009 : ℝ) := by
  let n := H.card + ⌈s⌉₊ + 3
  have hs := eb.hs_pos
  have hs' := Real.self_le_rpow_of_one_le eb.hs_gt1.le
    (show (1 : ℝ) ≤ 1 + 1 / 50000 by norm_num)
  have hn : (n : ℝ) ≤ s ^ ((0.99983 : ℝ) + 0.0002) := by
    calc
      _ ≤ 7 * s ^ (1 + (1 : ℝ) / 50000) := by
        dsimp [n]
        push_cast
        linarith only [hH, hs', eb.hs_gt1, Nat.ceil_lt_add_one hs.le]
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ (1 + (1 : ℝ) / 50000) :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) eb.hconst_le_rpow) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hs]
        exact Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le (by norm_num)
  obtain ⟨c, d, q, f, hc, hd, hcd, hq, _, _, hcost, hm⟩ :=
    choose_scales eb (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn
  have hA : A.card ≤ n ^ 2 := by
    have hle : s ≤ (n : ℝ) :=
      (Nat.le_ceil s).trans (Nat.cast_le.mpr (by dsimp [n]; omega))
    have h := pow_le_pow_left₀ hs.le hle 2
    rw [hsq] at h
    exact_mod_cast h
  have hN : H.card ≤ n := by dsimp [n]; omega
  refine ⟨c, d, 2 * q, hc, hd, hN.trans hcd, shifts_size
    (by dsimp [n]; omega) hN hA hd hq, ?_, ?_⟩
  · have hle : 28 * (2 * q) * c ≤ f * (26 * q * c) + 28 * (q * (2 * c)) := by
      rw [show 28 * (2 * q) * c = 28 * (q * (2 * c)) by ring]
      exact Nat.le_add_left _ _
    exact (Nat.cast_le.mpr hle).trans (hcost.trans
      (Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le (by norm_num)))
  exact hm.trans (Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le (by norm_num))

omit [AddCommGroup G] in
lemma wing_centre_count (eb : LargeScaleBounds s) {V I W J : Finset G} {m : ℕ} (hw : W ⊆ V)
    (hH : ((V ∪ I).card : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) + 1)
    (hm : (m : ℝ) ≤ s ^ (0.009 : ℝ)) (hJ : J.card ≤ 35 * m * (I.card + W.card)) :
    ((V ∪ J).card : ℝ) ≤ s ^ (1.02 : ℝ) := by
  let H := V ∪ I
  have hV : V.card ≤ H.card := card_le_card subset_union_left
  have hI : I.card ≤ H.card := card_le_card subset_union_right
  have hW := (card_le_card hw).trans hV
  have bound : (V ∪ J).card ≤ 71 * (m + 1) * H.card := by
    have h := Nat.mul_le_mul_left (35 * m) (Nat.add_le_add hI hW)
    nlinarith only [card_union_le V J, hV, hJ, h, Nat.zero_le H.card]
  have hs := eb.hs_pos
  have hpow := Real.one_le_rpow eb.hs_gt1.le (show (0 : ℝ) ≤ 0.009 by norm_num)
  have hpow' := Real.one_le_rpow eb.hs_gt1.le (show (0 : ℝ) ≤ 1 + 1 / 50000 by norm_num)
  apply le_trans (Nat.cast_le.mpr bound)
  push_cast
  calc
    _ ≤ 71 * (2 * s ^ (0.009 : ℝ)) * (2 * s ^ (1 + (1 : ℝ) / 50000)) := by
      apply mul_le_mul _ (by unfold H; linarith only [hH, hpow']) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith only [hm, hpow]) (by norm_num)
    _ = 284 * s ^ (0.009 : ℝ) * s ^ (1 + (1 : ℝ) / 50000) := by ring
    _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ (0.009 : ℝ) * s ^ (1 + (1 : ℝ) / 50000) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (by norm_num) eb.hconst_le_rpow) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      exact Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le (by norm_num)

/-- The finite information needed at equality in the radix-five estimate. The budgets are used
before and after the multiple diagonals have been removed. -/
def Abundant (A Y B : Finset G) : Prop :=
  ∃ (R : Finset G) (b b' : ℕ → ℕ), R ⊆ Y ∧
    Y.card ≤ R.card + b 12 ∧ b 12 ≤ b 0 ∧
    2 * A.card ≤ Y.card ^ 2 + b 0 * Y.card ∧
    (∀ x ∈ R, x ∈ occupied A B Y x ∧ Y.card ≤ (occupied A B Y x).card + b 0) ∧
    DigitBudget Y (10000 • B) b ∧ DigitBudget Y (10000 • B) b' ∧
    11 + 61 * b 0 ≤ b' 12 ∧ b' 12 ≤ b' 0 ∧ 4 * b' 0 < Y.card

/-- A scored square carrying the initial letters and the column errors. -/
def ScoredCover (A V E : Finset G) : Prop :=
  ∃ (Y B : Finset G) (f : G → ℚ), (0 : G) ∈ Y ∧ (0 : G) ∈ B ∧
    (∀ x ∈ B, -x ∈ B) ∧
    E ⊆ B ∧ V ⊆ Y + B ∧ A ⊆ Y + Y + B ∧
    Set.InjOn f ↑B ∧
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      a + b + c = x + y + z → f a + f b + f c = f x + f y + f z) ∧
    Abundant A Y B

lemma restrict_rigidity {Y L X Q D : Finset G} (h : CountRigidity Y L X Q)
    (hL : L ⊆ Y) (hD : D ⊆ Q) : CountRigidity Y Y X D :=
  fun p v hp hv hp' hv' he hd =>
    h p v hp hv hp' hv' (hD he) (fun a ha => hd a (hL ha))

variable {A X Y B : Finset G}

lemma degree_after_deletion (hX : X ⊆ Y) (a : G) :
    X.card + (occupied A B Y a).card ≤ Y.card + (occupied A B X a).card := by
  let P := fun b => (A ∩ ({a+b} + B)).Nonempty
  have hsub : (X.filter fun b => ¬ P b) ⊆ Y.filter fun b => ¬ P b :=
    filter_subset_filter _ hX
  have hx : (occupied A B X a).card + (X.filter fun b => ¬ P b).card = X.card :=
    card_filter_add_card_filter_not P
  have hy : (occupied A B Y a).card + (Y.filter fun b => ¬ P b).card = Y.card :=
    card_filter_add_card_filter_not P
  have := card_le_card hsub
  omega

end TripleSums
