/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.FineCover
import all TripleSums.MixedDigits

/-!
We turn near equality in a normalized sumset estimate into a score for triples with sum zero.
(Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

variable {Y Q U S C D : Finset G} {m n : ℕ} {δ : ℝ}

/-- A translate of a long sumset can serve as `S`. The error in its normalization is enlarged
to include one comparison per letter. -/
def FullDigits (Y Q : Finset G) (δ : ℝ) : Prop :=
  ∃ S D : Finset G, S.Nonempty ∧ D.Nonempty ∧ S ⊆ digitBox Y (fun _ => 5) + D ∧
    Y.card * Real.log 5 + Real.log ((Y.card • Q + D).card : ℝ) ≤
      Real.log (S.card : ℝ) + δ * Y.card

/-- The logarithmic saving from one forbidden twelve-digit pattern. -/
noncomputable def digitLoss : ℝ :=
  Real.log ((5 ^ 12 : ℕ) : ℝ) - Real.log ((5 ^ 12 - 1 : ℕ) : ℝ)

lemma digitLoss_pos : 0 < digitLoss := by
  exact sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))

lemma log_digit_saving {c : ℕ} (hc : 0 < c)
    (h : c * (5 ^ 12) ^ m ≤ 5 ^ n * (5 ^ 12 - 1) ^ m) :
    Real.log (c : ℝ) + m * digitLoss ≤ n * Real.log 5 := by
  have hpow_pos : (0 : ℝ) < ((5 ^ 12 : ℕ) : ℝ) := by norm_num
  have hpow_pos' : (0 : ℝ) < ((5 ^ 12 - 1 : ℕ) : ℝ) := by norm_num
  have h' : (c : ℝ) * ((5 ^ 12 : ℕ) : ℝ) ^ m ≤
      (5 : ℝ) ^ n * ((5 ^ 12 - 1 : ℕ) : ℝ) ^ m := by exact_mod_cast h
  have he := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at he
  unfold digitLoss
  linarith only [he]

lemma changes_in_ball (hq : (0 : G) ∈ Q) (hm : m ≤ Y.card) :
    m • changeError Y U Q ⊆ Y.card • Q + ballOn (Y \ U) (12 * Y.card) := by
  let R := Y \ U
  have hsub : (6 : ℕ) • insert 0 R ⊆ ballOn R 6 := by
    apply nsmul_subset_nsmul_left
    intro a ha
    exact mem_insert.mpr ((mem_insert.mp ha).imp_right fun h => mem_union_left _ h)
  have hr : (6 : ℕ) • insert 0 R - (6 : ℕ) • insert 0 R ⊆ ballOn R 12 := by
    intro a ha
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp ha
    exact sub_mem_ballOn (hsub hx) (hsub hy)
  rw [changeError, nsmul_add]
  apply add_subset_add (nsmul_subset_nsmul_of_zero hq hm)
  apply (nsmul_subset_nsmul_left hr).trans
  rw [nsmul_ballOn, mul_comm m]
  exact ballOn_mono Subset.rfl (Nat.mul_le_mul_left 12 hm)

lemma log_cover_three (hs : S.Nonempty) (h : S ⊆ C + D + U) :
    Real.log (S.card : ℝ) ≤ Real.log (C.card : ℝ) + Real.log (D.card : ℝ) +
      Real.log (U.card : ℝ) := by
  have hcard : S.card ≤ C.card * D.card * U.card :=
    (card_le_card h).trans (card_add_le.trans (Nat.mul_le_mul_right _ card_add_le))
  have hs' : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have h' : (S.card : ℝ) ≤ (C.card : ℝ) * D.card * U.card := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < (C.card : ℝ) * D.card * U.card := hs'.trans_le h'
  have hc : C.card ≠ 0 := by intro hz; simp [hz] at hpos
  have hd : D.card ≠ 0 := by intro hz; simp [hz] at hpos
  have hu : U.card ≠ 0 := by intro hz; simp [hz] at hpos
  rw [← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log hs' h'

lemma saved_digits_le (hq : (0 : G) ∈ Q) (h : FullDigits Y Q δ) (hm : m ≤ Y.card)
    (hc : digitBox Y (fun _ => 5) ⊆ C + m • changeError Y U Q)
    (hs : C.card * (5 ^ 12) ^ m ≤ 5 ^ Y.card * (5 ^ 12 - 1) ^ m) :
    m * digitLoss ≤ δ * Y.card +
      Real.log ((ballOn (Y \ U) (12 * Y.card)).card : ℝ) := by
  obtain ⟨S, D, hn, _, hsub, hvol⟩ := h
  have h' := hc.trans (add_subset_add_left (changes_in_ball hq hm))
  have cov := hsub.trans (add_subset_add_right h')
  rw [show C + (Y.card • Q + ballOn (Y \ U) (12 * Y.card)) + D =
    C + (Y.card • Q + D) + ballOn (Y \ U) (12 * Y.card) by ac_rfl] at cov
  have hpos : 0 < C.card := by
    by_contra! he
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero he)] at cov
    simpa using hn.mono cov
  linarith only [log_cover_three hn cov, log_digit_saving hpos hs, hvol]

/-- Choose the ratios before seeing either the group or the alphabet. The same sequence will be
used for both deletion passes. -/
lemma digit_ratios :
    ∃ f : ℕ → ℕ, f 0 = 5 ∧ ∀ n, 122 * f n ≤ f (n + 1) ∧
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (R : Finset G) (N : ℕ),
        1 ≤ N → R.card * f (n + 1) ≤ N →
        48 * (f n : ℝ) * Real.log ((ballOn R (12 * N)).card :
          ℝ) ≤ digitLoss * N := by
  have step (a : ℕ) : ∃ b : ℕ, 122 * a ≤ b ∧
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (R : Finset G) (N : ℕ),
        1 ≤ N → R.card * b ≤ N →
        48 * (a : ℝ) * Real.log ((ballOn R (12 * N)).card :
          ℝ) ≤ digitLoss * N := by
    have hd := digitLoss_pos
    obtain ⟨b, _, hb⟩ := exists_small_ball_ratio.{0} 12 (by decide)
      (digitLoss / (48 * a + 1)) (by positivity)
    refine ⟨max (122 * a) b, le_max_left _ _, ?_⟩
    intro G _ _ R N hN hr
    have h := hb G R N hN ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans hr)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
    linarith only [h, Real.log_natCast_nonneg (ballOn R (12 * N)).card]
  choose g hg using step
  exact ⟨fun n => Nat.rec 5 (fun _ a => g a) n, rfl, fun _ => hg _⟩

lemma absorption_cost {a b N : ℕ} (ha : 0 < a) (hb : 122 * a ≤ b)
    (hsave : 48 * (a : ℝ) * (m * digitLoss) ≤ 2 * (digitLoss * N)) :
    N / b + m * 12 ≤ N / a := by
  have hm : 24 * m * a ≤ N := by
    have h : 24 * (m : ℝ) * a ≤ N := by
      apply le_of_mul_le_mul_right _ digitLoss_pos
      linarith only [hsave]
    exact_mod_cast h
  apply (Nat.le_div_iff_mul_le ha).mpr
  have hb' := Nat.div_mul_le_self N b
  have h := Nat.mul_le_mul_left (N / b) (show 2 * a ≤ b by omega)
  linarith only [hb', h, hm]

lemma full_digits_budget {G : Type} [AddCommGroup G] [DecidableEq G] {Y Q : Finset G}
    {f : ℕ → ℕ} (hf : ∀ n, 122 * f n ≤ f (n + 1) ∧
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (R : Finset G) (N : ℕ),
        1 ≤ N → R.card * f (n + 1) ≤ N →
        48 * (f n : ℝ) * Real.log ((ballOn R (12 * N)).card : ℝ) ≤ digitLoss * N)
    (hpos : ∀ n, 0 < f n) (hN : 0 < Y.card) (hq : (0 : G) ∈ Q)
    (hδ : 48 * (f 25 : ℝ) * δ ≤ digitLoss) (hδ' : 0 < δ) (ht : FullDigits Y Q δ)
    (j : ℕ) (hj : j ≤ 13) : DigitBudget Y Q (fun n => Y.card / f (j + n)) := by
  have hmono : Monotone f :=
    monotone_nat_of_le_succ (fun n => by have := (hf n).1; omega)
  intro n hn U hu hsub m hm C hc hs
  dsimp only at hsub ⊢
  have hle : (Y \ U).card * f (j + n + 1) ≤ Y.card := by
    rw [card_sdiff_of_subset hu, ← Nat.le_div_iff_mul_le (hpos _)]
    rw [← Nat.add_assoc] at hsub
    exact Nat.sub_le_iff_le_add'.mpr hsub
  have hvol := (hf (j + n)).2 G (Y \ U) Y.card hN hle
  have hsave := saved_digits_le hq ht hm hc hs
  have hδ₁ : 48 * (f (j + n) : ℝ) * δ ≤ digitLoss :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hmono (by omega))) (by norm_num)) hδ'.le) hδ
  rw [← Nat.add_assoc j]
  apply absorption_cost (hpos _) (hf (j + n)).1
  linarith only [hvol, mul_le_mul_of_nonneg_left hsave
    (show (0 : ℝ) ≤ 48 * f (j + n) by positivity),
    mul_le_mul_of_nonneg_right hδ₁ (Nat.cast_nonneg (α := ℝ) Y.card)]

/-- A single near-equality estimate gives both digit budgets. The constants are independent of
the group, the two alphabets and the error sets. -/
theorem abundant_of_full_digits :
    ∃ (K : ℕ) (δ : ℝ), 0 < K ∧ 0 < δ ∧
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A Y B R : Finset G),
        (0 : G) ∈ B → 22 * K ≤ Y.card → R ⊆ Y → Y.card ≤ R.card + Y.card / K →
        2 * A.card ≤ Y.card ^ 2 + Y.card / K * Y.card →
        (∀ x ∈ R, x ∈ occupied A B Y x ∧
          Y.card ≤ (occupied A B Y x).card + Y.card / K) →
        FullDigits Y (10000 • B) δ → Abundant A Y B := by
  obtain ⟨f, hbase, hf⟩ := digit_ratios
  have hmono : Monotone f :=
    monotone_nat_of_le_succ (fun n => by have := (hf n).1; omega)
  have hpos (n) : 0 < f n := by
    have := hmono (Nat.zero_le n)
    omega
  let δ := digitLoss / (48 * f 25)
  have hCostPos : 0 < (48 : ℝ) * f 25 := by have := hpos 25; positivity
  have hδ : 0 < δ := div_pos digitLoss_pos hCostPos
  have heq : 48 * (f 25 : ℝ) * δ ≤ digitLoss := (mul_div_cancel₀ _ hCostPos.ne').le
  refine ⟨f 25, δ, hpos _, hδ, ?_⟩
  intro G _ _ A Y B R hz hlarge hR hr ha ho ht
  have hN : 0 < Y.card := by have := hpos 25; omega
  have budget := full_digits_budget hf hpos hN (zero_mem_nsmul hz) heq hδ ht
  have mono {i j : ℕ} (h : i ≤ j) : Y.card / f j ≤ Y.card / f i :=
    Nat.div_le_div_left (hmono h) (hpos _)
  refine ⟨R, _, _, hR, hr, mono (by decide : 13 ≤ 25), ?_, ?_,
    budget 13 (by decide), budget 0 (by decide), ?_, ?_, ?_⟩
  · exact ha.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (mono (by decide : 13 ≤ 25))) _)
  · intro x hx
    exact ⟨(ho x hx).1, (ho x hx).2.trans
      (Nat.add_le_add_left (mono (by decide : 13 ≤ 25)) _)⟩
  · change 11 + 61 * (Y.card / f 13) ≤ Y.card / f 12
    apply (Nat.le_div_iff_mul_le (hpos 12)).mpr
    have hmonoSpec := hmono (by decide : 12 ≤ 25)
    have hmul := Nat.mul_le_mul_left (Y.card / f 13) (hf 12).1
    linarith only [hlarge, hmonoSpec, hmul, Nat.div_mul_le_self Y.card (f 13)]
  · exact mono (by decide : 0 ≤ 12)
  change 4 * (Y.card / f 0) < Y.card
  rw [hbase]
  omega

variable {V R E P A B : Finset G} {L d : ℕ} {s : ℝ}
lemma cutoff_log {p : ℕ} (hp : 0 < p)
    (ht : s ^ 2 < (1 / 2 : ℝ) * (Real.log (p : ℝ) / Real.log 5) ^ 2) :
    Real.sqrt 2 * Real.log 5 * s < Real.log (p : ℝ) := by
  have hl : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have h : Real.sqrt 2 * s < Real.log (p : ℝ) / Real.log 5 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [ht]
  rw [mul_right_comm]
  exact (lt_div_iff₀ hl).mp h

/-- The logarithm of the size of a fixed linear sumset must already reach the cutoff. This uses
the closed-box bound with all three fibres A. -/
lemma long_sum_lower {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G] {A : Finset G}
    (hs : 0 < s) (hA : A.Nonempty) (hU : Uniform A 3 2)
    (hp : Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card G).minFac : ℝ)) :
    Real.sqrt 2 * Real.log 5 * s ≤ Real.log (((150 * ⌈s⌉₊) • insert 0 A).card : ℝ) := by
  let k := 50 * ⌈s⌉₊
  let T := insert 0 A
  have hT_mem : (0 : G) ∈ T := mem_insert_self _ _
  have hk : 1 ≤ k := Nat.mul_pos (by decide) (Nat.ceil_pos.mpr hs)
  by_contra! h
  rw [show 150 * ⌈s⌉₊ = 3 * k by unfold k; ring] at h
  have hl : Real.log ((k • T).card : ℝ) < Real.sqrt 2 * Real.log 5 * s := by
    apply lt_of_le_of_lt _ h
    have hpos : (0 : ℝ) < (k • T).card := by
      exact_mod_cast card_pos.mpr ⟨0, zero_mem_nsmul hT_mem⟩
    exact Real.log_le_log hpos (Nat.cast_le.mpr
      (card_le_card (nsmul_subset_nsmul_of_zero hT_mem (by omega : k ≤ 3 * k))))
  have hdom : 2 * Real.log ((k • T).card : ℝ) < k * Real.log (3 / 2 : ℝ) := by
    have hl₅ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    have hmax : Real.sqrt 2 * Real.log 5 ≤ 8 := by
      have hrt : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
      nlinarith only [hl₅, hrt, Real.sqrt_nonneg 2]
    have hks : 50 * s ≤ (k : ℝ) := by
      dsimp [k]
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil s) (by norm_num)
    linarith only [hl, mul_le_mul_of_nonneg_right hmax hs.le, hks, hs,
      mul_le_mul_of_nonneg_left log_three_halves_gt'.le (Nat.cast_nonneg (α := ℝ) k)]
  apply no_closed_box_of_ball T k hk hT_mem hdom (h.trans hp) (fun _ => A) (fun _ => 0)
    (fun _ => hA) _ (closedBox_const_of_uniform hU)
  exact fun _ a ha => mem_add.mpr ⟨0, mem_singleton_self _, a, mem_insert_of_mem ha, zero_add _⟩

/-- Use the normalization before taking cardinalities, so that a forbidden digit pattern can be
used after all substitutions. -/
lemma positive_rule_cover (hE_mem : (0 : G) ∈ E) (hsym : ∀ z ∈ E, -z ∈ E)
    (zero : (0 : G) ∈ V) (zr : (0 : G) ∈ R)
    (k : G → ℕ) (lo : ∀ x, 0 < k x) (hi : ∀ x, k x ≤ 5) (hd : 0 < d)
    (move : ∀ x ∈ V \ R, ∃ y, y ≠ x ∧ Links k V E P L x y)
    (far : ∀ x ∈ V \ R, ∀ a ∈ V, x ≠ a → ∀ j : ℕ, 0 < j → j ≤ 6 ^ d →
      ¬ Cost2 E P (2 * (6 ^ d * 7 ^ d * L)) (j • (x - a))) :
    ∃ T : Finset G, d * T.card ≤ 2 * V.card + d * (R.card + 2) ∧
      ∀ n : ℕ, n • V ⊆ digitBox V (fun _ => 5) +
        (signedBall n T + cost2Ball E P (n * 7 ^ d * L)) := by
  have hi' (x) : k x ≤ 6 := (hi x).trans (by decide)
  obtain ⟨T, hT, w, hw, rules⟩ :=
    powers hi' hd zero (trap_size hE_mem hsym lo hi' hd zr move far)
  refine ⟨T, hT, ?_⟩
  intro n a ha
  obtain ⟨f, hf, r, hr, e⟩ := positive_digits hE_mem lo w hw rules ha
  have hval : valOn V f ∈ digitBox V (fun _ => 5) :=
    valOn_mem_digitBox (fun x hx => (hf x hx).trans_le (hi x))
  exact mem_add.mpr ⟨_, hval, _, add_mem_add hr (mem_cost2Ball_iff.mpr e), by abel⟩

/-- Any loss in the digit cover has to reappear in the cost of the errors. -/
lemma full_digits_of_cover {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A V B D : Finset G}
    (hs : 0 < s) (hA : A.Nonempty) (hU : Uniform A 3 2)
    (hp : Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card G).minFac : ℝ))
    (hv : (0 : G) ∈ V) (hb : (0 : G) ∈ B) (hc : A ⊆ V + V + B)
    (hd : (0 : G) ∈ D)
    (hnorm : (2 * (150 * ⌈s⌉₊)) • V ⊆ digitBox V (fun _ => 5) + D)
    (hvol : V.card * Real.log 5 +
      Real.log ((V.card • ((10000 : ℕ) • B) + (D + (150 * ⌈s⌉₊) • B)).card : ℝ) ≤
        Real.sqrt 2 * Real.log 5 * s + δ * V.card) :
    FullDigits V (10000 • B) δ := by
  let n := 150 * ⌈s⌉₊
  have hw : insert 0 A ⊆ V + V + B :=
    insert_subset (by simpa using add_mem_add (add_mem_add hv hv) hb) hc
  have hsub : n • insert 0 A ⊆ digitBox V (fun _ => 5) + (D + n • B) := by
    apply (nsmul_subset_nsmul_left hw).trans
    rw [nsmul_add, nsmul_add, ← add_nsmul, ← two_mul, ← add_assoc]
    exact add_subset_add_right hnorm
  exact ⟨n • insert 0 A, D + n • B, ⟨0, zero_mem_nsmul (mem_insert_self _ _)⟩,
    ⟨_, add_mem_add hd (zero_mem_nsmul hb)⟩, hsub,
    hvol.trans (add_le_add_left (long_sum_lower hs hA hU hp) _)⟩

lemma score_from_zero_triples (hB_mem : (0 : G) ∈ B) (hsym : ∀ x ∈ B, -x ∈ B)
    (f : G → ℚ) (hd : ∀ x ∈ (3 : ℕ) • B, x ∈ B - B → (f x = 0 ↔ x = 0))
    (hf : ∀ x ∈ (3 : ℕ) • B, ∀ y ∈ (3 : ℕ) • B, ∀ z ∈ (3 : ℕ) • B,
      x + y + z = 0 → f x + f y + f z = 0) :
    Set.InjOn f ↑B ∧ ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ x ∈ B,
      ∀ y ∈ B, ∀ z ∈ B,
      a + b + c = x + y + z → f a + f b + f c = f x + f y + f z := by
  let T := (3 : ℕ) • B
  have ht : B ⊆ T := fun a h =>
    nsmul_subset_nsmul_of_zero hB_mem (by decide : 1 ≤ 3) (by simpa)
  have hsum {a b : G} (ha : a ∈ B) (hb : b ∈ B) : a + b ∈ T := by
    apply nsmul_subset_nsmul_of_zero hB_mem (by decide : 2 ≤ 3)
    rw [two_nsmul]
    exact add_mem_add ha hb
  have neg {a : G} (ha : a ∈ T) : -a ∈ T := neg_mem_nsmul_of_symm hsym ha
  have hzero : f 0 = 0 := by
    have := hf 0 (ht hB_mem) 0 (ht hB_mem) 0 (ht hB_mem) (by simp)
    linarith only [this]
  have hneg {a : G} (ha : a ∈ T) : f (-a) = -f a := by
    have := hf _ ha _ (neg ha) 0 (ht hB_mem) (by simp)
    linarith only [this, hzero]
  have hadd {a b : G} (ha : a ∈ T) (hb : b ∈ T) (hab : a + b ∈ T) :
      f (a + b) = f a + f b := by
    have := hf _ ha _ hb _ (neg hab) (by simp)
    rw [hneg hab] at this
    linarith only [this]
  have triple {a b c : G} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) :
      f (a + b + c) = f a + f b + f c := by
    have ht' : a + b + c ∈ T := by
      rw [show T = B + B + B by unfold T; rw [show (3 : ℕ) = 2 + 1 by decide,
        add_nsmul, two_nsmul, one_nsmul]]
      exact add_mem_add (add_mem_add ha hb) hc
    rw [hadd (hsum ha hb) (ht hc) ht', hadd (ht ha) (ht hb) (hsum ha hb)]
  constructor
  · intro x hx y hy h
    have hsub : x - y ∈ T := by rw [sub_eq_add_neg]; exact hsum hx (hsym _ hy)
    apply sub_eq_zero.mp
    apply (hd _ hsub (sub_mem_sub hx hy)).mp
    rw [sub_eq_add_neg, hadd (ht hx) (neg (ht hy)) (hsum hx (hsym _ hy)), hneg (ht hy), h]
    simp
  intro a ha b hb c hc x hx y hy z hz h
  rw [← triple ha hb hc, ← triple hx hy hz, h]

lemma two_pool_score {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {B F P : Finset G} {r t : ℕ}
    (heq : B = signedBall r F + signedBall t P)
    (hvol : Real.log (((9 * (F.card + P.card)) • B).card : ℝ) <
      Real.log ((Nat.card G).minFac : ℝ)) :
    (0 : G) ∈ B ∧ (∀ x ∈ B, -x ∈ B) ∧ ∃ f : G → ℚ, Set.InjOn f ↑B ∧
      ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
        a + b + c = x + y + z → f a + f b + f c = f x + f y + f z := by
  have hB_mem : (0 : G) ∈ B := by
    rw [heq]
    simpa using add_mem_add (zero_mem_signedBall r F) (zero_mem_signedBall t P)
  have hsym : ∀ x ∈ B, -x ∈ B := by
    rw [heq]
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    rw [neg_add]
    exact add_mem_add (neg_mem_signedBall ha) (neg_mem_signedBall hb)
  refine ⟨hB_mem, hsym, ?_⟩
  rcases two_pool_rational_score_dichotomy B F P (3 * r) (3 * t) with h | ⟨f,
    hd, hf⟩
  · obtain ⟨x, _, hx, ho⟩ := h
    have hmem : ∀ z : ℤ, z • x ∈ (9 * (F.card + P.card)) • B := by
      intro z
      rw [heq, nsmul_add, signedBall_nsmul, signedBall_nsmul,
        show 9 * (F.card + P.card) * r = 3 * (3 * r) * (F.card + P.card) by ring,
        show 9 * (F.card + P.card) * t = 3 * (3 * t) * (F.card + P.card) by ring]
      exact ho z
    have hp : (0 : ℝ) < (Nat.card G).minFac := by exact_mod_cast Nat.minFac_pos _
    exact (hvol.not_ge (Real.log_le_log hp
      (Nat.cast_le.mpr (minFac_le_card_of_multiples hx hmem)))).elim
  have hB_eq : (3 : ℕ) • B = signedBall (3 * r) F + signedBall (3 * t) P := by
    rw [heq, nsmul_add, signedBall_nsmul, signedBall_nsmul]
  refine ⟨f, score_from_zero_triples hB_mem hsym f ?_ ?_⟩
  · rwa [hB_eq]
  · rwa [hB_eq]

/-- A sufficient near-equality criterion on a normalized positive sumset. Both constants can be
fixed before any of the finite data are chosen. -/
theorem score_of_normalization :
    ∃ (K : ℕ) (δ : ℝ), 0 < K ∧ 0 < δ ∧
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Finite G]
        (A V E Y B F P R D : Finset G) (r t : ℕ) (s : ℝ),
        0 < s → A.Nonempty → Uniform A 3 2 →
        Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card G).minFac : ℝ) →
        B = signedBall r F + signedBall t P →
        Real.log (((9 * (F.card + P.card)) • B).card : ℝ) <
          Real.log ((Nat.card G).minFac : ℝ) →
        (0 : G) ∈ Y → E ⊆ B → V ⊆ Y + B → A ⊆ Y + Y + B →
        22 * K ≤ Y.card → R ⊆ Y → Y.card ≤ R.card + Y.card / K →
        2 * A.card ≤ Y.card ^ 2 + Y.card / K * Y.card →
        (∀ x ∈ R, x ∈ occupied A B Y x ∧
          Y.card ≤ (occupied A B Y x).card + Y.card / K) →
        (0 : G) ∈ D → (2 * (150 * ⌈s⌉₊)) • Y ⊆ digitBox Y (fun _ => 5) + D →
        Y.card * Real.log 5 +
          Real.log ((Y.card • ((10000 : ℕ) • B) + (D + (150 *
            ⌈s⌉₊) • B)).card : ℝ) ≤
            Real.sqrt 2 * Real.log 5 * s + δ * Y.card →
        ScoredCover A V E := by
  obtain ⟨K, δ, hk, hδ, abundant⟩ := abundant_of_full_digits
  refine ⟨K, δ, hk, hδ, ?_⟩
  intro G _ _ _ A V E Y B F P R D r t s hs hA hU hp heq hv hy he hV hc
    hsize hr hR ha ho hd hnorm hvol
  obtain ⟨hb, hsym, f, hf, hadd⟩ := two_pool_score heq hv
  exact ⟨Y, B, f, hy, hb, hsym, he, hV, hc, hf, hadd, abundant G A Y B R hb hsize hr hR ha ho
    (full_digits_of_cover hs hA hU hp hy hb hc hd hnorm hvol)⟩

end TripleSums
