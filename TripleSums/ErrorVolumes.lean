/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Saturation

/-!
We estimate the volumes of the two error sets at the initial scale and after absorption.
(Section 7 of the paper.)
-/

@[expose] public section
namespace TripleSums
open Filter Finset Real
open scoped Pointwise
variable {n d h f c q : ℕ} {s ε : ℝ}
variable {H : Type} [AddCommGroup H] [Finite H] [DecidableEq H]
variable {F P Q : Finset H}
variable {m a r t L j : ℕ} {x δ τ : ℝ}

/-- The logarithmic cost of an alphabet of size m at radius r. -/
def LowCost (m r : ℕ) (s τ : ℝ) : Prop :=
  (m : ℝ) * (1 + Real.log (2 + (r : ℝ))) ≤ τ * s

lemma LowCost.size (hc : LowCost m r s τ) : (m : ℝ) ≤ τ * s :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right
    (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) r; linarith)))).trans hc

lemma LowCost.determinant (hc : LowCost m r s τ) :
    m * (Real.log (4 * (r : ℝ) + 1) + Real.log 9) ≤ 12 * (τ * s) := by
  have hl := Real.log_le_log (by positivity : 0 < 4 * (r : ℝ) + 1)
    (show 4 * (r : ℝ) + 1 ≤ 4 * (2 + r) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  have h : Real.log (4 * (r : ℝ) + 1) + Real.log 9 ≤ 11 + Real.log (2 + r) := by
    linarith only [hl, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
  have hs := hc.size
  unfold LowCost at hc
  linarith only [hs, hc, Nat.cast_nonneg (α := ℝ) m,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]

lemma LowCost.increase (hc : LowCost m r s τ) (hm : a ≤ L * m) (hr : t ≤ L * r)
    (hL : 1 ≤ L) : LowCost a t s ((L : ℝ) * (L + 1) * τ) := by
  have hp : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hl : 2 + (t : ℝ) ≤ L * (2 + (r : ℝ)) := by
    have h : (t : ℝ) ≤ L * (r : ℝ) := by exact_mod_cast hr
    linarith
  have he := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by positivity) (by positivity)] at he
  have hs := hc.size
  unfold LowCost at hc ⊢
  have hm' : (a : ℝ) ≤ L * (m : ℝ) := by exact_mod_cast hm
  apply (mul_le_mul hm' (add_le_add_right he 1)
    (add_nonneg zero_le_one (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) t; linarith)))
    (by positivity)).trans
  have hk := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < L)
  rw [mul_assoc, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hc, mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) L), Nat.cast_nonneg (α := ℝ) m]

omit [Finite H] in
lemma LowCost.ball (hc : LowCost F.card r s τ) (hs : 0 < s)
    (hn : (n : ℝ) ≤ 2 * s) {M : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hτ : 2 * (1 + M) * τ + 2 * L / M ≤ δ) (ht : 0 < τ) :
    Real.log ((ballOn F (L * n * r)).card : ℝ) ≤ δ * s := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hτ
  by_cases h : F.card = 0
  · rw [card_eq_zero.mp h]
    have hballOn_eq : ballOn (∅ : Finset H) (L * n * r) = 0 := by
      change (L * n * r) • (({0} : Finset H) ∪ ∅ ∪ -∅) = 0
      simp only [neg_empty, union_empty, nsmul_singleton, nsmul_zero]
      rfl
    rw [hballOn_eq]
    simpa using (mul_pos hδ hs).le
  let a : ℝ := F.card
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  let y : ℝ := 2 + r
  have hy : 1 ≤ y := by unfold y; have := Nat.cast_nonneg (α := ℝ) r; linarith
  have hz : 0 < y := zero_lt_one.trans_le hy
  have hrad : ((L * n * r : ℕ) : ℝ) ≤ 2 * L * s * y := by
    push_cast
    rw [mul_comm 2 (L : ℝ), mul_assoc (L : ℝ) 2 s]
    have hr : (r : ℝ) ≤ y := le_add_of_nonneg_left (by norm_num)
    gcongr
  have hlog := log_card_signedBall_le_of_le (Q := F) ha (by positivity) le_rfl hrad
  let w := 1 + 2 * L * s * y / (2 * a)
  have hw : 0 < w := by unfold w; positivity
  have hlin : Real.log w ≤ Real.log y + M + L * s / (a * M) := by
    have hw_le : w / (y * M) ≤ 1 + L * s / (a * M) := by
      unfold w
      field_simp
      nlinarith only [le_trans hy (le_mul_of_one_le_right hz.le hM),
        mul_le_mul_of_nonneg_left (le_trans hy (le_mul_of_one_le_right hz.le hM)) ha.le]
    have hlog' := Real.log_le_sub_one_of_pos (by positivity : 0 < w / (y * M))
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hz.ne' hp.ne'] at hlog'
    linarith only [hw_le, hlog', Real.log_le_sub_one_of_pos hp]
  have hi : 2 * a * (L * s / (a * M)) = 2 * L / M * s := by field_simp
  have hb : a ≤ τ * s := hc.size
  change a * (1 + Real.log y) ≤ τ * s at hc
  apply hlog.trans
  change 2 * a * (1 + Real.log w) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hlin ha.le, hi, hc,
    mul_le_mul_of_nonneg_left hb hp.le, mul_le_mul_of_nonneg_right hτ hs.le]

lemma LowCost.restrict (hc : LowCost m r s τ) (ha : a ≤ m) : LowCost a r s τ := by
  have h : 0 ≤ Real.log (2 + (r : ℝ)) := Real.log_nonneg (by
    have := Nat.cast_nonneg (α := ℝ) r
    linarith)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (add_nonneg zero_le_one h)).trans hc

omit [Finite H] in
lemma LowCost.packed (hF : LowCost F.card r s τ) (hP : LowCost (P.card + a) t s τ)
    (hQ : ballOn F r + ballOn P t ⊆ Q)
    (hcard : Q.card ≤ (ballOn F r + ballOn P t).card + a)
    (hs : 0 < s) (hn : (n : ℝ) ≤ 2 * s) {M : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hτ : 2 * (1 + M) * τ + 2 * L / M ≤ ε / 2)
    (ht : 1 ≤ t) (hτ' : 0 < τ) (hτ₀ : τ ≤ 0.0001) :
    (F.card : ℝ) + P.card ≤ s ∧
    F.card * (Real.log (4 * (r : ℝ) + 1) + Real.log 9) +
      P.card * (Real.log (4 * (t : ℝ) + 1) + Real.log 9) ≤ 0.01 * s ∧
    Real.log ((ballOn Q (L * n)).card : ℝ) ≤ ε * s := by
  have hp := hP.restrict (Nat.le_add_right P.card a)
  have hsm := mul_le_mul_of_nonneg_right hτ₀ hs.le
  refine ⟨by linarith only [hF.size, hp.size, hsm, hs],
    by linarith only [hF.determinant, hp.determinant, hsm, hs], ?_⟩
  let E := ballOn F r + ballOn P t
  let P' := P ∪ (Q \ E)
  have hm : P'.card ≤ P.card + a := by
    have := card_sdiff_add_card_eq_card hQ
    exact (card_union_le _ _).trans (Nat.add_le_add_left (by unfold E; omega) _)
  have hsub : Q ⊆ ballOn F r + ballOn P' t := enlarge_pool ht
  have hc := ballOn_mono hsub (le_refl (L * n))
  rw [signed_sum_pool] at hc
  apply (log_pair ⟨0, zero_mem_ballOn _ _⟩ hc).trans
  linarith only [hF.ball hs hn hM hL hτ hτ', (hP.restrict hm).ball hs hn hM hL hτ hτ']

lemma pool_tolerance (L : ℕ) (he : 0 < ε) :
    ∃ τ M : ℝ, 0 < τ ∧ τ ≤ 0.0001 ∧ 1 ≤ M ∧
      2 * (1 + M) * τ + 2 * L / M ≤ ε / 2 := by
  let M := 1 + 8 * (L : ℝ) / ε
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hM' : 0 < M := zero_lt_one.trans_le hM
  let τ := min 0.0001 (ε / 4 / (2 * (1 + M)))
  refine ⟨τ, M, by unfold τ; positivity, min_le_left _ _, hM, ?_⟩
  have hτ_le : τ * (2 * (1 + M)) ≤ ε / 4 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hL_le : 2 * (L : ℝ) / M ≤ ε / 4 := by
    rw [div_le_iff₀ hM']
    unfold M
    field_simp
    linarith
  linarith only [hτ_le, hL_le]

lemma column_price (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ t : ℕ, (t : ℝ) ≤ 101 + Real.exp 80 *
      (4 * y) ^ (112 : ℕ) →
      1 + Real.log (2 + ((t + 1 : ℕ) : ℝ)) ≤ 113 * Real.log y ∧
      1 + Real.log (2 + ((t + 1 : ℕ) : ℝ)) ≤ δ * y ^ (0.005 : ℝ) := by
  let D := 104 + Real.exp 80 * 4 ^ (112 : ℕ)
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 + Real.log D)),
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.005)).bound
      (by positivity : 0 < δ / 113)] with y hy hD hsmall
  intro t ht
  have hy' : 0 < y := zero_lt_one.trans_le hy
  have h : 2 + ((t + 1 : ℕ) : ℝ) ≤ D * y ^ (112 : ℕ) := by
    push_cast
    rw [mul_pow] at ht
    unfold D
    linarith only [ht, one_le_pow₀ hy (n := 112)]
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_mul hd.ne' (by positivity), Real.log_pow] at he
  push_cast at he
  have h' : 1 + Real.log (2 + ((t + 1 : ℕ) : ℝ)) ≤ 113 * Real.log y := by
    push_cast
    linarith only [he, hD]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hy'.le _)] at hsmall
  exact ⟨h', h'.trans (by linarith only [hsmall, le_abs_self (Real.log y)])⟩

lemma column_weight (hs : 1 < s) {y : ℝ} (hy : 1 ≤ y)
    (hys : y ≤ s ^ (0.01 : ℝ)) (hδ : 0 < δ)
    (hm : (m : ℝ) ≤ 7 * y⁻¹ * s) (ha : (a : ℝ) ≤ s ^ (0.99991 : ℝ))
    (ht : 1 + Real.log (2 + ((t + 1 : ℕ) : ℝ)) ≤ δ / 8 * y ^ (0.005 : ℝ)) :
    LowCost (m + a) (t + 1) s δ := by
  have hs' := zero_lt_one.trans hs
  have hy' := zero_lt_one.trans_le hy
  have hy_le : y ^ (0.005 : ℝ) ≤ y :=
    Real.rpow_le_self_of_one_le hy (by norm_num)
  have hy_le' : y ^ (0.005 : ℝ) ≤ s ^ (0.00009 : ℝ) := by
    apply (Real.rpow_le_rpow hy'.le hys (by norm_num : (0 : ℝ) ≤ 0.005)).trans
    rw [← Real.rpow_mul hs'.le]
    exact Real.rpow_le_rpow_of_exponent_le hs.le (by norm_num)
  have hm_le : (m : ℝ) * y ^ (0.005 : ℝ) ≤ 7 * s := by
    apply (mul_le_mul hm hy_le (by positivity) (by positivity)).trans
    field_simp
    exact le_rfl
  have ha_le : (a : ℝ) * y ^ (0.005 : ℝ) ≤ s := by
    apply (mul_le_mul ha hy_le' (by positivity) (by positivity)).trans
    rw [← Real.rpow_add hs']
    norm_num
  unfold LowCost
  rw [Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left ht (add_nonneg (Nat.cast_nonneg (α := ℝ) m)
    (Nat.cast_nonneg (α := ℝ) a)), mul_le_mul_of_nonneg_left hm_le hδ.le,
    mul_le_mul_of_nonneg_left ha_le hδ.le]

lemma first_weight (eb : LargeScaleBounds s)
    (hm : (m : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hr : Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (ht : 1 + Real.log (2 + ((t + 1 : ℕ) : ℝ)) ≤ 113 * Real.log s)
    (hsmall : 2 * Real.exp (-9.4 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ δ) :
    LowCost m ((t + 1) * r) s δ := by
  have ht_le : 2 + (((t + 1) * r : ℕ) : ℝ) ≤
      (2 + ((t + 1 : ℕ) : ℝ)) * (2 + r) := by
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) t]
  have hlog := Real.log_le_log (by positivity) ht_le
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have hlogt_le : 1 + Real.log (2 + (((t + 1) * r : ℕ) : ℝ)) ≤
      2 * Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
    linarith only [ht, hr, hlog, eb.hlogs_le_exp35, eb.h2exp35_le_exp36, eb.hlogs_25]
  have hlogt_nn : 0 ≤ Real.log (2 + (((t + 1) * r : ℕ) : ℝ)) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) ((t + 1) * r); linarith)
  have hs := eb.hs_pos
  unfold LowCost
  apply (mul_le_mul hm hlogt_le (add_nonneg zero_le_one hlogt_nn) (by positivity)).trans
  rw [mul_mul_mul_comm, ← Real.exp_add, ← add_mul, show (-13 + 3.6 : ℝ) = -9.4 by norm_num]
  linarith only [mul_le_mul_of_nonneg_right hsmall hs.le]

lemma slow_exponential (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, 2 * Real.exp (-9.4 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ δ := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
    Real.tendsto_log_atTop
  have hn := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 9.4))
  have hz := (hn.const_mul 2).eventually_le_const
    (by simpa using hδ : (2 : ℝ) * 0 < δ)
  simpa only [Function.comp_def, neg_mul] using hz

/-- Both error sets have low cost at the initial scales. -/
theorem initial_cost (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ (s : ℝ), LargeScaleBounds s → y ≤ s ^ (0.01 : ℝ) →
      ∀ (m j a r t : ℕ),
      (m : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)) →
      Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)) →
      (j : ℝ) ≤ 7 * y⁻¹ * s →
      (t : ℝ) ≤ 101 + Real.exp 80 * (4 * y) ^ (112 : ℕ) →
      (a : ℝ) ≤ s ^ (0.99991 : ℝ) →
      LowCost m ((t + 1) * r) s δ ∧ LowCost (j + a) (t + 1) s δ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (slow_exponential hδ)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (1 : ℝ),
    column_price (by positivity : 0 < δ / 8)] with y hy hy' ht
  intro s eb hys m j a r t hm hr hj hcost ha
  obtain ⟨hfst, hsnd⟩ := ht t hcost
  have hle := hys.trans (Real.rpow_le_self_of_one_le eb.hs_gt1.le (by norm_num))
  exact ⟨first_weight eb hm hr
    (hfst.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hy') hle)
      (by norm_num))) (hT s (hy.trans hle)),
    column_weight eb.hs_gt1 hy' hys hδ hj ha hsnd⟩

lemma LowCost.after_absorption {b w u m' j' r' t' : ℕ}
    (hfst : LowCost m r s (τ / (L * (L + 1) : ℝ)))
    (hsnd : LowCost (j + a) t s (τ / (L * (L + 1) : ℝ)))
    (hL : L = b * (u + 1) + w + 1)
    (hm : m' ≤ b * m) (hj : j' ≤ b * (j + u * a))
    (hr : r' ≤ w * r) (ht : t' ≤ w * t) :
    LowCost m' r' s τ ∧ LowCost (j' + a) t' s τ := by
  have hp : 0 < L := by omega
  have hb : b ≤ L := by nlinarith [Nat.zero_le (b * u)]
  have hw : w ≤ L := by omega
  have he : j' + a ≤ L * (j + a) := by
    rw [hL]
    nlinarith only [hj, Nat.zero_le (b * u * j), Nat.zero_le (b * a), Nat.zero_le (w * j),
      Nat.zero_le (w * a), Nat.zero_le j]
  have hk : (L : ℝ) * (L + 1) * (τ / (L * (L + 1) : ℝ)) = τ := by field_simp
  have hmul := hfst.increase (hm.trans (Nat.mul_le_mul_right _ hb))
    (hr.trans (Nat.mul_le_mul_right _ hw)) hp
  have hmul' := hsnd.increase he (ht.trans (Nat.mul_le_mul_right _ hw)) hp
  rw [hk] at hmul hmul'
  exact ⟨hmul, hmul'⟩

end TripleSums
