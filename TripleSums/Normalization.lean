/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.ErrorVolumes

/-!
We choose the window of scales in which normalization and absorption take place. (Section 7 of
the paper.)
-/

@[expose] public section
namespace TripleSums
open Filter Finset Real
open scoped Pointwise
variable {n d h f c q : ℕ} {s ε : ℝ}
variable {H : Type} [AddCommGroup H] [Finite H] [DecidableEq H]
variable {F P Q : Finset H}
variable {m a r t L j : ℕ} {x δ τ : ℝ}

/-- Fix the number of absorption rounds before choosing the depth of the radix normalization,
since the latter pays for the former. -/
structure Window (f h : ℕ) (ε : ℝ) : Prop where
  pos : 1 ≤ h
  small : 2 ≤ ε * h
  roots : ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (T : Finset G) (n : ℕ),
    1 ≤ n → h * T.card ≤ 3 * 10 ^ 9 * n →
    Real.log ((ballOn T (rootLength f * n)).card : ℝ) ≤ ε / 2 * n
  last : ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (T : Finset G) (n : ℕ),
    1 ≤ n → h * T.card ≤ n ∨ 8 ^ f * T.card ≤ 7 ^ f * (10 ^ 9 * n) →
    Real.log ((ballOn T (150 * n)).card : ℝ) ≤ ε / 2 * n

lemma choose_iterations (a : ℕ) : ∃ f : ℕ, 7 ^ f * (10 ^ 9 * a) ≤ 8 ^ f := by
  obtain ⟨f, hf⟩ := pow_unbounded_of_one_lt ((10 : ℝ) ^ 9 * a)
    (by norm_num : (1 : ℝ) < 8 / 7)
  rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at hf
  exact ⟨f, by exact_mod_cast hf.le⟩

lemma choose_window (he : 0 < ε) : ∃ f h : ℕ, Window f h ε := by
  obtain ⟨J, hj, last⟩ :=
    exists_small_ball_ratio.{0} 150 (by decide) (ε / 2) (by positivity)
  obtain ⟨f, hf⟩ := choose_iterations J
  obtain ⟨K, _, roots⟩ :=
    exists_small_ball_ratio.{0} (rootLength f) (by unfold rootLength; omega)
      (ε / 2) (by positivity)
  obtain ⟨u, hu⟩ := exists_nat_gt (2 / ε)
  let h := J + 3 * 10 ^ 9 * K + u
  have hh : J ≤ h := by unfold h; omega
  have hh' : 3 * 10 ^ 9 * K ≤ h := by unfold h; omega
  refine ⟨f, h, hj.trans hh, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp (hu.le.trans (Nat.cast_le.mpr (by unfold h; omega)))
  · intro G _ _ T n hn ht
    apply roots G T n hn
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3 * 10 ^ 9)
    rw [mul_comm T.card, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ hh').trans ht
  intro G _ _ T n hn ht
  apply last G T n hn
  rcases ht with ht | ht
  · exact (Nat.mul_le_mul_left _ hh).trans (by rwa [mul_comm])
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8 ^ f)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right J ht).trans
    ((le_of_eq (by ring : 7 ^ f * (10 ^ 9 * n) * J = 7 ^ f * (10 ^ 9 * J) * n)).trans
      (Nat.mul_le_mul_right _ hf))

omit [Finite H] in
lemma Window.make (w : Window f h ε) (he : 0 < ε) {V : Finset H}
    (hs : 1 ≤ s) (hn : n = ⌈s⌉₊) (hh : h ≤ n)
    (hw : V.card ≤ 10 ^ 9 * n) (hc : 0 < c) (hd : 0 < d)
    (hv : V.card ≤ c * d) (hq : V.card ^ 11 * d ^ 7 < 4 ^ q)
    (hm : h * (f * (26 * q * c)) ≤ n) (hr : h * residueLimit d ≤ n)
    (hp : Real.log ((ballOn Q (markLength f h * n)).card : ℝ) ≤ ε * s) :
    Volumes V Q n d h f c q s ε := by
  have hn' : 1 ≤ n := w.pos.trans hh
  have hv' : (n : ℝ) ≤ 2 * s := by
    rw [hn]
    linarith only [hs, Nat.ceil_lt_add_one (zero_le_one.trans hs)]
  have hε : ε / 2 * n ≤ ε * s := by
    linarith only [mul_le_mul_of_nonneg_left hv' he.le]
  refine ⟨hn, hw, hh, hc, hd, hv, hq, fun T ht => (w.roots H T n hn' ht).trans hε, hp, ?_, ?_⟩
  · intro T ht
    have hmul := (Nat.mul_le_mul_left h ht).trans hm
    have hcardh_le : h * T.card ≤ 3 * 10 ^ 9 * n := by norm_num; omega
    exact (log_ball Subset.rfl (Nat.mul_le_mul_right n (rule_length (h := h) f).2.1)).trans
      ((w.roots H T n hn' hcardh_le).trans hε)
  intro T ht
  apply (w.last H T n hn' _).trans hε
  exact ht.imp (fun e => (Nat.mul_le_mul_left _ e).trans hr)
    (fun e => e.trans (Nat.mul_le_mul_left _ hw))

variable {v l : ℕ} {y : ℝ}

/-- Simultaneous block, mark and missing-degree bounds at a packing scale. -/
structure Layout (v n h f c d q l : ℕ) (s ε y : ℝ) : Prop where
  hs : 1 < s
  ceil : n = ⌈s⌉₊
  hh : h ≤ n
  hc : 0 < c
  hd : 0 < d
  width : v ≤ 10 ^ 9 * n
  blocks : v ≤ c * d
  choices : v ^ 11 * d ^ 7 < 4 ^ q
  marks : ((84 * q * c : ℕ) : ℝ) ≤ s ^ (0.99991 : ℝ)
  add : h * (f * (26 * q * c)) ≤ n
  residue : h * residueLimit d ≤ n
  exceptions : 2 * (7 * (14 * d ^ 7 + 1) ^ 6 + 1) ≤ n / h
  small : 10 ^ 11 * h * h * l ≤ n
  scale : ((n / h : ℕ) : ℝ) ≤ ε * s
  error : s ^ (0.017 : ℝ) ≤ ε * s
  loss : 2 * y⁻¹ * s + s ^ (0.999 : ℝ) + 1 ≤ l

lemma short_blocks (eb : LargeScaleBounds s) (hn : n = ⌈s⌉₊) (hv : v ≤ 10 ^ 9 * n) :
    ∃ c d q : ℕ, 0 < c ∧ 0 < d ∧ v ≤ c * d ∧ v ^ 11 * d ^ 7 < 4 ^ q ∧
      ((84 * q * c : ℕ) : ℝ) ≤ s ^ (0.99991 : ℝ) ∧
      (((14 * d ^ 7 + 1) ^ 6 : ℕ) : ℝ) ≤ s ^ (0.99991 : ℝ) := by
  have hs₀ := zero_lt_one.trans eb.hs_gt1
  have hn' : (n : ℝ) ≤ 2 * s := by
    rw [hn]
    linarith only [Nat.ceil_lt_add_one eb.hs_pos.le, eb.hs_gt1]
  have hsize : (v : ℝ) ≤ s ^ ((0.99983 : ℝ) + 0.0002) := by
    have hv' : (v : ℝ) ≤ 10 ^ 9 * (n : ℝ) := by exact_mod_cast hv
    have h := mul_le_mul_of_nonneg_right eb.hconst_le_rpow eb.hs_pos.le
    rw [← Real.rpow_add_one eb.hs_pos.ne'] at h
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le
      (by norm_num : (1 : ℝ) / 1000000 + 1 ≤ 0.99983 + 0.0002))
    linarith only [hn', hv', h, eb.hs_pos]
  obtain ⟨c, d, q, u, hc, hd, hh, hq, _, _, hm, hex⟩ :=
    choose_scales eb (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsize
  refine ⟨c, d, q, hc, hd, hh, hq, ?_, ?_⟩
  · have hl : 84 * q * c ≤ 2 * (u * (26 * q * c) + 28 * (q * (2 * c))) := by
      nlinarith only [Nat.zero_le (u * (26 * q * c)), Nat.zero_le (q * c)]
    apply (Nat.cast_le (α := ℝ) |>.mpr hl).trans
    rw [Nat.cast_mul, Nat.cast_ofNat]
    apply (mul_le_mul ((by norm_num : (2 : ℝ) ≤ 10 ^ 50).trans eb.hconst_le_rpow)
      hm (by positivity) (by positivity)).trans
    rw [← Real.rpow_add eb.hs_pos]
    exact Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le (by norm_num)
  rw [← mul_assoc, show 2 * 7 = 14 by rfl] at hex
  exact hex.trans (Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le (by norm_num))

lemma residue_le (hd : 0 < d) : residueLimit d ≤ 56 * (14 * d ^ 7 + 1) ^ 6 := by
  have h : 2 * (6 * d ^ 6) + 1 ≤ 14 * d ^ 7 + 1 := by
    have := Nat.pow_le_pow_right hd (by decide : 6 ≤ 7)
    omega
  have hl := (Nat.pow_le_pow_left h 5).trans (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 6))
  have hh : 1 ≤ (14 * d ^ 7 + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  unfold residueLimit
  rw [← mul_assoc 2 7, show 2 * 7 = 14 by rfl]
  omega

lemma Window.scale (w : Window f h ε) (hs : 1 < s) (hn : n = ⌈s⌉₊) :
    ((n / h : ℕ) : ℝ) ≤ ε * s := by
  have hh : (0 : ℝ) < h := by exact_mod_cast w.pos
  have hn' : (n : ℝ) ≤ 2 * s := by
    rw [hn]
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hs.le), hs]
  have hl : ((n / h : ℕ) : ℝ) * h ≤ n := by exact_mod_cast Nat.div_mul_le_self n h
  apply le_of_mul_le_mul_right _ hh
  linarith only [hl, hn', mul_le_mul_of_nonneg_right w.small (zero_le_one.trans hs.le)]

lemma Window.arrange (w : Window f h ε) :
    ∀ᶠ y : ℝ in atTop, ∀ s : ℝ, LargeScaleBounds s → y ≤ s →
      ∀ v n : ℕ, n = ⌈s⌉₊ → v ≤ 10 ^ 9 * n → ∃ c d q l : ℕ,
        Layout v n h f c d q l s ε y := by
  let D := 10 ^ 11 * h * h
  let N := 6 * D + 56 * h + h * f
  have hh := w.pos
  have hd : 0 < D := by unfold D; positivity
  have hn' : 0 < N := by unfold N; positivity
  filter_upwards [eventually_ge_atTop (N : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.00009)).eventually
      (eventually_ge_atTop (N : ℝ))] with y hy hyr
  intro s eb hys v n hn hv
  have hs := eb.hs_pos
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hsn : s ≤ (n : ℝ) := hn.symm ▸ Nat.le_ceil s
  have hhn : h ≤ n := by
    apply le_trans (by unfold N; omega : h ≤ N)
    exact Nat.cast_le (α := ℝ) |>.mp ((hy.trans hys).trans hsn)
  obtain ⟨c, d, q, hc, hd', hv', hq, hm, hx⟩ := short_blocks eb hn hv
  let z := s ^ (0.99991 : ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow eb.hs_gt1.le (by norm_num)
  have hnz : (N : ℝ) * z ≤ s := by
    have hl := hyr.trans (Real.rpow_le_rpow hy'.le hys (by norm_num : (0 : ℝ) ≤ 0.00009))
    apply (mul_le_mul_of_nonneg_right hl (zero_le_one.trans hz)).trans
    unfold z
    rw [← Real.rpow_add hs]
    norm_num
  have pay (a b : ℕ) (ha : a ≤ N) (hb : (b : ℝ) ≤ z) : a * b ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    exact (mul_le_mul (Nat.cast_le.mpr ha) hb (by positivity) (by positivity)).trans (hnz.trans hsn)
  have hcost := pay (56 * h) _ (by unfold N; omega) hx
  let l := ⌈2 * y⁻¹ * s + s ^ (0.999 : ℝ) + 1⌉₊
  refine ⟨c, d, q, l, eb.hs_gt1, hn, hhn, hc, hd', hv, hv', hq, hm, ?_, ?_, ?_, ?_,
    w.scale eb.hs_gt1 hn, ?_, Nat.le_ceil _⟩
  · have hpay := pay (h * f) _ (by unfold N; omega) hm
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right c (Nat.mul_le_mul_right q
      (by decide : 26 ≤ 84)))).trans hpay
  · rw [mul_comm 56, mul_assoc] at hcost
    exact (Nat.mul_le_mul_left h (residue_le hd')).trans hcost
  · apply (Nat.le_div_iff_mul_le hh).mpr
    have hd_one : 1 ≤ (14 * d ^ 7 + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    rw [mul_comm 56, mul_assoc] at hcost
    rw [mul_comm]
    exact (Nat.mul_le_mul_left h (by omega)).trans hcost
  · change D * l ≤ n
    have hD_le' : (D : ℝ) * 6 ≤ N := by
      exact_mod_cast (show D * 6 ≤ N by unfold N; omega)
    have hD_le : (D : ℝ) * y⁻¹ * 4 ≤ 1 := by
      rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hy', one_mul]
      linarith only [hD_le', hy, Nat.cast_nonneg (α := ℝ) D]
    have hl_le : (l : ℝ) ≤ 2 * y⁻¹ * s + 3 * z := by
      have hLt := Nat.ceil_lt_add_one (by positivity :
        0 ≤ 2 * y⁻¹ * s + s ^ (0.999 : ℝ) + 1)
      unfold l
      linarith only [hLt, hz,
        (show s ^ (0.999 : ℝ) ≤ z from Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le
          (by norm_num : (0.999 : ℝ) ≤ 0.99991))]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hl_le (Nat.cast_nonneg (α := ℝ) D),
      mul_le_mul_of_nonneg_right hD_le hs.le, hsn, hnz,
      mul_le_mul_of_nonneg_right hD_le' (zero_le_one.trans hz)]
  · have hh_le : (h : ℝ) ≤ N := by exact_mod_cast (show h ≤ N by unfold N; omega)
    have hmul := (mul_le_mul_of_nonneg_right hh_le (zero_le_one.trans hz)).trans hnz
    have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
    apply (Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le
      (by norm_num : (0.017 : ℝ) ≤ 0.99991)).trans
    apply le_of_mul_le_mul_right _ hh_pos
    change z * h ≤ _
    linarith only [hmul, hs, mul_le_mul_of_nonneg_right w.small hs.le]

end TripleSums
