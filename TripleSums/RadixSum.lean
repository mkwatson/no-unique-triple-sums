/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Nonneighbours
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
We combine the logarithmic radix estimates and compare their sum with the orbit bound. (Section
4 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section
/-! ### Elementary real/log/rpow asymptotic utilities -/

lemma log_le_rpow_div {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x) :
    Real.log x ≤ x ^ a / a := by
  have hx0 : 0 < x := by linarith only [hx]
  have hlogx_le : Real.log (x ^ a) ≤ x ^ a - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 a)
  rw [Real.log_rpow hx0] at hlogx_le
  rw [le_div_iff₀ ha]
  linarith only [hlogx_le]

lemma exists_rpow_lt_rpow {a b K c : ℝ} (hab : a < b) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ S : ℝ, 2 ≤ S ∧ ∀ s : ℝ, S ≤ s → K * s ^ a ≤ c * s ^ b := by
  have hba : 0 < b - a := by linarith only [hab]
  refine ⟨max 2 ((K / c + 1) ^ (1 / (b - a))), le_max_left _ _, fun s hs => ?_⟩
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith only [hs2]
  have hbase : 0 < K / c + 1 := by positivity
  have hpow : K / c + 1 ≤ s ^ (b - a) := by
    have hK_le : (K / c + 1) ^ (1 / (b - a)) ≤ s := (le_max_right _ _).trans hs
    have hpow' := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hK_le hba.le
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hba.ne', Real.rpow_one] at hpow'
    exact hpow'
  have hKc : K / c ≤ s ^ (b - a) := by linarith only [hpow]
  have hmul : K ≤ c * s ^ (b - a) := by
    have h := (div_le_iff₀ hc).mp hKc; linarith only [h]
  have hsplit : s ^ (b - a) * s ^ a = s ^ b := by
    rw [← Real.rpow_add hs0]; ring_nf
  calc K * s ^ a ≤ (c * s ^ (b - a)) * s ^ a :=
        mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hs0.le a)
    _ = c * (s ^ (b - a) * s ^ a) := by ring
    _ = c * s ^ b := by rw [hsplit]

lemma exists_entropy_gamma {η K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ γ * (1 + Real.log (1 + K / γ)) ≤ η := by
  let γ := min 1 ((η / (4 * (1 + Real.sqrt (1 + K)))) ^ 2)
  have hden : 0 < 4 * (1 + Real.sqrt (1 + K)) := by positivity
  have hγ0 : 0 < γ := lt_min (by norm_num) (sq_pos_of_pos (div_pos hη hden))
  have hγ1 : γ ≤ 1 := min_le_left _ _
  refine ⟨γ, hγ0, hγ1, ?_⟩
  have hsqrt_le : Real.sqrt γ ≤ η / (4 * (1 + Real.sqrt (1 + K))) := by
    have hγ_le : γ ≤ (η / (4 * (1 + Real.sqrt (1 + K)))) ^ 2 := min_le_right _ _
    rw [Real.sqrt_le_left (div_nonneg hη.le hden.le)]
    exact hγ_le
  have hlog : Real.log (1 + K / γ) ≤ 2 * Real.sqrt (1 + K / γ) := by
    have hge : 1 ≤ 1 + K / γ := by linarith only [div_nonneg hK hγ0.le]
    have h := log_le_rpow_div (a := (1 / 2 : ℝ)) (by norm_num) hge
    rw [← Real.sqrt_eq_rpow] at h
    linarith only [h]
  have hmul_sqrt : γ * Real.sqrt (1 + K / γ) = Real.sqrt γ * Real.sqrt (γ + K) := by
    rw [← Real.sqrt_mul hγ0.le, show γ * (γ + K) = γ ^ 2 * (1 + K /
      γ) by field_simp [hγ0.ne'],
      Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ0.le]
  have hγK : Real.sqrt (γ + K) ≤ Real.sqrt (1 + K) :=
    Real.sqrt_le_sqrt (by linarith only [hγ1])
  have hγ_le_sqrt : γ ≤ Real.sqrt γ := by
    rw [Real.le_sqrt hγ0.le hγ0.le]; nlinarith only [hγ0, hγ1]
  calc γ * (1 + Real.log (1 + K / γ))
      ≤ γ * (1 + 2 * Real.sqrt (1 + K / γ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog]) hγ0.le
    _ = γ + 2 * (γ * Real.sqrt (1 + K / γ)) := by ring
    _ = γ + 2 * (Real.sqrt γ * Real.sqrt (γ + K)) := by rw [hmul_sqrt]
    _ ≤ Real.sqrt γ + 2 * (Real.sqrt γ * Real.sqrt (1 + K)) := by
        have := mul_le_mul_of_nonneg_left hγK (Real.sqrt_nonneg γ)
        linarith only [hγ_le_sqrt, this]
    _ ≤ 2 * Real.sqrt γ * (1 + Real.sqrt (1 + K)) := by
        have := Real.sqrt_nonneg γ; linarith only [this]
    _ ≤ 2 * (η / (4 * (1 + Real.sqrt (1 + K)))) * (1 + Real.sqrt (1 + K)) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
        positivity
    _ = η / 2 := by field_simp [show (1 + Real.sqrt (1 + K)) ≠ 0 by positivity]; ring
    _ ≤ η := by linarith only [hη]

lemma sqrt2_log5_add_half_lt_six_log2 :
    Real.sqrt 2 * Real.log 5 + 1 / 2 < 6 * Real.log 2 := by
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2log5 : 2 * Real.log 5 < 5 * Real.log 2 := by
    have hpow : ((5 : ℝ) ^ 2) < ((2 : ℝ) ^ 5) := by norm_num
    have h := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h; exact h
  have hhalf_lt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he := Real.exp_one_lt_d9
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  nlinarith only [hsqrt2_lt, hlog5_pos, h2log5, hhalf_lt]

/-! ### Cyclic orbit bound and `CleanState` mixed-radix / Hankel log bounds -/

section CleanBounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]

/-- A nonzero cyclic orbit bounds `Real.log ((Nat.card G).minFac : ℝ)`. -/
lemma log_minFac_le_of_cyclic_orbit {D₀ D₁ : Finset G} {L₀ L₁ : ℕ} {x : G}
    (hx0 : x ≠ 0) (horb : ∀ m : ℤ, m • x ∈ signedBall L₀ D₀ + signedBall L₁ D₁) :
    Real.log ((Nat.card G).minFac : ℝ) ≤
      (D₀.card : ℝ) * Real.log (2 * (L₀ : ℝ) + 1) +
      (D₁.card : ℝ) * Real.log (2 * (L₁ : ℝ) + 1) := by
  have hord_dvd : addOrderOf x ∣ Nat.card G := addOrderOf_dvd_natCard x
  have hord_gt1 : 1 < addOrderOf x := by
    have hpos : 0 < addOrderOf x := (isOfFinAddOrder_of_finite x).addOrderOf_pos
    have hne1 : addOrderOf x ≠ 1 := by
      intro horder
      exact hx0 (by simpa [horder] using addOrderOf_nsmul_eq_zero x)
    omega
  have hmin_le : (Nat.card G).minFac ≤ addOrderOf x :=
    Nat.minFac_le_of_dvd hord_gt1 hord_dvd
  -- `k ↦ (k : ℕ) • x` injects `Fin (addOrderOf x)` into `signedBall L₀ D₀ +
  -- signedBall L₁ D₁`.
  let f : Fin (addOrderOf x) → G := fun k => k.val • x
  have hinj : Function.Injective f := by
    have hstep (u v : Fin (addOrderOf x)) (huv : f u = f v) (hle : u.val ≤ v.val) :
        u.val = v.val := by
      have hsub : (v.val - u.val) • x = 0 := by
        have hu_eq : u.val • x + (v.val - u.val) • x = v.val • x := by
          rw [← add_nsmul, Nat.add_sub_of_le hle]
        have huv' : u.val • x = v.val • x := huv
        rw [huv'] at hu_eq
        simpa using hu_eq
      have hdvd : addOrderOf x ∣ v.val - u.val := addOrderOf_dvd_of_nsmul_eq_zero hsub
      have hlt : v.val - u.val < addOrderOf x := by have := v.isLt; omega
      have hz : v.val - u.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    intro a b hab
    apply Fin.ext
    rcases le_total a.val b.val with hle | hle
    · exact hstep a b hab hle
    · exact (hstep b a hab.symm hle).symm
  have hmaps : (univ : Finset (Fin (addOrderOf x))).image f ⊆
    signedBall L₀ D₀ + signedBall L₁ D₁ := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hy
    simpa [f] using horb (k.val : ℤ)
  have hcard_le : (Nat.card G).minFac ≤ (signedBall L₀ D₀ + signedBall L₁ D₁).card := by
    calc (Nat.card G).minFac ≤ addOrderOf x := hmin_le
      _ = ((univ : Finset (Fin (addOrderOf x))).image f).card := by
          rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      _ ≤ (signedBall L₀ D₀ + signedBall L₁ D₁).card := card_le_card hmaps
  have hP_pos : (0 : ℝ) < ((Nat.card G).minFac :
    ℝ) := by exact_mod_cast Nat.minFac_pos (Nat.card G)
  have hlog : Real.log ((Nat.card G).minFac : ℝ) ≤
      Real.log ((signedBall L₀ D₀ + signedBall L₁ D₁).card : ℝ) :=
    Real.log_le_log hP_pos (by exact_mod_cast hcard_le)
  exact hlog.trans (two_pool_ball_log_card_le D₀ D₁ L₀ L₁)

/-- Mixed-radix logarithmic bound for every `n • A` directly on a `CleanState st` using `E₀ =
cleanE st`, `P = st.suite.P₃`, and `L = 2 * r3 6`. -/
lemma clean_signed_growth_log_bound {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    {R : Finset G} (h0R : (0 : G) ∈ R) (hVR_Y : st.V \ R ⊆ st.Y)
    {k : G → ℕ} (hlo : ∀ x, 0 < k x) (hhi : ∀ x, k x ≤ 6)
    (hmove : ∀ x ∈ st.V \ R, ∃ y, y ≠ x ∧
      Links k st.V (cleanE st) st.suite.P₃ (2 * r3 6) x y)
    {b_hi : ℝ} (hb_pos : 0 < b_hi)
    (hb_cap : 2 * (2 * (st.V.card : ℝ) / (d : ℝ) + ((R.card : ℝ) + 2)) ≤ b_hi) :
    ∀ n : ℕ,
      let t := 4 * n + 6 * st.V.card
      Real.log ((n • A).card : ℝ) ≤
        (∑ a ∈ st.V, Real.log (k a : ℝ)) +
        b_hi * (1 + Real.log (1 + (t : ℝ) / b_hi)) +
        (st.D₀.card : ℝ) * (Real.log (2 * ((t * 7 ^ d * (2 * r3 6) *
          st.R₀ : ℕ) : ℝ) + 1) +
          Real.log (2 * ((n * st.R₀ : ℕ) : ℝ) + 1)) +
        ((st.S₁ ∪ st.suite.P₃).card : ℝ) *
          (Real.log (2 * ((t * 7 ^ d * (2 * r3 6) * (st.R₁ + 1) : ℕ) : ℝ) + 1) +
            Real.log (2 * ((n * st.R₁ : ℕ) : ℝ) + 1)) := by
  let errors := cleanE st
  have h0E : (0 : G) ∈ errors := zero_mem_twoPoolBall st.D₀ st.S₁ st.R₀ st.R₁
  have hsymE : ∀ x ∈ errors, -x ∈ errors := fun _ hx => neg_mem_twoPoolBall hx
  have hr3_6 : r3 6 = 171 := (r_chain_mono 6).2.2.2.2.2.2
  -- Denominator-`≤ 6^d` farness follows directly from `st.hiso` and
  -- `mem_signedBall_groupFractions`.
  have hfar : ∀ x ∈ st.V \ R, ∀ a ∈ st.V, x ≠ a → ∀ j : ℕ, 0 < j → j ≤ 6 ^ d →
      ¬ Cost2 errors st.suite.P₃ (2 * (6 ^ d * 7 ^ d * (2 * r3 6))) (j • (x - a)) := by
    intro x hx a ha hne j hj0 hjd hc
    have hL : 2 * (6 ^ d * 7 ^ d * (2 * r3 6)) ≤ max (684 * 42 ^ d) (4 * (V_max + 1) * 171) := by
      have heq : 2 * (6 ^ d * 7 ^ d * (2 * r3 6)) = 684 * 42 ^ d := by
        rw [hr3_6, ← mul_pow]; ring
      rw [heq]; exact le_max_left _ _
    obtain ⟨e, he, p, hp, hsum⟩ := mem_add.mp hc
    rw [nsmul_twoPoolBall] at he
    obtain ⟨e₀, he₀, e₁, he₁, rfl⟩ := mem_add.mp he
    have hjm : j • (x - a) ∈
        signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * st.R₀) st.D₀ +
          signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * (st.R₁ + 1))
            (st.S₁ ∪ st.suite.P₃) := by
      rw [← hsum, show e₀ + e₁ + p = e₀ + (e₁ + p) by abel]
      refine add_mem_add (signedBall_mono_radius (Nat.mul_le_mul_right st.R₀ hL) st.D₀ he₀) ?_
      have he₁' : e₁ ∈ signedBall (2 * (6 ^ d * 7 ^ d * (2 * r3 6)) *
        st.R₁) (st.S₁ ∪ st.suite.P₃) :=
        signedBall_subset_signedBall subset_union_left he₁
      have hp' : p ∈ signedBall (2 * (6 ^ d * 7 ^ d * (2 * r3 6))) (st.S₁ ∪ st.suite.P₃) :=
        signedBall_subset_signedBall subset_union_right hp
      have hs := signedBall_add_mem he₁' hp'
      rw [show 2 * (6 ^ d * 7 ^ d * (2 * r3 6)) * st.R₁ + 2 * (6 ^ d * 7 ^ d * (2 * r3 6)) =
          2 * (6 ^ d * 7 ^ d * (2 * r3 6)) * (st.R₁ + 1) by ring] at hs
      exact signedBall_mono_radius (Nat.mul_le_mul_right (st.R₁ + 1) hL) _ hs
    obtain ⟨u, hu, v, hv, huv⟩ := mem_add.mp hjm
    have hjp : j < (Nat.card G).minFac := lt_of_le_of_lt hjd hP_den
    have hu' := mem_signedBall_groupFractions (j := j) (by omega) hjd hP_den (x := invNat G j • u)
      (by rwa [← mul_nsmul, mul_comm (invNat G j) j, mul_nsmul, invNat_smul_cancel hj0 hjp])
    have hv' := mem_signedBall_groupFractions (j := j) (by omega) hjd hP_den (x := invNat G j • v)
      (by rwa [← mul_nsmul, mul_comm (invNat G j) j, mul_nsmul, invNat_smul_cancel hj0 hjp])
    have hxa : invNat G j • u + invNat G j • v = x - a := by
      rw [← smul_add, huv, invNat_smul_cancel hj0 hjp]
    exact st.hiso x (hVR_Y hx) a ha hne (hxa ▸ add_mem_add hu' hv')
  obtain ⟨B, hBcard, hgrowth⟩ :=
    signed_growth h0E hsymE st.h0V h0R hlo hhi hd hmove hfar
  intro n t
  have hts : t = 2 * n + 6 * st.V.card + 2 * n := by dsimp [t]; omega
  -- `n • A ⊆ signedBall (2 * n) st.V + (signedBall (n * st.R₀) st.D₀ + signedBall (n *
  -- st.R₁) st.S₁)`.
  have hcov_n : n • A ⊆ signedBall (2 * n) st.V +
      (signedBall (n * st.R₀) st.D₀ + signedBall (n * st.R₁) st.S₁) := by
    have hmul := nsmul_subset_nsmul_left (n := n) st.hcov
    rw [nsmul_add, nsmul_twoPoolBall] at hmul
    refine hmul.trans (add_subset_add_right ?_)
    have hV2 : st.V + st.V ⊆ signedBall 2 st.V := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
      exact signedBall_add_mem (mem_signedBall_one ha) (mem_signedBall_one hb)
    have hright := nsmul_subset_nsmul_left (n := n) hV2
    rwa [signedBall_nsmul, mul_comm n 2] at hright
  rcases (n • A).eq_empty_or_nonempty with hemp | hAne_n
  · rw [hemp, card_empty, Nat.cast_zero, Real.log_zero]
    have hst_mem : 0 ≤ ∑ a ∈ st.V, Real.log (k a : ℝ) :=
      sum_nonneg fun a _ => Real.log_nonneg (by exact_mod_cast hlo a)
    have hright : 0 ≤ b_hi * (1 + Real.log (1 + (t : ℝ) / b_hi)) :=
      mul_nonneg hb_pos.le (by
        have hge : (1 : ℝ) ≤ 1 + (t : ℝ) / b_hi := by
          linarith only [div_nonneg (Nat.cast_nonneg (α := ℝ) t) hb_pos.le]
        have hlg := Real.log_nonneg hge
        linarith only [hlg])
    have hcardst_nn' : 0 ≤ (st.D₀.card : ℝ) * (Real.log (2 * ((t * 7 ^ d *
      (2 * r3 6) * st.R₀ : ℕ) : ℝ) + 1) +
        Real.log (2 * ((n * st.R₀ : ℕ) : ℝ) + 1)) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg
        (Real.log_nonneg (le_add_of_nonneg_left (by positivity)))
        (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
    have hcardst_nn : 0 ≤ ((st.S₁ ∪ st.suite.P₃).card : ℝ) *
        (Real.log (2 * ((t * 7 ^ d * (2 * r3 6) * (st.R₁ + 1) : ℕ) : ℝ) + 1) +
          Real.log (2 * ((n * st.R₁ : ℕ) : ℝ) + 1)) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg
        (Real.log_nonneg (le_add_of_nonneg_left (by positivity)))
        (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
    linarith only [hst_mem, hright, hcardst_nn', hcardst_nn]
  -- Nonempty `n • A`: take logs of the product bound.
  have hgn := hgrowth (2 * n)
  rw [← hts] at hgn
  -- Bound the growth error ball by a two-pool ball on `(st.D₀, st.S₁ ∪ st.suite.P₃)`.
  let L_err := t * 7 ^ d * (2 * r3 6)
  have herr_sub : L_err • errors + signedBall L_err st.suite.P₃ ⊆
      signedBall (L_err * st.R₀) st.D₀ + signedBall (L_err * (st.R₁ +
        1)) (st.S₁ ∪ st.suite.P₃) := by
    intro x hx
    obtain ⟨e, he, p, hp, rfl⟩ := mem_add.mp hx
    rw [nsmul_twoPoolBall] at he
    obtain ⟨e₀, he₀, e₁, he₁, rfl⟩ := mem_add.mp he
    rw [show e₀ + e₁ + p = e₀ + (e₁ + p) by abel]
    refine add_mem_add he₀ ?_
    have he₁' : e₁ ∈ signedBall (L_err * st.R₁) (st.S₁ ∪ st.suite.P₃) :=
      signedBall_subset_signedBall subset_union_left he₁
    have hp' : p ∈ signedBall L_err (st.S₁ ∪ st.suite.P₃) :=
      signedBall_subset_signedBall subset_union_right hp
    have hs := signedBall_add_mem he₁' hp'
    rwa [show L_err * st.R₁ + L_err = L_err * (st.R₁ + 1) by ring] at hs
  have hE2_sub : signedBall (n * st.R₀) st.D₀ + signedBall (n * st.R₁) st.S₁ ⊆
      signedBall (n * st.R₀) st.D₀ + signedBall (n * st.R₁) (st.S₁ ∪ st.suite.P₃) :=
    add_subset_add_left (signedBall_subset_signedBall subset_union_left)
  have hcard_nA : (n • A).card ≤
      (∏ a ∈ st.V, k a) * (signedBall t B).card *
      (signedBall (L_err * st.R₀) st.D₀ + signedBall (L_err * (st.R₁ +
        1)) (st.S₁ ∪ st.suite.P₃)).card *
      (signedBall (n * st.R₀) st.D₀ + signedBall (n * st.R₁) (st.S₁ ∪
        st.suite.P₃)).card := by
    calc (n • A).card
        ≤ (signedBall (2 * n) st.V).card *
            (signedBall (n * st.R₀) st.D₀ + signedBall (n * st.R₁) st.S₁).card :=
          (card_le_card hcov_n).trans card_add_le
      _ ≤ ((∏ a ∈ st.V, k a) * (signedBall t B).card *
            (L_err • errors + signedBall L_err st.suite.P₃).card) *
            (signedBall (n * st.R₀) st.D₀ + signedBall (n *
              st.R₁) (st.S₁ ∪ st.suite.P₃)).card :=
          Nat.mul_le_mul hgn (card_le_card hE2_sub)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card herr_sub))
  have hpos_nA : (0 : ℝ) < ((n • A).card : ℝ) := by exact_mod_cast card_pos.mpr hAne_n
  have hpos_prod : (0 : ℝ) < ((∏ a ∈ st.V, k a : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun a _ => hlo a
  have hpos_B : (0 : ℝ) < ((signedBall t B).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨0, zero_mem_signedBall t B⟩
  have hpos_e1 : (0 : ℝ) <
      ((signedBall (L_err * st.R₀) st.D₀ + signedBall (L_err * (st.R₁ +
        1)) (st.S₁ ∪ st.suite.P₃)).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨0, zero_mem_twoPoolBall _ _ _ _⟩
  have hpos_e2 : (0 : ℝ) <
      ((signedBall (n * st.R₀) st.D₀ + signedBall (n * st.R₁) (st.S₁ ∪
        st.suite.P₃)).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨0, zero_mem_twoPoolBall _ _ _ _⟩
  have hlog : Real.log ((n • A).card : ℝ) ≤
      Real.log ((∏ a ∈ st.V, k a : ℕ) : ℝ) + Real.log ((signedBall t B).card : ℝ) +
      Real.log ((signedBall (L_err * st.R₀) st.D₀ + signedBall (L_err *
        (st.R₁ + 1)) (st.S₁ ∪ st.suite.P₃)).card : ℝ) +
      Real.log ((signedBall (n * st.R₀) st.D₀ + signedBall (n *
        st.R₁) (st.S₁ ∪ st.suite.P₃)).card : ℝ) := by
    have hcast : ((n • A).card : ℝ) ≤ ((∏ a ∈ st.V,
      k a : ℕ) : ℝ) * ((signedBall t B).card : ℝ) *
        ((signedBall (L_err * st.R₀) st.D₀ + signedBall (L_err *
          (st.R₁ + 1)) (st.S₁ ∪ st.suite.P₃)).card : ℝ) *
        ((signedBall (n * st.R₀) st.D₀ + signedBall (n * st.R₁) (st.S₁ ∪
          st.suite.P₃)).card : ℝ) := by
      exact_mod_cast hcard_nA
    calc Real.log ((n • A).card : ℝ)
        ≤ Real.log (((∏ a ∈ st.V, k a : ℕ) : ℝ) * ((signedBall t B).card : ℝ) *
            ((signedBall (L_err * st.R₀) st.D₀ + signedBall (L_err *
              (st.R₁ + 1)) (st.S₁ ∪ st.suite.P₃)).card : ℝ) *
            ((signedBall (n * st.R₀) st.D₀ + signedBall (n *
              st.R₁) (st.S₁ ∪ st.suite.P₃)).card : ℝ)) :=
          Real.log_le_log hpos_nA hcast
      _ = _ := by
          rw [Real.log_mul (mul_pos (mul_pos hpos_prod hpos_B) hpos_e1).ne' hpos_e2.ne',
            Real.log_mul (mul_pos hpos_prod hpos_B).ne' hpos_e1.ne',
            Real.log_mul hpos_prod.ne' hpos_B.ne']
  have hlog_prod : Real.log ((∏ a ∈ st.V, k a : ℕ) : ℝ) = ∑ a ∈ st.V,
    Real.log (k a : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun a _ => by exact_mod_cast (hlo a).ne']
  have h2B_le : (2 * B.card : ℝ) ≤ b_hi := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hB_r : (B.card : ℝ) ≤ 2 * (st.V.card : ℝ) / (d : ℝ) + ((R.card : ℝ) + 2) := by
      have hcast : (d : ℝ) * (B.card : ℝ) ≤ 2 * (st.V.card : ℝ) +
        (d : ℝ) * ((R.card : ℝ) + 2) := by
        exact_mod_cast hBcard
      rw [← mul_le_mul_iff_right₀ hd_pos]
      have : (2 * (st.V.card : ℝ) / (d : ℝ) + ((R.card : ℝ) + 2)) * (d : ℝ) =
          2 * (st.V.card : ℝ) + (d : ℝ) * ((R.card : ℝ) + 2) := by field_simp [hd_pos.ne']
      linarith only [hcast, this]
    linarith only [hB_r, hb_cap]
  have hlog_B := signedBall_log_card_le_stars_bars t B hb_pos h2B_le
  have hlog_e1 := two_pool_ball_log_card_le st.D₀ (st.S₁ ∪
    st.suite.P₃) (L_err * st.R₀) (L_err * (st.R₁ + 1))
  have hlog_e2 := two_pool_ball_log_card_le st.D₀ (st.S₁ ∪
    st.suite.P₃) (n * st.R₀) (n * st.R₁)
  linarith only [hlog, hlog_prod, hlog_B, hlog_e1, hlog_e2]

omit [Finite G] in
/-- Convert `¬ HasNo3Tuple V E Q L x` into `∃ y, y ≠ x ∧ Links k V E Q L x y` when `k x = 3`.
-/
lemma links3_of_not_hasNo3Tuple {V E Q : Finset G} {L : ℕ} {k : G → ℕ} {x : G}
    (hkx : k x = 3) (hnot : ¬ HasNo3Tuple V E Q L x) :
    ∃ y, y ≠ x ∧ Links k V E Q L x y := by
  unfold HasNo3Tuple at hnot
  push Not at hnot
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, hc, hne⟩ := hnot
  have hex : (u₁ ≠ x ∧ u₂ + u₃ ∈ (2 : ℕ) • V ∧
    u₁ + (u₂ + u₃) = u₁ + u₂ + u₃) ∨
      (u₂ ≠ x ∧ u₁ + u₃ ∈ (2 : ℕ) • V ∧
        u₂ + (u₁ + u₃) = u₁ + u₂ + u₃) ∨
      (u₃ ≠ x ∧ u₁ + u₂ ∈ (2 : ℕ) • V ∧
        u₃ + (u₁ + u₂) = u₁ + u₂ + u₃) := by
    by_cases hleft : u₁ = x
    · by_cases hright : u₂ = x
      · exact .inr (.inr ⟨hne hleft hright,
          by rw [two_nsmul]; exact add_mem_add hu₁ hu₂, by abel⟩)
      · exact .inr (.inl ⟨hright, by rw [two_nsmul]; exact add_mem_add hu₁ hu₃, by abel⟩)
    · exact .inl ⟨hleft, by rw [two_nsmul]; exact add_mem_add hu₂ hu₃, by abel⟩
  rcases hex with ⟨hleft, hw, hsum⟩ | ⟨hright, hw, hsum⟩ | ⟨hthird, hw, hsum⟩
  · exact ⟨u₁, hleft, hu₁, u₂ + u₃, by simpa [hkx] using hw, by simpa [hkx,
      hsum] using hc⟩
  · exact ⟨u₂, hright, hu₂, u₁ + u₃, by simpa [hkx] using hw, by simpa [hkx,
      hsum] using hc⟩
  · exact ⟨u₃, hthird, hu₃, u₁ + u₂, by simpa [hkx] using hw, by simpa [hkx,
      hsum] using hc⟩

omit [Finite G] in
/-- Convert a changed 5-tuple into `∃ y, y ≠ x ∧ Links k V E Q L x y` when `k x = 5`. -/
lemma links5_of_5tuple {V E Q : Finset G} {L : ℕ} {k : G → ℕ} {x : G}
    (hkx : k x = 5)
    (hV_mem : ∃ u₁ ∈ V, ∃ u₂ ∈ V, ∃ u₃ ∈ V, ∃ u₄ ∈ V, ∃ u₅ ∈ V,
      ¬ (u₁ = x ∧ u₂ = x ∧ u₃ = x ∧ u₄ = x ∧ u₅ = x) ∧
      Cost2 E Q L ((5 : ℕ) • x - (u₁ + u₂ + u₃ + u₄ + u₅))) :
    ∃ y, y ≠ x ∧ Links k V E Q L x y := by
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, u₅, hu₅, hne, hc⟩ := hV_mem
  have h4V (a b c d : G) (ha : a ∈ V) (hb : b ∈ V) (hc' : c ∈ V) (hd' : d ∈ V) :
      a + b + c + d ∈ (4 : ℕ) • V := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]
    rw [show a + b + c + d = (a + b) + (c + d) by abel]
    exact add_mem_add (add_mem_add ha hb) (add_mem_add hc' hd')
  by_cases hleft : u₁ = x
  · by_cases hright : u₂ = x
    · by_cases hu₃_eq : u₃ = x
      · by_cases hu₄_eq : u₄ = x
        · have h5ne : u₅ ≠ x := fun h => hne ⟨hleft, hright, hu₃_eq, hu₄_eq, h⟩
          exact ⟨u₅, h5ne, hu₅,
            u₁ + u₂ + u₃ + u₄, by simpa [hkx] using h4V _ _ _ _ hu₁ hu₂ hu₃ hu₄,
            by simpa [hkx, show u₅ + (u₁ + u₂ + u₃ + u₄) = u₁ +
              u₂ + u₃ + u₄ + u₅ by abel] using hc⟩
        · exact ⟨u₄, hu₄_eq, hu₄,
            u₁ + u₂ + u₃ + u₅, by simpa [hkx] using h4V _ _ _ _ hu₁ hu₂ hu₃ hu₅,
            by simpa [hkx, show u₄ + (u₁ + u₂ + u₃ + u₅) = u₁ +
              u₂ + u₃ + u₄ + u₅ by abel] using hc⟩
      · exact ⟨u₃, hu₃_eq, hu₃,
          u₁ + u₂ + u₄ + u₅, by simpa [hkx] using h4V _ _ _ _ hu₁ hu₂ hu₄ hu₅,
          by simpa [hkx, show u₃ + (u₁ + u₂ + u₄ + u₅) = u₁ +
            u₂ + u₃ + u₄ + u₅ by abel] using hc⟩
    · exact ⟨u₂, hright, hu₂,
        u₁ + u₃ + u₄ + u₅, by simpa [hkx] using h4V _ _ _ _ hu₁ hu₃ hu₄ hu₅,
        by simpa [hkx, show u₂ + (u₁ + u₃ + u₄ + u₅) = u₁ +
          u₂ + u₃ + u₄ + u₅ by abel] using hc⟩
  · exact ⟨u₁, hleft, hu₁,
      u₂ + u₃ + u₄ + u₅, by simpa [hkx] using h4V _ _ _ _ hu₂ hu₃ hu₄ hu₅,
      by simpa [hkx, show u₁ + (u₂ + u₃ + u₄ + u₅) = u₁ + u₂ +
        u₃ + u₄ + u₅ by abel] using hc⟩

end CleanBounds

/-! ### Explicit `rpow` bounds on `markBudget`, two-pool budgets, and dense sum -/

/-- At `r = s ^ (-(1/200 : ℝ))`, `markBudget r v u = O(s ^ (199/200 : ℝ))` whenever `v ≤ (C +
2) * s` and `u ≤ (C + 2) * s ^ (9/5 : ℝ)`. -/
lemma markBudget_rpow_bound {C : ℝ} (hC : 0 < C) :
    ∃ K_st : ℝ, 0 < K_st ∧ ∃ S_st : ℝ, 2 ≤ S_st ∧
      ∀ s : ℝ, S_st ≤ s → ∀ v u : ℕ,
        (v : ℝ) ≤ (C + 2) * s → (u : ℝ) ≤ (C + 2) * s ^ (9 / 5 : ℝ) →
        markBudget (s ^ (-(1 / 200 : ℝ))) v u ≤ K_st * s ^ (199 / 200 : ℝ) := by
  have hcmin := cMinAbs_pos
  let C₁_max := max (1 : ℝ) (16 / cMinAbs)
  have hC₁_pos : 0 < C₁_max := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let K_B : ℝ := max 1 (12 * 288 / cMinAbs)
  have hKB_pos : 0 < K_B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let K_h1 : ℝ := 2 * Real.sqrt (C₁_max * (C + 2) / (cMinAbs / 8))
  let tI : ℝ := (2 : ℝ) ^ (2 * 3)
  let K_h2 : ℝ := tI * 6 * ((1 + 4 * C₁_max) * tI * (16 * Real.sqrt ((C +
    2) / (cMinAbs / 8))) + 1)
  let K_h : ℝ := max K_h1 K_h2
  have hKh_nn : 0 ≤ K_h := le_trans (by positivity) (le_max_left _ _)
  let K_st : ℝ := max (24 * Real.sqrt (C + 2))
    (9 * (1 + 2 * K_B) + 6 * (2 * (C + 2) + 256 * 6 / cMinAbs) + (1 + 3 * K_B) * K_h) + 1
  refine ⟨K_st, by positivity, 2, le_rfl, fun s hs v u hv hu => ?_⟩
  have hs0 : 0 < s := by linarith only [hs]
  have hs1 : 1 ≤ s := by linarith only [hs]
  let r := s ^ (-(1 / 200 : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hs0 _
  -- Bound `absB r ≤ K_B * s ^ (3/100)`.
  have hB_le : absB r ≤ K_B * s ^ (3 / 100 : ℝ) := by
    have hr6 : r ^ (6 : ℕ) = s ^ (-(3 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    have hdiv : 12 / absEta r = (12 * 288 / cMinAbs) * s ^ (3 / 100 : ℝ) := by
      unfold absEta
      rw [hr6, Real.rpow_neg hs0.le]
      field_simp [hcmin.ne', (Real.rpow_pos_of_pos hs0 _).ne']
    have hs3 : (1 : ℝ) ≤ s ^ (3 / 100 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
    unfold absB
    apply max_le
    · exact (le_max_left _ _).trans (le_mul_of_one_le_right hKB_pos.le hs3)
    · rw [hdiv]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs0.le _)
  -- Bound `hitMarkBudget 3 cMinAbs r u ≤ K_h * s ^ (183/200)`.
  have hhit_le : hitMarkBudget 3 cMinAbs r (u : ℝ) ≤ K_h * s ^ (183 / 200 : ℝ) := by
    have hρ : cMinAbs / 8 * r ^ (2 * 3) = (cMinAbs / 8) * s ^ (-(3 / 100 : ℝ)) := by
      congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    have hu_div : (u : ℝ) / (cMinAbs / 8 * r ^ (2 * 3)) ≤
        ((C + 2) / (cMinAbs / 8)) * s ^ (183 / 100 : ℝ) := by
      rw [hρ, Real.rpow_neg hs0.le]
      have hpos_r := Real.rpow_pos_of_pos hs0 (3 / 100 : ℝ)
      have heq : (u : ℝ) / ((cMinAbs / 8) * (s ^ (3 / 100 : ℝ))⁻¹) =
          ((u : ℝ) * s ^ (3 / 100 : ℝ)) / (cMinAbs / 8) := by
        field_simp [hcmin.ne', hpos_r.ne']
      rw [heq]
      have hmul : (u : ℝ) * s ^ (3 / 100 : ℝ) ≤ (C + 2) * s ^ (183 / 100 : ℝ) := by
        calc (u : ℝ) * s ^ (3 / 100 : ℝ)
            ≤ ((C + 2) * s ^ (9 / 5 : ℝ)) * s ^ (3 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_right hu hpos_r.le
          _ = (C + 2) * (s ^ (9 / 5 : ℝ) * s ^ (3 / 100 : ℝ)) := by ring
          _ = (C + 2) * s ^ (183 / 100 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      have hdiv' := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ cMinAbs / 8)
      exact hdiv'.trans_eq (by ring)
    have hsqrt_u : Real.sqrt ((u : ℝ) / (cMinAbs / 8 * r ^ (2 * 3))) ≤
        Real.sqrt ((C + 2) / (cMinAbs / 8)) * s ^ (183 / 200 : ℝ) := by
      have hdiv' := Real.sqrt_le_sqrt hu_div
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (s ^ (183 / 100 : ℝ)),
        ← Real.rpow_mul hs0.le] at hdiv'
      simpa [show (183 / 100 : ℝ) * 2⁻¹ = 183 / 200 by norm_num] using hdiv'
    have hsqrt_cu : Real.sqrt (C₁_max * (u : ℝ) / (cMinAbs / 8 * r ^ (2 * 3))) ≤
        Real.sqrt (C₁_max * (C + 2) / (cMinAbs / 8)) * s ^ (183 / 200 : ℝ) := by
      rw [mul_div_assoc, Real.sqrt_mul hC₁_pos.le, mul_div_assoc,
        Real.sqrt_mul hC₁_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsqrt_u (Real.sqrt_nonneg _)
    have hs183 : (1 : ℝ) ≤ s ^ (183 / 200 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
    unfold hitMarkBudget
    apply max_le
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left K_h1 K_h2)
        (Real.rpow_nonneg hs0.le _))
      dsimp only [K_h1, C₁_max] at hsqrt_cu ⊢
      linarith only [hsqrt_cu]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right K_h1 K_h2)
        (Real.rpow_nonneg hs0.le _))
      dsimp only [K_h2, tI, C₁_max]
      have hdiv' : (1 + 4 * max (1 : ℝ) (16 / cMinAbs)) * (2 : ℝ) ^ (2 * 3) *
          (16 * Real.sqrt ((u : ℝ) / (cMinAbs / 8 * r ^ (2 * 3)))) + 1 ≤
          ((1 + 4 * max (1 : ℝ) (16 / cMinAbs)) * (2 : ℝ) ^ (2 * 3) *
            (16 * Real.sqrt ((C + 2) / (cMinAbs / 8))) + 1) * s ^ (183 / 200 : ℝ) := by
        have hpos_a : 0 ≤ (1 + 4 * max (1 : ℝ) (16 / cMinAbs)) * (2 : ℝ) ^ (2 * 3) * 16 := by
          have : (0 : ℝ) ≤ max (1 : ℝ) (16 / cMinAbs) :=
            le_trans (by norm_num) (le_max_left _ _)
          positivity
        have hmul := mul_le_mul_of_nonneg_left hsqrt_u hpos_a
        linarith only [hmul, hs183]
      have hmul' := mul_le_mul_of_nonneg_left hdiv' (by positivity : (0 : ℝ) ≤
        (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ))
      have hcast : ((2 * 3 : ℕ) : ℝ) = 6 := by norm_num
      rw [hcast] at hmul'
      linarith only [hmul']
  -- Combine all terms under `s ^ (199/200)`.
  have hs_9_10 : s ^ (9 / 10 : ℝ) ≤ s ^ (199 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have hs_3_100 : s ^ (3 / 100 : ℝ) ≤ s ^ (199 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have hs_189 : s ^ (189 / 200 : ℝ) ≤ s ^ (199 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have hs_1 : (1 : ℝ) ≤ s ^ (199 / 200 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
  unfold markBudget
  apply max_le
  · have hsqrt_u : Real.sqrt (u : ℝ) ≤ Real.sqrt (C + 2) * s ^ (9 / 10 : ℝ) := by
      have hdiv' := Real.sqrt_le_sqrt hu
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (s ^ (9 / 5 : ℝ)),
        ← Real.rpow_mul hs0.le] at hdiv'
      simpa [show (9 / 5 : ℝ) * 2⁻¹ = 9 / 10 by norm_num] using hdiv'
    have hK_ge : 24 * Real.sqrt (C + 2) ≤ K_st :=
      (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    calc 24 * Real.sqrt (u : ℝ) ≤ 24 * Real.sqrt (C + 2) * s ^ (9 /
      10 : ℝ) := by linarith only [hsqrt_u]
      _ ≤ K_st * s ^ (199 / 200 : ℝ) :=
        mul_le_mul hK_ge hs_9_10 (Real.rpow_nonneg hs0.le _) (by positivity)
  · have ht1 : 9 * (1 + 2 * absB r) ≤ 9 * (1 + 2 * K_B) * s ^ (199 / 200 : ℝ) := by
      have habsB_le : 1 + 2 * absB r ≤ (1 + 2 * K_B) * s ^ (3 / 100 : ℝ) := by
        have hs_one : (1 : ℝ) ≤ s ^ (3 / 100 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
        linarith only [hB_le, hs_one]
      calc 9 * (1 + 2 * absB r) ≤ 9 * (1 + 2 * K_B) * s ^ (3 / 100 :
        ℝ) := by linarith only [habsB_le]
        _ ≤ 9 * (1 + 2 * K_B) * s ^ (199 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_left hs_3_100 (by positivity)
    have ht2 : 6 * (2 * r * (v : ℝ) + 256 * 6 / cMinAbs) ≤
        6 * (2 * (C + 2) + 256 * 6 / cMinAbs) * s ^ (199 / 200 : ℝ) := by
      have hrv : r * (v : ℝ) ≤ (C + 2) * s ^ (199 / 200 : ℝ) := by
        calc r * (v : ℝ) ≤ r * ((C + 2) * s) := mul_le_mul_of_nonneg_left hv hr0.le
          _ = (C + 2) * (s ^ (-(1 / 200 : ℝ)) * s ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = (C + 2) * s ^ (199 / 200 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      have hconst : 256 * 6 / cMinAbs ≤ (256 * 6 / cMinAbs) * s ^ (199 / 200 : ℝ) :=
        le_mul_of_one_le_right (by positivity) hs_1
      linarith only [hrv, hconst]
    have ht3 : (1 + 3 * absB r) * hitMarkBudget 3 cMinAbs r (u : ℝ) ≤
        (1 + 3 * K_B) * K_h * s ^ (199 / 200 : ℝ) := by
      have h1B : 1 + 3 * absB r ≤ (1 + 3 * K_B) * s ^ (3 / 100 : ℝ) := by
        have hs_one : (1 : ℝ) ≤ s ^ (3 / 100 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
        linarith only [hB_le, hs_one]
      have hnn : 0 ≤ hitMarkBudget 3 cMinAbs r (u : ℝ) := by
        unfold hitMarkBudget; exact le_trans (by positivity) (le_max_left _ _)
      calc (1 + 3 * absB r) * hitMarkBudget 3 cMinAbs r (u : ℝ)
          ≤ ((1 + 3 * K_B) * s ^ (3 / 100 : ℝ)) * (K_h * s ^ (183 / 200 : ℝ)) :=
            mul_le_mul h1B hhit_le hnn (by positivity)
        _ = (1 + 3 * K_B) * K_h * (s ^ (3 / 100 : ℝ) * s ^ (183 / 200 : ℝ)) := by ring
        _ = (1 + 3 * K_B) * K_h * s ^ (189 / 200 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ (1 + 3 * K_B) * K_h * s ^ (199 / 200 : ℝ) :=
            mul_le_mul_of_nonneg_left hs_189 (mul_nonneg (by positivity) hKh_nn)
    have hK_ge : 9 * (1 + 2 * K_B) + 6 * (2 * (C + 2) + 256 * 6 / cMinAbs) +
        (1 + 3 * K_B) * K_h ≤ K_st :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hsum : 9 * (1 + 2 * absB r) + 6 * (2 * r * (v : ℝ) + 256 * 6 / cMinAbs) +
        (1 + 3 * absB r) * hitMarkBudget 3 cMinAbs r (u : ℝ) ≤
        (9 * (1 + 2 * K_B) + 6 * (2 * (C + 2) + 256 * 6 / cMinAbs) +
          (1 + 3 * K_B) * K_h) * s ^ (199 / 200 : ℝ) := by
      linarith only [ht1, ht2, ht3]
    exact hsum.trans (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hs0.le _))

/-- Algebra helper turning `weighted_radix_bound` into `∑ x ∈ N', log (k x) ≤
  (√2 log 5 + η/2)
s`. -/
lemma radix_sum_le {η s : ℝ} (hη : 0 < η) (hs : 4 ≤ s)
    {nA nY nN nB m M_exc D_miss : ℕ} {η_deg sumLog : ℝ}
    (hη0 : 0 < η_deg) (hη1 : η_deg ≤ 1 / 2)
    (hη_small : 4 * η_deg * (Real.log 3) ^ 2 ≤ η * Real.log 5 / 8)
    (hB_le_N : nB ≤ nN) (hN_big : 2 * D_miss < nN)
    (hB_pos : 0 < nB)
    (hcs : sumLog ^ 2 ≤ ((2 * nA + nY * (2 * m + 1) ^ 2 : ℕ) : ℝ) *
      (((nB : ℝ) / ((nN : ℝ) - (D_miss : ℝ))) * (Real.log 5) ^ 2 +
       (2 / (1 - η_deg)) * (((nN - nB : ℕ) : ℝ) / (nN : ℝ)) * (Real.log 3) ^ 2 +
       ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (nB : ℝ)) * (Real.log 3) ^ 2))
    (hdeg_err : (nY : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ η / 10 * s ^ 2)
    (hA_eq : (nA : ℝ) = s ^ 2)
    (hmiss_err : 2 * (D_miss : ℝ) / (nN : ℝ) * (Real.log 5) ^ 2 +
      ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (nB : ℝ)) * (Real.log 3) ^ 2 ≤
      η * Real.log 5 / 8) :
    sumLog ≤ (Real.sqrt 2 * Real.log 5 + η / 2) * s := by
  have hs0 : 0 < s := by linarith only [hs]
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog5_lt2 : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos 1]
  have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hNpos : (0 : ℝ) < (nN : ℝ) := by exact_mod_cast (by omega : 0 < nN)
  let θ : ℝ := (nB : ℝ) / (nN : ℝ)
  have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hθ1 : θ ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hB_le_N)
  have h1mθ : (((nN - nB : ℕ) : ℝ) / (nN : ℝ)) = 1 - θ := by
    rw [Nat.cast_sub hB_le_N, sub_div, div_self hNpos.ne']
  have hden_pos : (0 : ℝ) < (nN : ℝ) - (D_miss : ℝ) := by
    have : (D_miss : ℝ) < (nN : ℝ) := by exact_mod_cast (by omega : D_miss < nN)
    linarith only [this]
  have hden_ge : (nN : ℝ) / 2 ≤ (nN : ℝ) - (D_miss : ℝ) := by
    have : 2 * (D_miss : ℝ) ≤ (nN : ℝ) := by exact_mod_cast hN_big.le
    linarith only [this]
  have hθ'_le : (nB : ℝ) / ((nN : ℝ) - (D_miss : ℝ)) ≤ θ + 2 *
    (D_miss : ℝ) / (nN : ℝ) := by
    have hdiff : (nB : ℝ) / ((nN : ℝ) - (D_miss : ℝ)) - θ =
        (nB : ℝ) * (D_miss : ℝ) / (((nN : ℝ) - (D_miss : ℝ)) * (nN : ℝ)) := by
      dsimp only [θ]; field_simp [hden_pos.ne', hNpos.ne']; ring
    have hstep : (nB : ℝ) * (D_miss : ℝ) / (((nN : ℝ) - (D_miss : ℝ)) * (nN : ℝ)) ≤
        (nN : ℝ) * (D_miss : ℝ) / (((nN : ℝ) / 2) * (nN : ℝ)) := by
      have hBn : (nB : ℝ) ≤ (nN : ℝ) := by exact_mod_cast hB_le_N
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBn
        (Nat.cast_nonneg _)) (mul_pos hden_pos hNpos).le).trans ?_
      exact div_le_div_of_nonneg_left (mul_nonneg hNpos.le (Nat.cast_nonneg _))
        (mul_pos (by linarith only [hNpos]) hNpos) (mul_le_mul_of_nonneg_right hden_ge hNpos.le)
    have hsimp : (nN : ℝ) * (D_miss : ℝ) / (((nN : ℝ) / 2) * (nN :
      ℝ)) = 2 * (D_miss : ℝ) / (nN : ℝ) := by
      field_simp [hNpos.ne']
    linarith only [hdiff, hstep, hsimp]
  have h1mη : 1 / 2 ≤ 1 - η_deg := by linarith only [hη1]
  have h2div : 2 / (1 - η_deg) ≤ 2 + 4 * η_deg := by
    rw [div_le_iff₀ (by linarith only [h1mη])]
    nlinarith only [hη0, hη1]
  have hcw := split_caro_wei_radix_bound θ hθ1
  have hbrack :
      ((nB : ℝ) / ((nN : ℝ) - (D_miss : ℝ))) * (Real.log 5) ^ 2 +
      (2 / (1 - η_deg)) * (((nN - nB : ℕ) : ℝ) / (nN : ℝ)) * (Real.log 3) ^ 2 +
      ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (nB : ℝ)) * (Real.log 3) ^ 2 ≤
      (Real.log 5) ^ 2 + η * Real.log 5 / 4 := by
    rw [h1mθ]
    have hmul := mul_le_mul_of_nonneg_right hθ'_le (sq_nonneg (Real.log 5))
    have h1r : (θ + 2 * (D_miss : ℝ) / (nN : ℝ)) * (Real.log 5) ^ 2 =
        θ * (Real.log 5) ^ 2 + 2 * (D_miss : ℝ) / (nN : ℝ) * (Real.log 5) ^ 2 := by ring
    have hright : (2 / (1 - η_deg)) * (1 - θ) * (Real.log 3) ^ 2 ≤
        2 * (1 - θ) * (Real.log 3) ^ 2 + 4 * η_deg * (Real.log 3) ^ 2 := by
      have hmul' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2div (show 0 ≤ 1 - θ by linarith only [hθ1]))
        (sq_nonneg (Real.log 3))
      have h3r : (2 + 4 * η_deg) * (1 - θ) * (Real.log 3) ^ 2 =
          2 * (1 - θ) * (Real.log 3) ^ 2 + 4 * η_deg * (1 - θ) * (Real.log 3) ^ 2 := by ring
      have hη_le : 4 * η_deg * (1 - θ) * (Real.log 3) ^ 2 ≤ 4 * η_deg * (Real.log 3) ^ 2 := by
        have hnn : 0 ≤ 4 * η_deg * (Real.log 3) ^ 2 := by positivity
        nlinarith only [hθ0, hnn]
      linarith only [hmul', h3r, hη_le]
    linarith only [hmul, h1r, hright, hcw, hη_small, hmiss_err]
  have hdeg_tot : ((2 * nA + nY * (2 * m + 1) ^ 2 : ℕ) : ℝ) ≤ (2 + η / 10) * s ^ 2 := by
    push_cast at hdeg_err ⊢; rw [hA_eq]; linarith only [hdeg_err]
  have hbrack_nn : 0 ≤ ((nB : ℝ) / ((nN : ℝ) - (D_miss : ℝ))) * (Real.log 5) ^ 2 +
      (2 / (1 - η_deg)) * (((nN - nB : ℕ) : ℝ) / (nN : ℝ)) * (Real.log 3) ^ 2 +
      ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (nB : ℝ)) * (Real.log 3) ^ 2 := by
    have hη_nn : 0 ≤ 1 - η_deg := by linarith only [h1mη]
    positivity
  have hsq : sumLog ^ 2 ≤ ((Real.sqrt 2 * Real.log 5 + η / 2) * s) ^ 2 := by
    have hprod : sumLog ^ 2 ≤ ((2 + η / 10) * s ^ 2) * ((Real.log 5) ^ 2 +
      η * Real.log 5 / 4) :=
      hcs.trans (mul_le_mul hdeg_tot hbrack hbrack_nn (by positivity))
    have hcoef : (2 + η / 10) * ((Real.log 5) ^ 2 + η * Real.log 5 / 4) ≤
        (Real.sqrt 2 * Real.log 5 + η / 2) ^ 2 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hmul : (Real.sqrt 2 * Real.log 5 + η / 2) ^ 2 =
          2 * (Real.log 5) ^ 2 + Real.sqrt 2 * η * Real.log 5 + η ^ 2 / 4 := by
        calc (Real.sqrt 2 * Real.log 5 + η / 2) ^ 2
            = (Real.sqrt 2) ^ 2 * (Real.log 5) ^ 2 + Real.sqrt 2 * η *
              Real.log 5 + η ^ 2 / 4 := by ring
          _ = 2 * (Real.log 5) ^ 2 + Real.sqrt 2 * η * Real.log 5 + η ^ 2 / 4 := by rw [hsq2]
      have hlhs_r : (2 + η / 10) * ((Real.log 5) ^ 2 + η * Real.log 5 / 4) =
          2 * (Real.log 5) ^ 2 + (1 / 10) * (η * (Real.log 5) ^ 2) +
            (1 / 2) * (η * Real.log 5) + (1 / 40) * (η ^ 2 * Real.log 5) := by ring
      rw [hmul, hlhs_r]
      have hηl : 0 < η * Real.log 5 := mul_pos hη hlog5_pos
      have hright : η * (Real.log 5) ^ 2 ≤ 2 * (η * Real.log 5) := by
        nlinarith only [hηl, hlog5_lt2]
      have hη_le' : η ^ 2 * Real.log 5 ≤ 2 * η ^ 2 := by
        nlinarith only [sq_nonneg η, hlog5_lt2]
      have hη_le : η * Real.log 5 ≤ Real.sqrt 2 * η * Real.log 5 := by
        calc η * Real.log 5 = 1 * (η * Real.log 5) := (one_mul _).symm
          _ ≤ Real.sqrt 2 * (η * Real.log 5) := mul_le_mul_of_nonneg_right hsqrt2_ge1 hηl.le
          _ = Real.sqrt 2 * η * Real.log 5 := by ring
      linarith only [hright, hη_le', hη_le, hηl, sq_nonneg η]
    calc sumLog ^ 2
        ≤ ((2 + η / 10) * s ^ 2) * ((Real.log 5) ^ 2 + η * Real.log 5 / 4) := hprod
      _ = (2 + η / 10) * ((Real.log 5) ^ 2 + η * Real.log 5 / 4) * s ^ 2 := by ring
      _ ≤ (Real.sqrt 2 * Real.log 5 + η / 2) ^ 2 * s ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg s)
      _ = ((Real.sqrt 2 * Real.log 5 + η / 2) * s) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (Real.sqrt 2 * Real.log 5 + η / 2) * s := by positivity
  exact le_of_sq_le_sq hsq hrhs_nn

/-- The mixed-radix bound contradicts the lower bound from the Hankel minor. -/
lemma clean_contradiction_from_radix_sum {G : Type} [AddCommGroup G] [DecidableEq G]
    [Finite G] {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak)
    (hA : A.Nonempty) (hU32 : Uniform A 3 2)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    {R : Finset G} (h0R : (0 : G) ∈ R) (hVR_Y : st.V \ R ⊆ st.Y)
    {k : G → ℕ} (hlo : ∀ x, 0 < k x) (hhi : ∀ x, k x ≤ 6)
    (hmove : ∀ x ∈ st.V \ R, ∃ y, y ≠ x ∧
      Links k st.V (cleanE st) st.suite.P₃ (2 * r3 6) x y)
    {s η γ K_t : ℝ} (hs : 4 ≤ s) (hη0 : 0 < η) (hη_le : η ≤ 1 / 4)
    (hγ0 : 0 < γ)
    (hP_lb : (Real.sqrt 2 * Real.log 5 + 2 * η) * s < Real.log ((Nat.card G).minFac : ℝ))
    (hsum_le : ∑ a ∈ st.V, Real.log (k a : ℝ) ≤ (Real.sqrt 2 * Real.log 5 + η / 2) * s)
    (hb_cap : 2 * (2 * (st.V.card : ℝ) / (d : ℝ) + ((R.card : ℝ) + 2)) ≤ γ * s)
    (hγ_ent : γ * (1 + Real.log (1 + K_t / γ)) ≤ η / 4)
    (hm_h : ℕ) (hm_pos : 0 < hm_h) (hm_ge : 3 * s ≤ (hm_h : ℝ))
    (hlog_mh : Real.log ((2 * hm_h + 1 : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * s)
    (ht_le : ((4 * (3 * hm_h) + 6 * st.V.card : ℕ) : ℝ) ≤ K_t * s)
    (herr_bound : ∀ n : ℕ, n ≤ 3 * hm_h →
      let t := 4 * n + 6 * st.V.card
      (st.D₀.card : ℝ) * (Real.log (2 * ((t * 7 ^ d * (2 * r3 6) * st.R₀ : ℕ) : ℝ) + 1) +
        Real.log (2 * ((n * st.R₀ : ℕ) : ℝ) + 1)) +
      ((st.S₁ ∪ st.suite.P₃).card : ℝ) *
        (Real.log (2 * ((t * 7 ^ d * (2 * r3 6) * (st.R₁ + 1) : ℕ) : ℝ) + 1) +
          Real.log (2 * ((n * st.R₁ : ℕ) : ℝ) + 1)) ≤ η / 4 * s) :
    False := by
  have hs0 : 0 < s := by linarith only [hs]
  have hgrowth := clean_signed_growth_log_bound st hd hP_den h0R hVR_Y hlo hhi hmove
    (mul_pos hγ0 hs0) hb_cap
  have hbound_n (n : ℕ) (hn : n ≤ 3 * hm_h) :
      Real.log ((n • A).card : ℝ) ≤ (Real.sqrt 2 * Real.log 5 + η) * s := by
    have hgn := hgrowth n
    have ht_n : ((4 * n + 6 * st.V.card : ℕ) : ℝ) ≤ K_t * s := by
      have hcardn_le : 4 * n + 6 * st.V.card ≤ 4 * (3 * hm_h) + 6 * st.V.card := by omega
      exact (Nat.cast_le.mpr hcardn_le).trans ht_le
    have hent_le : (γ * s) * (1 + Real.log (1 + ((4 * n + 6 * st.V.card :
      ℕ) : ℝ) / (γ * s))) ≤
        η / 4 * s := by
      have hdiv : ((4 * n + 6 * st.V.card : ℕ) : ℝ) / (γ * s) ≤ K_t / γ := by
        rw [div_le_div_iff₀ (mul_pos hγ0 hs0) hγ0]
        nlinarith only [ht_n, hγ0]
      have hlog_le : Real.log (1 + ((4 * n + 6 * st.V.card : ℕ) : ℝ) / (γ * s)) ≤
          Real.log (1 + K_t / γ) :=
        Real.log_le_log (by positivity) (by linarith only [hdiv])
      calc (γ * s) * (1 + Real.log (1 + ((4 * n + 6 * st.V.card : ℕ) : ℝ) / (γ * s)))
          ≤ (γ * s) * (1 + Real.log (1 + K_t / γ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hlog_le]) (mul_pos hγ0 hs0).le
        _ = (γ * (1 + Real.log (1 + K_t / γ))) * s := by ring
        _ ≤ η / 4 * s := mul_le_mul_of_nonneg_right hγ_ent hs0.le
    have herr := herr_bound n hn
    linarith only [hgn, hsum_le, hent_le, herr]
  -- Check Hankel smallness `(2 * hm_h + 1) * (hm_h • A).card < 4 ^ hm_h`.
  have hsmall : (2 * hm_h + 1) * (hm_h • A).card < 4 ^ hm_h := by
    have hAne_m : (hm_h • A).Nonempty := by
      obtain ⟨a, ha⟩ := hA
      exact ⟨hm_h • a, nsmul_mem_nsmul ha⟩
    have hpos1 : (0 : ℝ) < ((2 * hm_h + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((hm_h • A).card : ℝ) := by exact_mod_cast card_pos.mpr hAne_m
    have hlog_lhs : Real.log (((2 * hm_h + 1) * (hm_h • A).card : ℕ) : ℝ) <
        Real.log ((4 ^ hm_h : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul hpos1.ne' hpos2.ne', Nat.cast_pow, Real.log_pow,
        Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast at hlog_mh ⊢
      have hsize := hbound_n hm_h (by omega)
      have hgap := sqrt2_log5_add_half_lt_six_log2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogs_le : 6 * Real.log 2 * s ≤ (hm_h : ℝ) * (2 * Real.log 2) := by
        nlinarith only [hm_ge, hlog2_pos]
      have hgap_s : (Real.sqrt 2 * Real.log 5 + 1 / 2) * s < 6 * Real.log 2 * s :=
        mul_lt_mul_of_pos_right hgap hs0
      have hη_s : η * s ≤ (1 / 4) * s := mul_le_mul_of_nonneg_right hη_le hs0.le
      linarith only [hsize, hlog_mh, hgap_s, hlogs_le, hη_s, hs0]
    have hlt_r : (((2 * hm_h + 1) * (hm_h • A).card : ℕ) : ℝ) < ((4 ^ hm_h : ℕ) : ℝ) := by
      by_contra hge
      push Not at hge
      have := Real.log_le_log (by positivity) hge
      linarith only [this, hlog_lhs]
    exact_mod_cast hlt_r
  -- Apply Hankel lemma (`minFac_le_three_nsmul_of_uniform_three`) and compare at `n = 3 * hm_h`.
  have hP_le_3m : (Nat.card G).minFac ≤ ((3 * hm_h) • A).card :=
    minFac_le_three_nsmul_of_uniform_three hA hU32 hm_pos hsmall
  have hP_pos : (0 : ℝ) < ((Nat.card G).minFac :
    ℝ) := by exact_mod_cast Nat.minFac_pos (Nat.card G)
  have hlogP_le : Real.log ((Nat.card G).minFac : ℝ) ≤ Real.log (((3 *
    hm_h) • A).card : ℝ) :=
    Real.log_le_log hP_pos (by exact_mod_cast hP_le_3m)
  have h3m := hbound_n (3 * hm_h) le_rfl
  nlinarith only [hP_lb, hlogP_le, h3m, hη0, hs0]

end

end TripleSums
