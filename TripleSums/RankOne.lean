/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.ContractionParameters

/-!
We prove the contraction lemma for the initial cover by reducing the number of representatives
outside the sum of two letters and the error ball. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Filter Finset Real
open scoped Pointwise BigOperators

section MainTheorems

/-- Eliminating the rank-one remainder with an explicit bound on the new error set: works for
all `s = √|A| ≥ S₀` with `s ≤ log P`, compresses `R'` to `R'.card ≤ A.card`, and adds an
alphabet `V_add` of size at most `s * exp(20.5 * s₀)`. -/
theorem contract_rank_one :
    ∃ S₀ : ℝ, 4 ≤ S₀ ∧
      ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H],
        1 < Nat.card H →
        ∀ (A : Finset H), A.Nonempty → Uniform A 3 2 →
          let s : ℝ := Real.sqrt (A.card : ℝ)
          let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
          S₀ ≤ s →
          s ≤ Real.log ((Nat.card H).minFac : ℝ) →
          ∀ (R V F : Finset H) (r : ℕ),
            1 ≤ r →
            0 ∈ V →
            A ⊆ R + ballOn F r →
            (V.card : ℝ) ≤ s * Real.exp (25 * s0) →
            (F.card : ℝ) ≤ s * Real.exp (-15 * s0) →
            Real.log (r : ℝ) ≤ Real.exp (3.5 * s0) →
            s ^ (1.0005 : ℝ) < ((R \ (V + V + ballOn F r)).card : ℝ) →
            ∃ (R' V_add F' : Finset H) (r' : ℕ),
              1 ≤ r' ∧
              F ⊆ F' ∧
              r ≤ r' ∧
              R'.card ≤ A.card ∧
              A ⊆ R' + ballOn F' r' ∧
              (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
              ((F' \ F).card : ℝ) ≤ s * Real.exp (-17 * s0) ∧
              Real.log (r' : ℝ) ≤ Real.log (r : ℝ) + Real.exp (3 * s0) ∧
              ((R' \ ((V ∪ V_add) + (V ∪ V_add) + ballOn F' r')).card : ℝ) ≤
                (1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)) *
                  ((R \ (V + V + ballOn F r)).card : ℝ) := by
  obtain ⟨c_abs, S₁, hcabs_pos, hS₁_2, hR1⟩ := eliminate_small_remainder
  obtain ⟨C_2, S₂, hC2_1, hS₂_2, hR2⟩ := large_remainder_alternative
  let L_thr : ℝ := max (max ((10 : ℝ) ^ (25 : ℕ)) (100 * C_2 + 1 / c_abs + 1000))
    (max (Real.log S₁) (Real.log S₂))
  let S₀ : ℝ := Real.exp L_thr
  refine ⟨S₀, by
    have hconst_leBound : (4 : ℝ) ≤ L_thr :=
      (by norm_num : (4 : ℝ) ≤
        (10 : ℝ) ^ (25 : ℕ)).trans ((le_max_left _ _).trans (le_max_left _ _))
    have := Real.add_one_le_exp L_thr; dsimp only [S₀]; linarith, ?_⟩
  intro H _ _ _ _ A hA hunif s s0 hs hs_logP R V F r hr h0V hcov hV_le hF_le hlr hRS0_gt
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hlogs : L_thr ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hlogs)
  have hlogs_C2 : 100 * C_2 + 1 / c_abs + 1000 ≤ Real.log s :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlogs)
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs1 : 1 < s := by
    have := Real.exp_lt_exp.mpr hlogs_pos; rwa [Real.exp_zero, Real.exp_log hs0] at this
  have hs_1 : S₁ ≤ s := (Real.log_le_log_iff (by linarith) hs0).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hlogs))
  have hs_2 : S₂ ≤ s := (Real.log_le_log_iff (by linarith) hs0).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hlogs))
  have hs0_ge : (10 ^ 15 : ℝ) ≤ s0 := by
    have hpow_le : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s0 :=
      Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 ^ 15 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le, hpow_eq]
  have hs_sq : (A.card : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have h34_win : (3 / 4 : ℝ) ≤ 1 - 1 / (10 ^ 7 * (Real.log s) ^ 4) := by
    have hconst_le'' : (4 : ℝ) ≤ 10 ^ 7 * (Real.log s) ^ 4 := by
      have : (1 : ℝ) ≤ (Real.log s) ^ 4 := one_le_pow₀ (by norm_num at hlogs25; linarith)
      linarith only [this]
    have hdiv : 1 / (10 ^ 7 * (Real.log s) ^ 4) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hlogs_pos 4)) (by norm_num)]
      linarith only [hconst_le'']
    linarith only [hdiv]
  let R_S0 := R \ (V + V + ballOn F r)
  -- Compress `R` to `R₀ ⊆ R` with `R₀.card ≤ A.card`.
  obtain ⟨R₀, hR₀R, hR₀A, hcov₀⟩ := compress_rep_set hcov
  let R_S1 := R₀ \ (V + V + ballOn F r)
  have hRS1_sub0 : R_S1 ⊆ R_S0 := Finset.sdiff_subset_sdiff hR₀R Subset.rfl
  by_cases hdrop0 : (R_S1.card : ℝ) ≤ (3 / 4 : ℝ) * (R_S0.card : ℝ)
  · refine ⟨R₀, ∅, F, r, hr, Subset.rfl, le_rfl, hR₀A, hcov₀,
      by rw [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg hs0.le (Real.exp_pos _).le,
      by rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
         exact mul_nonneg hs0.le (Real.exp_pos _).le,
      by linarith only [Real.exp_pos (3 * s0)], ?_⟩
    rw [Finset.union_empty]
    exact hdrop0.trans (mul_le_mul_of_nonneg_right h34_win (Nat.cast_nonneg _))
  push Not at hdrop0
  -- Partition `A` according to whether a chosen representative in `R₀` lies in `R_S1` or `R_out`.
  have hex_rep : ∀ a : ↥A, ∃ t ∈ R₀, a.val - t ∈ ballOn F r := fun a => by
    obtain ⟨t, ht, e, he, hsum⟩ := Finset.mem_add.mp (hcov₀ a.prop)
    exact ⟨t, ht, by rwa [show a.val - t = e by rw [← hsum]; abel]⟩
  choose rep₀ hrep₀R hrep₀B using hex_rep
  let A_S : Finset H := A.filter fun a => if h : a ∈ A then rep₀ ⟨a, h⟩ ∈ R_S1 else False
  let R_out : Finset H := R₀ \ R_S1
  have hRout_cov : ∀ x ∈ R_out, x ∈ V + V + ballOn F r := fun x hx => by
    obtain ⟨hx0, hxn⟩ := Finset.mem_sdiff.mp hx
    by_contra hnot; exact hxn (Finset.mem_sdiff.mpr ⟨hx0, hnot⟩)
  have hcov_AS : A_S ⊆ R_S1 + ballOn F r := fun a ha => by
    obtain ⟨haA, hrep⟩ := Finset.mem_filter.mp ha
    simp only [haA, ↓reduceDIte] at hrep
    exact Finset.mem_add.mpr ⟨rep₀ ⟨a, haA⟩, hrep, a - rep₀ ⟨a, haA⟩,
      hrep₀B ⟨a, haA⟩, by abel⟩
  -- Packing-halt loop on `R_S1`.
  let M_mark : ℕ := Nat.floor (s * Real.exp (-19.1 * s0))
  let M_rad : ℕ := Nat.ceil (Real.exp ((Real.log s) ^ 2))
  let θ_stop : ℝ := Real.exp (-2 * s0) / 2
  let T_max : ℕ := Nat.ceil (Real.exp (2.05 * s0))
  obtain ⟨hlogs_le_exp01, hMmark_ge, hMmark_le, hTM_le, hMrad1, hMrad200, hMrad_ge, hTlogM,
    hpow_half⟩ := rank_one_packing_bounds hs0 hlogs25
  change (Real.log s) ^ 2 ≤ Real.exp (0.1 * s0) at hlogs_le_exp01
  change (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (M_mark : ℝ) at hMmark_ge
  change (M_mark : ℝ) ≤ s * Real.exp (-19.1 * s0) at hMmark_le
  change ((T_max * M_mark : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (s * Real.exp (-17 * s0)) at hTM_le
  change 1 ≤ M_rad at hMrad1
  change 200 ≤ M_rad at hMrad200
  change Real.exp ((Real.log s) ^ 2) ≤ (M_rad : ℝ) at hMrad_ge
  change (T_max : ℝ) * Real.log ((2 * M_rad + 1 : ℕ) : ℝ) ≤
    (1 / 4 : ℝ) * Real.exp (3 * s0) at hTlogM
  change (1 - θ_stop / 2) ^ T_max ≤ 1 / 2 at hpow_half
  have hθ1 : θ_stop ≤ 1 := by
    have : Real.exp (-2 * s0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs0_ge])
    dsimp only [θ_stop]; linarith only [this]
  obtain ⟨R_S2, F_2, r_2, hRS2_sub1, hFF2, hrr2, hcov_AS2, hF2diff, hr2le, hstate⟩ :=
    packing_halt_loop A_S R_S1 F r M_mark M_rad θ_stop hMrad1 hθ1 hcov_AS T_max
  have hF2diff_R : ((F_2 \ F).card : ℝ) ≤ (1 / 2 : ℝ) * (s * Real.exp (-17 * s0)) :=
    (by exact_mod_cast hF2diff : ((F_2 \ F).card : ℝ) ≤
      ((T_max * M_mark : ℕ) : ℝ)).trans hTM_le
  have hlog_r2 : Real.log (r_2 : ℝ) ≤ Real.log (r : ℝ) + (1 / 4 : ℝ) * Real.exp (3 * s0) :=
      by
    have hr_le : (r_2 : ℝ) ≤ ((2 * M_rad + 1 : ℕ) : ℝ) ^ T_max * (r : ℝ) := by
        exact_mod_cast hr2le
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hr_le
    rw [Real.log_mul (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) T_max).ne'
      (Nat.cast_pos.mpr (by omega)).ne', Real.log_pow] at hlog
    linarith only [hlog, hTlogM]
  -- Helper for early exit when `uncovered` has dropped below `(3/4) * |R_S0|`.
  have hEarly : ∀ (reps : Finset H) (radius : ℕ), r_2 ≤ radius →
      A ⊆ reps + ballOn F_2 radius →
      ((reps \ (V + V + ballOn F_2 radius)).card : ℝ) ≤
        (3 / 4 : ℝ) * (R_S0.card : ℝ) →
      Real.log (radius : ℝ) ≤ Real.log (r : ℝ) + Real.exp (3 * s0) →
      ∃ (R' V_add F' : Finset H) (r' : ℕ),
        1 ≤ r' ∧ F ⊆ F' ∧ r ≤ r' ∧ R'.card ≤ A.card ∧
          A ⊆ R' + ballOn F' r' ∧
        (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
        ((F' \ F).card : ℝ) ≤ s * Real.exp (-17 * s0) ∧
        Real.log (r' : ℝ) ≤ Real.log (r : ℝ) + Real.exp (3 * s0) ∧
        ((R' \ ((V ∪ V_add) + (V ∪ V_add) + ballOn F' r')).card : ℝ) ≤
          (1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S0.card : ℝ) := by
    intro reps radius hr2c hcov_c hdrop hlr_c
    obtain ⟨R', hR'c, hR'A, hcov'⟩ := compress_rep_set hcov_c
    refine ⟨R', ∅, F_2, radius, by omega, hFF2, by omega, hR'A, hcov',
      by rw [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg hs0.le (Real.exp_pos _).le,
      by linarith only [hF2diff_R, mul_nonneg hs0.le (Real.exp_pos (-17 * s0)).le], hlr_c, ?_⟩
    have hsub : R' \ ((V ∪ ∅) + (V ∪ ∅) + ballOn F_2 radius) ⊆
        reps \ (V + V + ballOn F_2 radius) := by
      rw [Finset.union_empty]; exact Finset.sdiff_subset_sdiff hR'c Subset.rfl
    exact ((by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hdrop).trans
      (mul_le_mul_of_nonneg_right h34_win (Nat.cast_nonneg _))
  -- Check if `R_S2` already shrank below `(3/4) * |R_S0|` (which also handles the non-halted
  -- branch).
  by_cases hdrop2 : (R_S2.card : ℝ) ≤ (3 / 4 : ℝ) * (R_S0.card : ℝ)
  · refine hEarly (R_out ∪ R_S2) r_2 le_rfl (fun a ha => ?_) ?_
      (by linarith only [hlog_r2, Real.exp_pos (3 * s0)])
    · by_cases haS : a ∈ A_S
      · obtain ⟨t, ht, e, he, hsum⟩ := Finset.mem_add.mp (hcov_AS2 haS)
        exact Finset.mem_add.mpr ⟨t, Finset.mem_union_right _ ht, e, he, hsum⟩
      · have hnot : rep₀ ⟨a, ha⟩ ∉ R_S1 := fun h =>
          haS (Finset.mem_filter.mpr ⟨ha, by simp [ha, h]⟩)
        exact Finset.mem_add.mpr ⟨rep₀ ⟨a, ha⟩, Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hrep₀R ⟨a, ha⟩, hnot⟩), a - rep₀ ⟨a, ha⟩,
          ballOn_mono hFF2 hrr2 (hrep₀B ⟨a, ha⟩), by abel⟩
    · have hsub : (R_out ∪ R_S2) \ (V + V + ballOn F_2 r_2) ⊆ R_S2 := fun x hx => by
        obtain ⟨hxU, hxn⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp hxU with hO | hpow_eq
        · exfalso; apply hxn
          obtain ⟨vv, hvv, e, he, hsum⟩ := Finset.mem_add.mp (hRout_cov x hO)
          exact Finset.mem_add.mpr ⟨vv, hvv, e, ballOn_mono hFF2 hrr2 he, hsum⟩
        · exact hpow_eq
      exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hdrop2
  push Not at hdrop2
  -- Therefore `PackingHalted R_S2 F_2 r_2 M_mark M_rad θ_stop` must hold.
  have hPack2 : PackingHalted R_S2 F_2 r_2 M_mark M_rad θ_stop := by
    rcases hstate with hok | hsh
    · exact hok
    · exfalso
      have hRS1_le0 : (R_S1.card : ℝ) ≤ (R_S0.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hRS1_sub0
      have hle : (R_S2.card : ℝ) ≤ (1 / 2 : ℝ) * (R_S0.card : ℝ) :=
        hsh.trans (mul_le_mul hpow_half hRS1_le0 (Nat.cast_nonneg _) (by norm_num))
      linarith only [hle, hdrop2, Nat.cast_nonneg (α := ℝ) R_S0.card]
  -- Occupied filter + `(2 * r_S)`-separation of `R_out_occ`.
  let r_S : ℕ := 3 * r_2
  let r_cov : ℕ := 7 * r_2
  let r_cl : ℕ := 24 * r_cov
  let R_out_occ := R_out.filter fun t => ∃ a ∈ A, a - t ∈ ballOn F_2 r_2
  obtain ⟨R_out_sep, hRout_sep_sub, hRout_sep, hRout_sep_cov⟩ :=
    maximal_sep_subset R_out_occ F_2 (2 * r_S)
  let R_S_occ := R_S2.filter fun t => ∃ a ∈ A, a - t ∈ ballOn F_2 r_2
  let R_clean := R_out_sep ∪ R_S_occ
  have hcov_clean : A ⊆ R_clean + ballOn F_2 r_cov := fun a ha => by
    by_cases haS : a ∈ A_S
    · obtain ⟨t, ht2, e, he, hsum⟩ := Finset.mem_add.mp (hcov_AS2 haS)
      have hdiff : a - t ∈ ballOn F_2 r_2 := by rwa [show a - t = e by rw [← hsum]; abel]
      have ht_occ : t ∈ R_S_occ := Finset.mem_filter.mpr ⟨ht2, a, ha, hdiff⟩
      exact Finset.mem_add.mpr ⟨t, Finset.mem_union_right _ ht_occ, a - t,
        ballOn_mono Subset.rfl (by dsimp only [r_cov]; omega) hdiff, by abel⟩
    · have hnot : rep₀ ⟨a, ha⟩ ∉ R_S1 := fun h =>
        haS (Finset.mem_filter.mpr ⟨ha, by simp [ha, h]⟩)
      have hr_out : rep₀ ⟨a, ha⟩ ∈ R_out :=
          Finset.mem_sdiff.mpr ⟨hrep₀R ⟨a, ha⟩, hnot⟩
      have ha_diff : a - rep₀ ⟨a, ha⟩ ∈ ballOn F_2 r_2 :=
        ballOn_mono hFF2 hrr2 (hrep₀B ⟨a, ha⟩)
      have hr_occ : rep₀ ⟨a, ha⟩ ∈ R_out_occ :=
          Finset.mem_filter.mpr ⟨hr_out, a, ha, ha_diff⟩
      obtain ⟨t, ht_sep, ht_diff⟩ := hRout_sep_cov (rep₀ ⟨a, ha⟩) hr_occ
      have htot := add_mem_ballOn ha_diff ht_diff
      rw [show a - rep₀ ⟨a, ha⟩ + (rep₀ ⟨a, ha⟩ - t) = a - t by abel,
        show r_2 + 2 * r_S = r_cov by dsimp only [r_S, r_cov]; omega] at htot
      exact Finset.mem_add.mpr ⟨t, Finset.mem_union_left _ ht_sep, a - t, htot, by abel⟩
  have hlog_rcov : Real.log (r_cov : ℝ) ≤
      Real.log (r : ℝ) + (1 / 2 : ℝ) * Real.exp (3 * s0) := by
    have hlog7 : Real.log 7 ≤ (1 / 4 : ℝ) * Real.exp (3 * s0) := by
      have hlog_le : Real.log 7 ≤ 6 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7); linarith only [this]
      have hadd := Real.add_one_le_exp (3 * s0)
      linarith only [hlog_le, hadd, hs0_ge]
    have heq : (r_cov : ℝ) = 7 * (r_2 : ℝ) := by dsimp only [r_cov]; push_cast; ring
    rw [heq, Real.log_mul (by norm_num) (Nat.cast_pos.mpr (by omega)).ne']
    linarith only [hlog_r2, hlog7]
  by_cases hdrop_occ : R_S_occ.card * 2 < R_S2.card
  · refine hEarly R_clean r_cov (by dsimp only [r_cov]; omega) hcov_clean ?_
      (by linarith only [hlog_rcov, Real.exp_pos (3 * s0)])
    have hsub : R_clean \ (V + V + ballOn F_2 r_cov) ⊆ R_S_occ := fun x hx => by
      obtain ⟨hxU, hxn⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp hxU with hO | hS
      · exfalso; apply hxn
        obtain ⟨vv, hvv, e, he, hsum⟩ :=
          Finset.mem_add.mp (hRout_cov x (Finset.mem_filter.mp (hRout_sep_sub hO)).1)
        exact Finset.mem_add.mpr ⟨vv, hvv, e,
          ballOn_mono hFF2 (by dsimp only [r_cov]; omega) he, hsum⟩
      · exact hS
    have hle1 : (R_S_occ.card : ℝ) ≤ (1 / 2 : ℝ) * (R_S0.card : ℝ) := by
      have hcardR_le : (R_S_occ.card : ℝ) * 2 ≤ (R_S2.card : ℝ) := by
        exact_mod_cast hdrop_occ.le
      have hcardR_le' : (R_S2.card : ℝ) ≤ (R_S0.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (hRS2_sub1.trans hRS1_sub0)
      linarith only [hcardR_le, hcardR_le']
    exact ((by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hle1).trans
      (by linarith only [Nat.cast_nonneg (α := ℝ) R_S0.card])
  push Not at hdrop_occ
  have hPack_occ : PackingHalted R_S_occ F_2 r_2 M_mark M_rad (2 * θ_stop) :=
    packingHalted_subset_two (by positivity) (Finset.filter_subset _ _)
      (by omega) hPack2
  have hocc_clean : ∀ t ∈ R_clean, ∃ a ∈ A, a - t ∈ ballOn F_2 r_cov := fun t ht => by
    rcases Finset.mem_union.mp ht with hO | hS
    · obtain ⟨a, haA, haB⟩ := (Finset.mem_filter.mp (hRout_sep_sub hO)).2
      exact ⟨a, haA, ballOn_mono Subset.rfl (by dsimp only [r_cov]; omega) haB⟩
    · obtain ⟨a, haA, haB⟩ := (Finset.mem_filter.mp hS).2
      exact ⟨a, haA, ballOn_mono Subset.rfl (by dsimp only [r_cov]; omega) haB⟩
  -- Build cluster partition `cl` on `Bag3 R_clean` via `cluster_partition_of_cover`.
  have hF2_tot : (F_2.card : ℝ) ≤ 2 * s * Real.exp (-15 * s0) := by
    have hcardF_eq : (F_2.card : ℝ) = (F.card : ℝ) + ((F_2 \ F).card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hFF2] : F_2.card = F.card + (F_2 \ F).card)
    have hexps0_le : Real.exp (-17 * s0) ≤ Real.exp (-15 * s0) :=
      Real.exp_le_exp.mpr (by linarith only [hs0_ge])
    have hm := mul_le_mul_of_nonneg_left hexps0_le hs0.le
    have heq : 2 * s * Real.exp (-15 * s0) = 2 * (s * Real.exp (-15 * s0)) := by ring
    linarith only [hcardF_eq, hF_le, hF2diff_R, hm, heq, mul_nonneg hs0.le (Real.exp_pos (-15 *
      s0)).le]
  have hlog_rcov_35 : Real.log (r_cov : ℝ) ≤ 1.5 * Real.exp (3.5 * s0) := by
    have hexps0_le' : Real.exp (3 * s0) ≤ Real.exp (3.5 * s0) :=
      Real.exp_le_exp.mpr (by linarith only [hs0_ge])
    linarith only [hlog_rcov, hlr, hexps0_le']
  have hnoBox :=
    no_closed_box_of_rank_one_bounds (by dsimp only [r_cov]; omega) hs1.le rfl hs0_ge hs_logP
    hF2_tot hlog_rcov_35 hocc_clean
  obtain ⟨cl, hcl2, hdiam⟩ := cluster_partition_of_cover hunif (fun a ha => by
    obtain ⟨t, ht, e, he, hsum⟩ := Finset.mem_add.mp (hcov_clean ha)
    exact ⟨t, ht, by rwa [show a - t = e by rw [← hsum]; abel]⟩) hnoBox
  -- Verify common bounds for both sizes of the remainder.
  have hRSocc_sub0 : R_S_occ ⊆ R_S0 :=
    (Finset.filter_subset _ _).trans (hRS2_sub1.trans hRS1_sub0)
  have hRSocc_lb : (1 / 4 : ℝ) * s ^ (1.0005 : ℝ) ≤ (R_S_occ.card : ℝ) := by
    have hcardR_le : (R_S2.card : ℝ) ≤ (R_S_occ.card : ℝ) * 2 := by exact_mod_cast hdrop_occ
    linarith only [hcardR_le, hdrop2, hRS0_gt, Real.rpow_pos_of_pos hs0 (1.0005 : ℝ)]
  have hRSocc_ne : R_S_occ.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (R_S_occ.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hs0 _)) hRSocc_lb
    exact_mod_cast this)
  have hRSocc_le : (R_S_occ.card : ℝ) ≤ s ^ (2 : ℝ) := by
    have hcardR_le : R_S_occ.card ≤ A.card :=
      (Finset.card_le_card ((Finset.filter_subset _ _).trans
        (hRS2_sub1.trans Finset.sdiff_subset))).trans hR₀A
    have hcardR_le' : (R_S_occ.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcardR_le
    rw [Real.rpow_two]; linarith only [hcardR_le', hs_sq]
  have hRclean_le : (R_clean.card : ℝ) ≤ 2 * s ^ (2 : ℝ) := by
    have hcardR_le : R_out_sep.card ≤ A.card :=
      (Finset.card_le_card (hRout_sep_sub.trans ((Finset.filter_subset _ _).trans
        Finset.sdiff_subset))).trans hR₀A
    have hcardR_le' : (R_out_sep.card : ℝ) ≤ s ^ (2 : ℝ) := by
      have : (R_out_sep.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcardR_le
      rw [Real.rpow_two]; linarith only [this, hs_sq]
    have hu : (R_clean.card : ℝ) ≤ (R_out_sep.card : ℝ) + (R_S_occ.card : ℝ) := by
      exact_mod_cast Finset.card_union_le R_out_sep R_S_occ
    linarith only [hu, hcardR_le', hRSocc_le]
  have hRclean_sdiff : R_clean \ R_S_occ ⊆ R_out_sep := fun x hx => by
    obtain ⟨hxU, hxn⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp hxU).resolve_right hxn
  have hRclean_sep : ∀ x ∈ R_clean \ R_S_occ, ∀ y ∈ R_clean \ R_S_occ,
      x - y ∈ ballOn F_2 (2 * r_S) → x = y := fun x hx y hy =>
    hRout_sep x (hRclean_sdiff hx) y (hRclean_sdiff hy)
  have hRclean_cov : ∀ x ∈ R_clean \ R_S_occ, x ∈ V + V + ballOn F_2 r_S := fun x hx => by
    obtain ⟨vv, hvv, e, he, hsum⟩ :=
      Finset.mem_add.mp (hRout_cov x (Finset.mem_filter.mp (hRout_sep_sub (hRclean_sdiff hx))).1)
    exact Finset.mem_add.mpr ⟨vv, hvv, e,
      ballOn_mono hFF2 (by dsimp only [r_S]; omega) he, hsum⟩
  have hθ2 : 2 * θ_stop ≤ Real.exp (-2 * s0) := by dsimp only [θ_stop]; linarith only []
  let contracted : Prop :=
    ∃ (R' V_add' F' : Finset H) (r' : ℕ),
      1 ≤ r' ∧ F ⊆ F' ∧ r ≤ r' ∧ R'.card ≤ A.card ∧
        A ⊆ R' + ballOn F' r' ∧
      (V_add'.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
      ((F' \ F).card : ℝ) ≤ s * Real.exp (-17 * s0) ∧
      Real.log (r' : ℝ) ≤ Real.log (r : ℝ) + Real.exp (3 * s0) ∧
      ((R' \ ((V ∪ V_add') + (V ∪ V_add') + ballOn F' r')).card : ℝ) ≤
        (1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S0.card : ℝ)
  -- Common final assembly once `(V_add, F_out, r_out)` covers `(10^7 (log s)^4)⁻¹` of `R_S_occ`.
  have hFinish : ∀ (V_add F_out : Finset H) (r_out : ℕ),
      F_2 ⊆ F_out → r_cov ≤ r_out →
      (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) →
      ((F_out \ F_2).card : ℝ) ≤ (1 / 2 : ℝ) * (s * Real.exp (-17 * s0)) →
      Real.log (r_out : ℝ) ≤ Real.log (r : ℝ) + Real.exp (3 * s0) →
      (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S_occ.card : ℝ) ≤
        ((R_S_occ ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) →
      contracted := by
    intro V_add F_out r_out hF2o hrco hVadd hFo_diff hlr_o hcov_o
    have hcovA : A ⊆ R_clean + ballOn F_out r_out := fun a ha => by
      obtain ⟨t, ht, e, he, hsum⟩ := Finset.mem_add.mp (hcov_clean ha)
      exact Finset.mem_add.mpr ⟨t, ht, e, ballOn_mono hF2o hrco he, hsum⟩
    obtain ⟨R', hR'c, hR'A, hcov'⟩ := compress_rep_set hcovA
    have hFtot : ((F_out \ F).card : ℝ) ≤ s * Real.exp (-17 * s0) := by
      have hsub : F_out \ F ⊆ (F_out \ F_2) ∪ (F_2 \ F) := fun x hx => by
        obtain ⟨ho, hF⟩ := Finset.mem_sdiff.mp hx
        by_cases hpow_eq : x ∈ F_2
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpow_eq, hF⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ho, hpow_eq⟩)
      have hcardF_le' : ((F_out \ F).card : ℝ) ≤ ((F_out \ F_2).card :
        ℝ) + ((F_2 \ F).card : ℝ) :=
          by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith only [hcardF_le', hFo_diff, hF2diff_R]
    refine ⟨R', V_add, F_out, r_out, by dsimp only [r_cov] at hrco; omega, hFF2.trans hF2o,
      by dsimp only [r_cov] at hrco; omega, hR'A, hcov', hVadd, hFtot, hlr_o, ?_⟩
    let Cov := (V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out
    have hsub : R' \ Cov ⊆ R_S_occ \ Cov := fun x hx => by
      obtain ⟨hx', hxn⟩ := Finset.mem_sdiff.mp hx
      have hxC := hR'c hx'
      by_cases hxS : x ∈ R_S_occ
      · exact Finset.mem_sdiff.mpr ⟨hxS, hxn⟩
      · exfalso; apply hxn
        obtain ⟨vv, hvv, e, he, hsum⟩ :=
          Finset.mem_add.mp (hRclean_cov x (Finset.mem_sdiff.mpr ⟨hxC, hxS⟩))
        exact Finset.mem_add.mpr ⟨vv, Finset.add_subset_add Finset.subset_union_left
          Finset.subset_union_left hvv, e,
          ballOn_mono hF2o (by dsimp only [r_S, r_cov] at *; omega) he, hsum⟩
    have hsplit : ((R_S_occ \ Cov).card : ℝ) + ((R_S_occ ∩ Cov).card : ℝ) =
        (R_S_occ.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_inter R_S_occ Cov
    have hRSocc_le0 : (R_S_occ.card : ℝ) ≤ (R_S0.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hRSocc_sub0
    have hq_nn : 0 ≤ 1 - 1 / (10 ^ 7 * (Real.log s) ^ 4) := by linarith only [h34_win]
    have hle : ((R_S_occ \ Cov).card : ℝ) ≤
        (1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S_occ.card : ℝ) := by
      linarith only [hsplit, hcov_o,
        show (1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S_occ.card : ℝ) =
          (R_S_occ.card : ℝ) - (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S_occ.card : ℝ) by ring]
    exact ((by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hle).trans
      (mul_le_mul_of_nonneg_left hRSocc_le0 hq_nn)
  have smallContraction (hsmallRest : (R_S_occ.card : ℝ) ≤
      s ^ (2 : ℝ) * Real.exp (-1000 * s0)) : contracted := by
    have hrad1 : r_cl + 4 ≤ M_rad * r_2 := by
      have hmul : 200 * r_2 ≤ M_rad * r_2 := Nat.mul_le_mul_right r_2 hMrad200
      dsimp only [r_cl, r_cov]; omega
    obtain ⟨S_mark, hSmark_le, hcov1⟩ :=
      hR1 hs_1 hRSocc_ne Finset.subset_union_right h0V Subset.rfl hPack_occ
        hRSocc_lb hsmallRest hV_le
        (by rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
            exact mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        hMmark_ge hrad1 hθ2 hRclean_cov cl hcl2 hdiam
    obtain ⟨k45, hk45⟩ : ∃ k : ℕ, k = 45 := ⟨45, rfl⟩
    rw [← hk45] at hcov1
    refine hFinish ∅ (F_2 ∪ S_mark) (r_cl + 3 * r_S + k45) Finset.subset_union_left
      (by dsimp only [r_cl, r_cov, r_S]; omega)
      (by rw [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg hs0.le (Real.exp_pos _).le) ?_ ?_
        ?_
    · have hsub : (F_2 ∪ S_mark) \ F_2 ⊆ S_mark := fun x hx =>
        (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2
      have hexps0_le'' : Real.exp (-19.5 * s0) ≤ (1 / 2 : ℝ) * Real.exp (-17 * s0) := by
        have h2e : (2 : ℝ) ≤ Real.exp (2.5 * s0) := by
          have := Real.add_one_le_exp (2.5 * s0); linarith only [this, hs0_ge]
        have heq : Real.exp (-17 * s0) = Real.exp (2.5 * s0) * Real.exp (-19.5 * s0) := by
          rw [← Real.exp_add]; congr 1; ring
        have hm := mul_le_mul_of_nonneg_right h2e (Real.exp_pos (-19.5 * s0)).le
        linarith only [hm, heq]
      exact ((by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hSmark_le).trans
        (by
          have hm := mul_le_mul_of_nonneg_left hexps0_le'' hs0.le
          linarith only [hm])
    · have hle : ((r_cl + 3 * r_S + k45 : ℕ) : ℝ) ≤ 250 * (r_2 : ℝ) := by
        have : r_cl + 3 * r_S + k45 ≤ 250 * r_2 := by
          rw [hk45]; dsimp only [r_cl, r_cov, r_S]; omega
        exact_mod_cast this
      have hlog250 : Real.log 250 ≤ 250 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 250); linarith only [this]
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (by rw [hk45]; omega)) hle
      rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr (by omega)).ne'] at hlog
      have h250_exp : (250 : ℝ) ≤ (3 / 4 : ℝ) * Real.exp (3 * s0) := by
        have := Real.add_one_le_exp (3 * s0); linarith only [this, hs0_ge]
      linarith only [hlog, hlog250, hlog_r2, h250_exp]
    · have hc_le : 1 / (10 ^ 7 * (Real.log s) ^ 4) ≤ c_abs := by
        have hc_le' : 1 / c_abs ≤ Real.log s := by linarith only [hlogs_C2, hC2_1]
        have hlogs_one : 1 ≤ Real.log s * c_abs := (div_le_iff₀ hcabs_pos).mp hc_le'
        have hlogs_le : Real.log s ≤ (Real.log s) ^ 4 := by
          have hls1 : (1 : ℝ) ≤ Real.log s := by norm_num at hlogs25; linarith only [hlogs25]
          calc Real.log s = (Real.log s) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log s) ^ 4 := pow_le_pow_right₀ hls1 (by decide)
        rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos hlogs_pos 4))]
        have hlogs_le' : Real.log s * c_abs ≤ (Real.log s) ^ 4 * c_abs :=
          mul_le_mul_of_nonneg_right hlogs_le hcabs_pos.le
        have hc_eq : c_abs * (10 ^ 7 * (Real.log s) ^ 4) = 10 ^ 7 * ((Real.log s) ^ 4 * c_abs) := by
          ring
        linarith only [hlogs_one, hlogs_le', hc_eq]
      rw [Finset.union_empty]
      exact (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)).trans hcov1
  have largeContraction (hsmallRest : ¬ (R_S_occ.card : ℝ) ≤
      s ^ (2 : ℝ) * Real.exp (-1000 * s0)) : contracted := by
    push Not at hsmallRest
    have hRSocc_ge : s ^ (2 : ℝ) * Real.exp (-1002 * s0) ≤ (R_S_occ.card : ℝ) := by
      have he : Real.exp (-1002 * s0) ≤ Real.exp (-1000 * s0) :=
        Real.exp_le_exp.mpr (by linarith only [hs0_ge])
      exact (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hs0.le _)).trans hsmallRest.le
    have hF2_s2 : (F_2.card : ℝ) ≤ (1 / 8 : ℝ) * s ^ (2 : ℝ) := by
      have hexps0_le'' : 2 * Real.exp (-15 * s0) ≤ (1 / 8 : ℝ) * s := by
        have hconst_le : (16 : ℝ) ≤ s := by
          have h := Real.add_one_le_exp (Real.log s); rw [Real.exp_log hs0] at h
          linarith only [h, hlogs25]
        have he1 : Real.exp (-15 * s0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs0_ge])
        linarith only [hconst_le, he1]
      rw [Real.rpow_two, sq]
      have hm := mul_le_mul_of_nonneg_left hexps0_le'' hs0.le
      linarith only [hF2_tot, hm]
    have hMrad_rcl : Real.exp ((Real.log s) ^ 2 / 3) * (r_cl : ℝ) ≤
        ((M_rad * r_2 : ℕ) : ℝ) := by
      have hconst_le' : (168 : ℝ) ≤ Real.exp (2 * (Real.log s) ^ 2 / 3) := by
        have := Real.add_one_le_exp (2 * (Real.log s) ^ 2 / 3)
        have hls1 : (1 : ℝ) ≤ Real.log s := by norm_num at hlogs25; linarith only [hlogs25]
        have hsq : Real.log s ≤ (Real.log s) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right hlogs_pos.le hls1
        linarith only [this, hsq, hlogs25]
      have hrcl_eq : (r_cl : ℝ) = 168 * (r_2 : ℝ) := by
          dsimp only [r_cl, r_cov]; push_cast; ring
      rw [hrcl_eq, Nat.cast_mul]
      calc Real.exp ((Real.log s) ^ 2 / 3) * (168 * (r_2 : ℝ))
          = (Real.exp ((Real.log s) ^ 2 / 3) * 168) * (r_2 : ℝ) := by ring
        _ ≤ (Real.exp ((Real.log s) ^ 2 / 3) * Real.exp (2 * (Real.log s) ^ 2 / 3)) *
            (r_2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst_le' (Real.exp_pos _).le)
              (Nat.cast_nonneg _)
        _ = Real.exp ((Real.log s) ^ 2) * (r_2 : ℝ) := by rw [← Real.exp_add]; congr 2; ring
        _ ≤ (M_rad : ℝ) * (r_2 : ℝ) := mul_le_mul_of_nonneg_right hMrad_ge (Nat.cast_nonneg _)
    obtain ⟨V_add, F_out, r_out, hF2o, hrclo, hVadd_le, hFo_diff, hro_ub, hcov2⟩ :=
      hR2 hs_2 hRSocc_ne Finset.subset_union_right h0V Subset.rfl (by omega)
        (by dsimp only [r_S]; omega) (by dsimp only [r_S, r_cl, r_cov]; omega) hPack_occ
        hRclean_le hRSocc_ge hRSocc_le hV_le hF2_s2
        (by rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
            exact mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        hMmark_ge hMrad_rcl hθ2 hRclean_sep hRclean_cov cl hcl2 hdiam
    refine hFinish V_add F_out r_out hF2o (by dsimp only [r_cl] at hrclo; omega) hVadd_le ?_ ?_
      hcov2
    · have hexps0_le'' : Real.exp (-19.1 * s0) ≤ (1 / 2 : ℝ) * Real.exp (-17 * s0) := by
        have h2e : (2 : ℝ) ≤ Real.exp (2.1 * s0) := by
          have := Real.add_one_le_exp (2.1 * s0); linarith only [this, hs0_ge]
        have heq : Real.exp (-17 * s0) = Real.exp (2.1 * s0) * Real.exp (-19.1 * s0) := by
          rw [← Real.exp_add]; congr 1; ring
        have hm := mul_le_mul_of_nonneg_right h2e (Real.exp_pos (-19.1 * s0)).le
        linarith only [hm, heq]
      have hcardF_le : ((F_out \ F_2).card : ℝ) ≤ s * Real.exp (-19.1 * s0) :=
        hFo_diff.trans (by linarith only [hMmark_le, Nat.cast_nonneg (α := ℝ) M_mark])
      have hm := mul_le_mul_of_nonneg_left hexps0_le'' hs0.le
      linarith only [hcardF_le, hm]
    · have hrcl_eq : (r_cl : ℝ) = 168 * (r_2 : ℝ) := by
        dsimp only [r_cl, r_cov]; push_cast; ring
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (by dsimp only [r_cl, r_cov] at hrclo; omega))
        hro_ub
      rw [Real.log_mul (Real.rpow_pos_of_pos hs0 _).ne'
        (Nat.cast_pos.mpr (by dsimp only [r_cl, r_cov]; omega)).ne',
        Real.log_rpow hs0, hrcl_eq,
        Real.log_mul (by norm_num) (Nat.cast_pos.mpr (by omega)).ne'] at hlog
      have hlog168 : Real.log 168 ≤ 168 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 168); linarith only [this]
      have hC2_log : C_2 * Real.log s + 168 ≤ (3 / 4 : ℝ) * Real.exp (3 * s0) := by
        have hC2_le : C_2 ≤ Real.log s := by
          have : 0 ≤ 1 / c_abs := div_nonneg zero_le_one hcabs_pos.le
          linarith only [hlogs_C2, this, hC2_1]
        have hsq : C_2 * Real.log s ≤ (Real.log s) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hC2_le hlogs_pos.le
        have hlogs_le : (Real.log s) ^ 2 ≤ Real.exp (0.1 * s0) := hlogs_le_exp01
        have hconst_leUpper : (168 : ℝ) ≤ (1 / 4 : ℝ) * Real.exp (3 * s0) := by
          have := Real.add_one_le_exp (3 * s0); linarith only [this, hs0_ge]
        have hexps0_le'' : Real.exp (0.1 * s0) ≤ (1 / 2 : ℝ) * Real.exp (3 * s0) := by
          have h2e : (2 : ℝ) ≤ Real.exp (2.9 * s0) := by
            have := Real.add_one_le_exp (2.9 * s0); linarith only [this, hs0_ge]
          have heq : Real.exp (3 * s0) = Real.exp (2.9 * s0) * Real.exp (0.1 * s0) := by
            rw [← Real.exp_add]; congr 1; ring
          have hm := mul_le_mul_of_nonneg_right h2e (Real.exp_pos (0.1 * s0)).le
          linarith only [hm, heq]
        linarith only [hsq, hlogs_le, hconst_leUpper, hexps0_le'']
      linarith only [hlog, hlog168, hlog_r2, hC2_log]
  exact Classical.byCases smallContraction largeContraction

/-- Contraction of the uncovered set under the rank-one hypotheses. -/
theorem rank_one_contraction :
    ∀ᶠ P : ℕ in atTop, ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H],
      1 < Nat.card H → P = (Nat.card H).minFac →
      ∀ A : Finset H, A.Nonempty → Uniform A 3 2 →
        (A.card : ℝ) ≤ (Real.log P / Real.log 5) ^ 2 →
        let s : ℝ := Real.sqrt A.card
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        ∀ (R V F : Finset H) (r : ℕ),
          1 ≤ r →
          0 ∈ V →
          A ⊆ R + ballOn F r →
          (V.card : ℝ) ≤ s * Real.exp (25 * s0) →
          (F.card : ℝ) ≤ s * Real.exp (-15 * s0) →
          Real.log (r : ℝ) ≤ Real.exp (3.5 * s0) →
          s ^ (1.0005 : ℝ) < ((R \ (V + V + ballOn F r)).card : ℝ) →
          ∃ (R' V_add F' : Finset H) (r' : ℕ),
            1 ≤ r' ∧
            F ⊆ F' ∧
            r ≤ r' ∧
            A ⊆ R' + ballOn F' r' ∧
            (V_add.card : ℝ) ≤ s * Real.exp (23.5 * s0) ∧
            ((F' \ F).card : ℝ) ≤ s * Real.exp (-17 * s0) ∧
            Real.log (r' : ℝ) ≤ Real.log (r : ℝ) + Real.exp (3 * s0) ∧
            ((R' \ ((V ∪ V_add) + (V ∪ V_add) + ballOn F' r')).card : ℝ) ≤
              (1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)) *
                ((R \ (V + V + ballOn F r)).card : ℝ) := by
  obtain ⟨S₀, hS₀_4, hcontract⟩ := contract_rank_one
  let S_min : ℕ := Nat.ceil S₀ + 10
  have hcard_ev := card_atTop_of_uniform_three (S_min ^ 2 + 1)
  filter_upwards [hcard_ev, Filter.eventually_ge_atTop 100] with P hPcard hP100
  intro H _ _ _ hH1 hP A hA hunif hA_le
  dsimp only
  let s : ℝ := Real.sqrt (A.card : ℝ)
  let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  intro R V F r hr h0V hcov hV_le hF_le hlr hRS0_gt
  have hA_big : S_min ^ 2 + 1 ≤ A.card := hPcard H hH1 hP A hA hunif
  have hs_ge : S₀ ≤ s := by
    have hS₀_le : S₀ ≤ (S_min : ℝ) := by
      have := Nat.le_ceil S₀; dsimp only [S_min]; push_cast; linarith
    have hS_le : (S_min : ℝ) ≤ s := by
      dsimp only [s]; rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (show S_min ^ 2 ≤ A.card by omega)
    exact hS₀_le.trans hS_le
  have hs_pos : 0 < s := by linarith
  have hs0_nn : 0 ≤ s0 := by
    dsimp only [s0]
    exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hs_logP : s ≤ Real.log ((Nat.card H).minFac : ℝ) := by
    rw [← hP]
    have hlog5 : (1 : ℝ) ≤ Real.log 5 := by
      have hlog' := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      have hlog_eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; rfl
      have hlog := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ 5 by norm_num)
      norm_num at hlog'; linarith
    have hlogP_nn : 0 ≤ Real.log (P : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
    have hA_logP : (A.card : ℝ) ≤ (Real.log (P : ℝ)) ^ 2 :=
      hA_le.trans (pow_le_pow_left₀ (by positivity) (div_le_self hlogP_nn hlog5) 2)
    dsimp only [s]; rw [Real.sqrt_le_left hlogP_nn]; exact hA_logP
  obtain ⟨R', V_add, F', r', hr', hFF', hrr', _, hcov', hVadd, hFdiff, hlr', hrem⟩ :=
    hcontract H hH1 A hA hunif hs_ge hs_logP R V F r hr h0V hcov hV_le hF_le hlr hRS0_gt
  refine ⟨R', V_add, F', r', hr', hFF', hrr', hcov', ?_, hFdiff, hlr', hrem⟩
  exact hVadd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hs_pos.le)

end MainTheorems

end TripleSums
