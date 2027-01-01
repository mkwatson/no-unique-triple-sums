/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.IndependentPoints

/-!
We minimize rank at the linear threshold and apply the resulting estimate to three independent
inputs. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section RankMin

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Linear-threshold rank minimization with small polynomial density slack `s ^ (-η_E)` and
right-degree bound `C_deg` (generalized Corollary 4.4(2)): given any finite index set `Ω₁`
(`|Ω₁| ≤ s^{a₁}`) with value map `val : Ω₁ → G`, a dense subset `X₂ ⊆
  R₀` of a packing-halted
set `R₀` (`s^2 exp(-1002 s0) ≤ |R₀| ≤ s^2`), and an edge set `E ⊆
  Ω₁ ×ˢ X₂` of size `≥ c_E
s^{-η_E} |Ω₁| |X₂|` (`0 ≤ η_E ≤ η_cap`) whose right degrees obey `deg_E(x₂) ≤
  C_deg |E| / |X₂|`
and whose sums `val ω₁ + x₂` lie in `S + ballOn F₀ r₀` with `|S| ≤ s^{2 +
  b₀}`, there exist
`S₁` of size `≤ s^{b₀ + 10 ε_t}` and an enlarged ball `(F₁,
  r₁)` with polynomial radius growth
`r₁ ≤ s^{C_rad} r₀` covering at least `|E| / 4` pairs of `E`. -/
theorem linear_threshold_rank_min_rpow (a₁ b₀ c₂ c_E C_deg ε_t : ℝ)
    (ha₁ : 1 ≤ a₁) (hb₀_le : b₀ ≤ a₁)
    (hc₂ : 0 <
      c₂) (hcE : 0 < c_E) (hCdeg : 1 ≤ C_deg) (hεt : 0 < ε_t) (hεt_ub : ε_t ≤ 1 / 20) :
    ∃ (η_cap C_rad S₀ : ℝ), 0 < η_cap ∧ η_cap ≤ ε_t / 60 ∧ 1 ≤ C_rad ∧
      2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {α : Type*} [DecidableEq α]
        {R₀ X₂ S F₀ : Finset G} {r₀ M_mark M_rad : ℕ}
        {Ω₁ : Finset α} {val : α → G} {E : Finset (α × G)} {s θ η_E : ℝ},
        S₀ ≤ s → 1 ≤ r₀ →
        0 ≤ η_E → η_E ≤ η_cap →
        R₀.Nonempty → Ω₁.Nonempty → X₂.Nonempty →
        X₂ ⊆ R₀ →
        (Ω₁.card : ℝ) ≤ s ^ a₁ →
        s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R₀.card : ℝ) →
        (R₀.card : ℝ) ≤ s ^ (2 : ℝ) →
        c₂ * (R₀.card : ℝ) ≤ (X₂.card : ℝ) →
        (F₀.card : ℝ) ≤ s ^ (2 : ℝ) →
        PackingHalted R₀ F₀ r₀ M_mark M_rad θ →
        s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) →
        Real.exp ((Real.log s) ^ 2 / 100) ≤ (M_rad : ℝ) →
        θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        E ⊆ Ω₁ ×ˢ X₂ →
        c_E * s ^ (-η_E) * (Ω₁.card : ℝ) * (X₂.card : ℝ) ≤ (E.card : ℝ) →
        (∀ x₂ ∈ X₂, ((E.filter fun p => p.2 = x₂).card : ℝ) ≤
          C_deg * (E.card : ℝ) / (X₂.card : ℝ)) →
        (S.card : ℝ) ≤ s ^ (2 + b₀) →
        (∀ p ∈ E, ∃ z ∈ S, val p.1 + p.2 - z ∈ ballOn F₀ r₀) →
        ∃ (S₁ F₁ : Finset G) (r₁ : ℕ),
          F₀ ⊆ F₁ ∧ r₀ ≤ r₁ ∧
          ((F₁ \ F₀).card : ℝ) ≤ s ^ (0.97 : ℝ) ∧
          (r₁ : ℝ) ≤ s ^ C_rad * (r₀ : ℝ) ∧
          (r₁ : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 100) * (r₀ : ℝ) ∧
          (S₁.card : ℝ) ≤ s ^ (b₀ + 10 * ε_t) ∧
          (1 / 4 : ℝ) * (E.card : ℝ) ≤
            ((E.filter fun p => val p.1 ∈ S₁ + ballOn F₁ r₁).card : ℝ) := by
  let a₁_max : ℝ := a₁ + 2
  obtain ⟨ε₀, S_ind, hε₀_pos, hSind_ge2, hε₀_le_τ, hindep_two⟩ :=
    exists_ball_excluding_dense_pair_cover a₁_max 2.01 ε_t (by linarith) (by norm_num) hεt
  let δ_exp : ℝ := ε₀ / 3
  have hεs_pos : 0 < δ_exp := by positivity
  have hεs_le : δ_exp ≤ ε_t / 60 := by dsimp only [δ_exp]; linarith
  let η_cap : ℝ := δ_exp / 2
  have hη_pos : 0 < η_cap := by positivity
  have hη_le : η_cap ≤ ε_t / 60 := by dsimp only [η_cap]; linarith
  let K_bin : ℕ := Nat.ceil ((a₁ - b₀ + 1) / δ_exp)
  have hKbin_ge1 : 1 ≤ K_bin := Nat.ceil_pos.mpr (div_pos (by linarith) hεs_pos)
  have hKbin_le : (K_bin : ℝ) * δ_exp ≤ a₁ - b₀ + 2 := by
    have hdiv := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ a₁ - b₀ + 1) hεs_pos.le)
    have hright := mul_le_mul_of_nonneg_right hdiv.le hεs_pos.le
    rw [add_mul, div_mul_cancel₀ _ hεs_pos.ne'] at hright
    have hε_le : δ_exp ≤ 1 := by linarith
    dsimp only [K_bin]; linarith
  let C_rad : ℝ := (2 * a₁ + 8) * (K_bin : ℝ)
  have hCrad_ge1 : 1 ≤ C_rad := by
    have hK1 : (1 : ℝ) ≤ (K_bin : ℝ) := by exact_mod_cast hKbin_ge1
    dsimp only [C_rad]; nlinarith only [ha₁, hK1]
  let C_big : ℝ := max (8 * (K_bin : ℝ) * C_deg / c₂ + 2)
    (max (8 * (K_bin : ℝ) / (c₂ * c_E) + 2)
      (max (8 * (K_bin : ℝ) / c_E + 2) (max (K_bin : ℝ) 100)))
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by norm_num)
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  let exp_small : ℝ := min (0.01 : ℝ) (min η_cap (7 * ε_t))
  have hexp_pos : 0 < exp_small := lt_min (by norm_num) (lt_min hη_pos (by positivity))
  let U_exp : ℝ := max 2 ((Real.log (max C_big 1) + 1002 + 1) / exp_small)
  let L_rad : ℝ := max (100 * (K_bin : ℝ) * (2 * a₁ + 8) + 10)
    (max (U_exp ^ 5) (max (Real.log (max S_ind 100)) ((Real.log (C_big + 2) + 2) ^ 2)))
  let S₀ : ℝ := Real.exp L_rad
  have hS₀_ge2 : 2 ≤ S₀ := by
    have hnn : (0 : ℝ) ≤ 100 * (K_bin : ℝ) * (2 * a₁ + 8) := by positivity
    have hconst_le : (2 : ℝ) ≤ L_rad := (le_trans (by norm_num : (2 : ℝ) ≤ 10)
      (by linarith only [hnn])).trans (le_max_left _ _)
    have hright := Real.add_one_le_exp L_rad
    dsimp only [S₀]; linarith only [hconst_le, hright]
  refine ⟨η_cap, C_rad, S₀, hη_pos, hη_le, hCrad_ge1, hS₀_ge2, ?_⟩
  intro G _ _ α _ R₀ X₂ S F₀ r₀ M_mark M_rad Ω₁ val E s θ η_E
    hs hr₀ hη_nn hη_ub hR₀ hΩ₁ hX₂ hX₂sub hΩ₁_le hR₀_ge hR₀_le hX₂_ge hF₀_le
      hPack hMmark hMrad
    hθ hEsub hE_ge hdeg hS_le hcovS
  classical
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (hS₀_ge2.trans hs)
  have hs_ge100 : 100 ≤ s := by
    have hlog_le : Real.log 100 ≤ L_rad :=
      (Real.log_le_log (by norm_num) (le_max_right S_ind 100)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc (100 : ℝ) = Real.exp (Real.log 100) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp L_rad := Real.exp_le_exp.mpr hlog_le
      _ ≤ s := hs
  have hs_ind : S_ind ≤ s := by
    have hlogS_le : Real.log S_ind ≤ L_rad :=
      (Real.log_le_log (by linarith) (le_max_left S_ind 100)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc S_ind = Real.exp (Real.log S_ind) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp L_rad := Real.exp_le_exp.mpr hlogS_le
      _ ≤ s := hs
  have hlogs_ge : L_rad ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs_nn : 0 ≤ Real.log s := Real.log_nonneg (by linarith only [hs_ge100])
  have hC_rpow : ∀ α' : ℝ, exp_small ≤ α' →
      C_big * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ α' := by
    intro α' hα'
    have hU : Real.exp (U_exp ^ 5) ≤ s :=
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_right _ _))).trans hs
    exact (mul_exp_s0_le_rpow hexp_pos hU).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hα')
  have hC_only : ∀ α' : ℝ, exp_small ≤ α' → C_big ≤ s ^ α' := fun α' hα' => by
    have hexplog_one : (1 : ℝ) ≤ Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
      Real.one_le_exp (by positivity)
    exact (le_mul_of_one_le_right hCbig_pos.le hexplog_one).trans (hC_rpow α' hα')
  have hRad_K : (s ^ (2 * a₁ + 8)) ^ K_bin ≤ Real.exp ((Real.log s) ^ 2 / 100) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le, Real.rpow_def_of_pos hs_pos]
    apply Real.exp_le_exp.mpr
    have hL1 : 100 * (K_bin : ℝ) * (2 * a₁ + 8) + 10 ≤ L_rad := le_max_left _ _
    have hK_le : 100 * (K_bin : ℝ) * (2 * a₁ + 8) ≤ Real.log s := by
      linarith only [hL1, hlogs_ge]
    nlinarith only [hK_le, hlogs_nn]
  -- Good predicate for downward induction on `b ∈ {0..K_bin}`.
  let Good (b : ℕ) : Prop :=
    ∃ (S₁ F₁ : Finset G) (r₁ : ℕ),
      F₀ ⊆ F₁ ∧ r₀ ≤ r₁ ∧
      ((F₁ \ F₀).card : ℝ) ≤ ((K_bin - b : ℕ) : ℝ) * s ^ (0.96 : ℝ) ∧
      (r₁ : ℝ) ≤ (s ^ (2 * a₁ + 8)) ^ (K_bin - b) * (r₀ : ℝ) ∧
      (S₁.card : ℝ) ≤ s ^ (b₀ + (b : ℝ) * δ_exp) ∧
      ((1 / 4 : ℝ) + (b : ℝ) / (4 * (K_bin : ℝ))) * (E.card : ℝ) ≤
        ((E.filter fun p => val p.1 ∈ S₁ + ballOn F₁ r₁).card : ℝ)
  have hGood_K : Good K_bin := by
    refine ⟨Ω₁.image val, F₀, r₀, Subset.rfl, le_rfl, by simp, by simp, ?_, ?_⟩
    · have hcardΩ₁_le : ((Ω₁.image val).card : ℝ) ≤ (Ω₁.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      have hright : a₁ ≤ b₀ + (K_bin : ℝ) * δ_exp := by
        have hceil := Nat.le_ceil ((a₁ - b₀ + 1) / δ_exp)
        have hmul := mul_le_mul_of_nonneg_right hceil hεs_pos.le
        rw [div_mul_cancel₀ _ hεs_pos.ne'] at hmul
        dsimp only [K_bin]; linarith
      exact hcardΩ₁_le.trans (hΩ₁_le.trans (Real.rpow_le_rpow_of_exponent_le
        (by linarith) hright))
    · have hfilt : E.filter (fun p => val p.1 ∈ Ω₁.image val + ballOn F₀ r₀) = E := by
        ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hp
        have hΩ₁_mem : p.1 ∈ Ω₁ := (Finset.mem_product.mp (hEsub hp)).1
        exact Finset.mem_add.mpr ⟨val p.1, Finset.mem_image_of_mem val hΩ₁_mem,
          0, zero_mem_ballOn F₀ r₀, add_zero _⟩
      rw [hfilt]
      have hKpos : (0 : ℝ) < (K_bin : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcoef : (1 / 4 : ℝ) + (K_bin : ℝ) / (4 * (K_bin : ℝ)) = 1 / 2 := by
          field_simp; ring
      rw [hcoef]; linarith [Nat.cast_nonneg (α := ℝ) E.card]
  let b := Nat.find (⟨K_bin, hGood_K⟩ : ∃ b, Good b)
  have hb_good : Good b := Nat.find_spec (⟨K_bin, hGood_K⟩ : ∃ b, Good b)
  have hb_le : b ≤ K_bin := Nat.find_min' _ hGood_K
  have hb_min : ∀ b' < b, ¬ Good b' := fun b' hb' => Nat.find_min _ hb'
  obtain ⟨S₁, F₁, r₁, hF₀F₁, hr₀r₁, hF₁_diff, hr₁_le, hS₁_card, hE_cov⟩ :=
      hb_good
  -- If `b * δ_exp ≤ 10 * ε_t`, we are done.
  by_cases hdone : (b : ℝ) * δ_exp ≤ 10 * ε_t
  · refine ⟨S₁, F₁, r₁, hF₀F₁, hr₀r₁, ?_, ?_, ?_, ?_, ?_⟩
    · have hKb : ((K_bin - b : ℕ) : ℝ) ≤ C_big := by
        have hK_le : ((K_bin - b : ℕ) : ℝ) ≤ (K_bin : ℝ) := by
            exact_mod_cast Nat.sub_le K_bin b
        exact hK_le.trans ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))
      have hright : C_big ≤ s ^ (0.01 : ℝ) := hC_only 0.01 (min_le_left _ _)
      calc ((F₁ \ F₀).card : ℝ) ≤ ((K_bin - b : ℕ) : ℝ) * s ^ (0.96 : ℝ) := hF₁_diff
        _ ≤ s ^ (0.01 : ℝ) * s ^ (0.96 : ℝ) :=
            mul_le_mul_of_nonneg_right (hKb.trans hright) (by positivity)
        _ = s ^ (0.97 : ℝ) := by rw [← Real.rpow_add hs_pos]; norm_num
    · have hpow_le : (s ^ (2 * a₁ + 8)) ^ (K_bin - b) ≤ s ^ C_rad := by
        calc (s ^ (2 * a₁ + 8)) ^ (K_bin - b)
            ≤ (s ^ (2 * a₁ + 8)) ^ K_bin :=
              pow_le_pow_right₀ (Real.one_le_rpow (by linarith) (by linarith))
                (Nat.sub_le K_bin b)
          _ = s ^ C_rad := by
              dsimp only [C_rad]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
      exact hr₁_le.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
    · have hpow_le : (s ^ (2 * a₁ + 8)) ^ (K_bin - b) ≤ (s ^ (2 * a₁ + 8)) ^ K_bin :=
        pow_le_pow_right₀ (Real.one_le_rpow (by linarith) (by linarith)) (Nat.sub_le K_bin b)
      exact hr₁_le.trans (mul_le_mul_of_nonneg_right (hpow_le.trans hRad_K) (Nat.cast_nonneg _))
    · exact hS₁_card.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    · have hnn : (0 : ℝ) ≤ (b : ℝ) / (4 * (K_bin : ℝ)) * (E.card : ℝ) := by positivity
      linarith only [hE_cov, hnn]
  -- Otherwise `10 * ε_t < b * δ_exp`: contradict minimality of `b` via
  -- `minimal_rank_contradiction`.
  exfalso
  push Not at hdone
  have hCbig_deg : 8 * (K_bin : ℝ) * C_deg / c₂ ≤ C_big := by
    have hm := le_max_left (8 * (K_bin : ℝ) * C_deg / c₂ + 2)
      (max (8 * (K_bin : ℝ) / (c₂ * c_E) + 2)
        (max (8 * (K_bin : ℝ) / c_E + 2) (max (K_bin : ℝ) 100)))
    linarith only [hm]
  have hCbig_c2E : 8 * (K_bin : ℝ) / (c₂ * c_E) ≤ C_big := by
    have hm : 8 * (K_bin : ℝ) / (c₂ * c_E) + 2 ≤ C_big :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith only [hm]
  have hCbig_cE : 8 * (K_bin : ℝ) / c_E ≤ C_big := by
    have hm : 8 * (K_bin : ℝ) / c_E + 2 ≤ C_big :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    linarith only [hm]
  have hCbig_K : (K_bin : ℝ) ≤ C_big :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCbig_100 : 100 ≤ C_big :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hlogs_C2 : (Real.log (C_big + 2) + 2) ^ 2 ≤ Real.log s :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogs_ge
  have hb_min_prev : ¬ Good (b - 1) := hb_min (b - 1) (by
    have : 1 ≤ b := by
      by_contra hzero; push Not at hzero
      have hb0' : b = 0 := by omega
      rw [hb0'] at hdone; simp at hdone; linarith only [hdone, hεt]
    omega)
  exact minimal_rank_contradiction ha₁ hc₂ hcE hCdeg hεt rfl hεs_pos hεs_le rfl
    hKbin_ge1 hKbin_le hCbig_pos hCbig_deg hCbig_c2E hCbig_cE hCbig_K hCbig_100
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hlogs_C2 hs_ge100 hr₀ hη_ub
    hΩ₁ hX₂ hX₂sub hR₀_ge hR₀_le hX₂_ge hF₀_le hPack hMmark hMrad hθ hEsub hE_ge
      hdeg
    hS_le hcovS hC_rpow hC_only hRad_K hb_le hdone hF₀F₁ hr₀r₁ hF₁_diff hr₁_le
      hS₁_card
    hE_cov hb_min_prev (fun {W₁ W₂ F' r'} hdiv hright hε_le hfourth hfifth =>
      hindep_two (F₀ := F') hs_ind hdiv hright hε_le hfourth hfifth)

/-- Linear-threshold rank minimization (Corollary 4.4(2)), constant-density special case `η_E =
0` and `C_deg = max 1 (1 / c_E)`. -/
theorem linear_threshold_rank_min (a₁ b₀ c₂ c_E ε_t : ℝ)
    (ha₁ : 1 ≤ a₁) (hb₀_le : b₀ ≤ a₁)
    (hc₂ : 0 < c₂) (hcE : 0 < c_E) (hεt : 0 < ε_t) (hεt_ub : ε_t ≤ 1 / 20) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {α : Type*} [DecidableEq α]
        {R₀ X₂ S F₀ : Finset G} {r₀ M_mark M_rad : ℕ}
        {Ω₁ : Finset α} {val : α → G} {E : Finset (α × G)} {s θ : ℝ},
        S₀ ≤ s → 1 ≤ r₀ →
        R₀.Nonempty → Ω₁.Nonempty → X₂.Nonempty →
        X₂ ⊆ R₀ →
        (Ω₁.card : ℝ) ≤ s ^ a₁ →
        s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R₀.card : ℝ) →
        (R₀.card : ℝ) ≤ s ^ (2 : ℝ) →
        c₂ * (R₀.card : ℝ) ≤ (X₂.card : ℝ) →
        (F₀.card : ℝ) ≤ s ^ (2 : ℝ) →
        PackingHalted R₀ F₀ r₀ M_mark M_rad θ →
        s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) →
        Real.exp ((Real.log s) ^ 2 / 100) ≤ (M_rad : ℝ) →
        θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        E ⊆ Ω₁ ×ˢ X₂ →
        c_E * (Ω₁.card : ℝ) * (X₂.card : ℝ) ≤ (E.card : ℝ) →
        (S.card : ℝ) ≤ s ^ (2 + b₀) →
        (∀ p ∈ E, ∃ z ∈ S, val p.1 + p.2 - z ∈ ballOn F₀ r₀) →
        ∃ (S₁ F₁ : Finset G) (r₁ : ℕ),
          F₀ ⊆ F₁ ∧ r₀ ≤ r₁ ∧
          ((F₁ \ F₀).card : ℝ) ≤ s ^ (0.97 : ℝ) ∧
          (r₁ : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 100) * (r₀ : ℝ) ∧
          (S₁.card : ℝ) ≤ s ^ (b₀ + 10 * ε_t) ∧
          (1 / 4 : ℝ) * (E.card : ℝ) ≤
            ((E.filter fun p => val p.1 ∈ S₁ + ballOn F₁ r₁).card : ℝ) := by
  obtain ⟨η_cap, C_rad, S₀, hη_pos, _, _, hS₀2, hgen⟩ :=
    linear_threshold_rank_min_rpow a₁ b₀ c₂ c_E (max 1 (1 / c_E)) ε_t
      ha₁ hb₀_le hc₂ hcE (le_max_left _ _) hεt hεt_ub
  refine ⟨S₀, hS₀2, ?_⟩
  intro G _ _ α _ R₀ X₂ S F₀ r₀ M_mark M_rad Ω₁ val E s θ
    hs hr₀ hR₀ hΩ₁ hX₂ hX₂sub hΩ₁_le hR₀_ge hR₀_le hX₂_ge hF₀_le
    hPack hMmark hMrad hθ hEsub hE_ge hS_le hcovS
  obtain ⟨S₁, F₁, r₁, hF₀F₁, hr₀r₁, hF₁diff, _, hr₁_exp, hS₁_le, hcov⟩ :=
    hgen hs hr₀ le_rfl hη_pos.le hR₀ hΩ₁ hX₂ hX₂sub hΩ₁_le hR₀_ge hR₀_le hX₂_ge
      hF₀_le
      hPack hMmark hMrad hθ hEsub (by simpa using hE_ge) (fun x₂ _ => by
        have hX₂_pos : (0 : ℝ) < (X₂.card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr hX₂)
        have hfib_le : ((E.filter fun p => p.2 = x₂).card : ℝ) ≤ (Ω₁.card : ℝ) := by
          have hinj : Set.InjOn Prod.fst (E.filter fun p => p.2 = x₂ : Set (α × G)) :=
            fun p₁ hp₁ p₂ hp₂ hf => Prod.ext hf ((Finset.mem_filter.mp hp₁).2.trans
              (Finset.mem_filter.mp hp₂).2.symm)
          have him : (E.filter fun p => p.2 = x₂).image Prod.fst ⊆ Ω₁ := fun ω hω => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hω
            exact (Finset.mem_product.mp (hEsub (Finset.mem_filter.mp hp).1)).1
          exact_mod_cast
            (by rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card him)
        have hΩ_le : (Ω₁.card : ℝ) ≤ (1 / c_E) * (E.card : ℝ) / (X₂.card : ℝ) := by
          rw [le_div_iff₀ hX₂_pos]
          have hmul := mul_le_mul_of_nonneg_left hE_ge (by positivity : (0 : ℝ) ≤ 1 / c_E)
          have hsimp : (1 / c_E) * (c_E * (Ω₁.card : ℝ) * (X₂.card : ℝ)) =
              (Ω₁.card : ℝ) * (X₂.card : ℝ) := by field_simp [hcE.ne']
          linarith only [hmul, hsimp]
        exact hfib_le.trans (hΩ_le.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) hX₂_pos.le)))
      hS_le hcovS
  exact ⟨S₁, F₁, r₁, hF₀F₁, hr₀r₁, hF₁diff, hr₁_exp, hS₁_le, hcov⟩

/-- A dense set of pairs in `R₀ ×ˢ R₀` with sums in `S₁ + ballOn F₁ r₁` contradicts
`exists_ball_excluding_dense_pair_cover` with parameters `(2.01, 2.01, 0.3)`. -/
private lemma triple_sum_contradiction
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {R₀ S₁ F₀ F₁ : Finset G} {E₁₂ : Finset (G × G)} {r₀ r₁ M_mark M_rad : ℕ}
    {c_W C_big ε₂ α_min s θ : ℝ}
    (hcW : 0 < c_W) (hCbig_pos : 0 < C_big) (hε₂_pos : 0 < ε₂)
    (h16_le : 16 / c_W + 2 ≤ C_big) (h100_le : 100 ≤ C_big)
    (hα_001 : α_min ≤ 0.01) (hα_ε₂ : α_min ≤ ε₂) (hα_005 : α_min ≤ 0.05)
    (hs_ge2 : 2 ≤ s) (hlogs_1000 : 1000 ≤ Real.log s)
    (hlogs_C : (Real.log (C_big + 2) + 2) ^ 2 ≤ Real.log s)
    (hr₀ : 1 ≤
      r₀) (hr₀r₁ : r₀ ≤ r₁) (hF₀F₁ : F₀ ⊆ F₁) (hR₀ : R₀.Nonempty)
    (hR₀_ge : s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (R₀.card : ℝ))
    (hF₀_le : (F₀.card : ℝ) ≤ s ^ (2 : ℝ))
    (hPack : PackingHalted R₀ F₀ r₀ M_mark M_rad θ)
    (hMmark : s ^ (0.98 : ℝ) ≤ (M_mark : ℝ))
    (hMrad : Real.exp ((Real.log s) ^ 2 / 50) ≤ (M_rad : ℝ))
    (hθ : θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hF₁_diff : ((F₁ \ F₀).card : ℝ) ≤ s ^ (0.97 : ℝ))
    (hr₁_le : (r₁ : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 100) * (r₀ : ℝ))
    (hS₁_le : (S₁.card : ℝ) ≤ s ^ (3.5 + 10 * (0.01 : ℝ)))
    (hE12_sub : E₁₂ ⊆ R₀ ×ˢ R₀)
    (hE12_ge : (c_W / 4) * (R₀.card : ℝ) * (R₀.card : ℝ) ≤ (E₁₂.card : ℝ))
    (hcov12 : ∀ e ∈ E₁₂, ∃ z ∈ S₁, e.1 + e.2 - z ∈ ballOn F₁ r₁)
    (hC_rpow : ∀ α' : ℝ, α_min ≤ α' →
      C_big * Real.exp (2004 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ α')
    (hindep : ∃ (F_D : Finset G) (r_D : ℕ),
      F₁ ⊆ F_D ∧ r₁ ≤ r_D ∧
      ((F_D \ F₁).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
      (r_D : ℝ) ≤ (F₁.card : ℝ) + s ^ (2 * (2.01 : ℝ) + 2) * (r₁ : ℝ) ∧
      ∀ {W₁' W₂' : Finset G} {S' : Finset G} {E' : Finset (G × G)},
        W₁' ⊆ R₀ → W₂' ⊆ R₀ → E' ⊆ W₁' ×ˢ W₂' →
        (∀ w₁ ∈ W₁', (W₁'.filter fun u => u - w₁ ∈ ballOn F_D (10 * r_D)).card ≤
          Nat.floor (s ^ (3 * ε₂))) →
        (∀ w₂ ∈ W₂', (W₂'.filter fun v => v - w₂ ∈ ballOn F_D (10 * r_D)).card ≤
          Nat.floor (s ^ (3 * ε₂))) →
        s ^ (-ε₂) * (R₀.card : ℝ) * (R₀.card : ℝ) ≤ (E'.card : ℝ) →
        (S'.card : ℝ) ≤ s ^ (-(0.3 : ℝ)) * (R₀.card : ℝ) * (R₀.card : ℝ) →
        ¬ (∀ e ∈ E', ∃ z ∈ S', e.1 + e.2 - z ∈ ballOn F₁ r₁)) :
    False := by
  classical
  have hs_pos : 0 < s := by linarith only [hs_ge2]
  have hs_ge1 : (1 : ℝ) ≤ s := by linarith only [hs_ge2]
  obtain ⟨F_D, r_D, hF₁FD, _, hFD_diff, hrD_le, hcontra2⟩ := hindep
  have hF₀FD : F₀ ⊆ F_D := hF₀F₁.trans hF₁FD
  obtain ⟨r10, hr10⟩ : ∃ r10 : ℕ, r10 = 10 * r_D := ⟨10 * r_D, rfl⟩
  let rest := R₀.filter fun x => ∃ y ∈ R₀, y ≠ x ∧ x - y ∈ ballOn F_D r10
  have hcrowded_le : (rest.card : ℝ) ≤ θ * (R₀.card : ℝ) := by
    have hFnew_le : (F_D \ F₀).card ≤ M_mark := by
      have hsub : F_D \ F₀ ⊆ (F_D \ F₁) ∪ (F₁ \ F₀) := by
        intro x hx; obtain ⟨hxD, hx0⟩ := Finset.mem_sdiff.mp hx
        by_cases hx1 : x ∈ F₁
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx1, hx0⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxD, hx1⟩)
      have hcard : ((F_D \ F₀).card : ℝ) ≤ s ^ (0.96 : ℝ) + s ^ (0.97 : ℝ) :=
        (by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _) :
          ((F_D \ F₀).card : ℝ) ≤
            ((F_D \ F₁).card : ℝ) + ((F₁ \ F₀).card : ℝ)).trans
          (add_le_add hFD_diff hF₁_diff)
      have h2s : (2 : ℝ) ≤ s ^ (0.01 : ℝ) :=
        (by linarith only [h100_le] : (2 : ℝ) ≤ C_big).trans
          ((le_mul_of_one_le_right hCbig_pos.le (Real.one_le_exp (by
            have : 0 ≤ (Real.log s) ^ ((3 : ℝ) / 5) :=
                Real.rpow_nonneg (by linarith only [hlogs_1000]) _
            positivity))).trans (hC_rpow 0.01 hα_001))
      have hs_le' : s ^ (0.96 : ℝ) ≤ s ^ (0.97 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
      have hle : ((F_D \ F₀).card : ℝ) ≤ s ^ (0.98 : ℝ) := by
        calc ((F_D \ F₀).card : ℝ) ≤ 2 * s ^ (0.97 : ℝ) := by linarith only [hcard, hs_le']
          _ ≤ s ^ (0.01 : ℝ) * s ^ (0.97 : ℝ) :=
              mul_le_mul_of_nonneg_right h2s (by positivity)
          _ = s ^ (0.98 : ℝ) := by rw [← Real.rpow_add hs_pos]; norm_num
      exact_mod_cast hle.trans hMmark
    have hr10_le : r10 ≤ M_rad * r₀ := by
      have hF₁_tot : (F₁.card : ℝ) ≤ 2 * s ^ (2 : ℝ) := by
        have hcardF₁_eq : F₁.card = F₀.card + (F₁ \ F₀).card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hF₀F₁]
        have h1R : (F₁.card : ℝ) = (F₀.card : ℝ) + ((F₁ \ F₀).card : ℝ) := by
            exact_mod_cast hcardF₁_eq
        have hs_le'' : s ^ (0.97 : ℝ) ≤ s ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
        linarith only [h1R, hF₀_le, hF₁_diff, hs_le'']
      have hr₁_ge1 : (1 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (hr₀.trans hr₀r₁)
      have h2s2 : 2 * s ^ (2 : ℝ) ≤ 2 * (s ^ (2 * (2.01 : ℝ) + 2) * (r₁ : ℝ)) := by
        have hs_leUpper : s ^ (2 : ℝ) ≤ s ^ (2 * (2.01 : ℝ) + 2) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
        have hnn : 0 ≤ s ^ (2 * (2.01 : ℝ) + 2) := (Real.rpow_pos_of_pos hs_pos _).le
        have hs_leBound : s ^ (2 : ℝ) ≤ s ^ (2 * (2.01 : ℝ) + 2) * (r₁ : ℝ) :=
          hs_leUpper.trans (le_mul_of_one_le_right hnn hr₁_ge1)
        linarith only [hs_leBound]
      have h30s : 30 * s ^ (2 * (2.01 : ℝ) + 2) ≤ Real.exp ((Real.log s) ^ 2 / 100) := by
        have hconst_le : (30 : ℝ) ≤ s := by
          have hexp_le' : Real.exp 1000 ≤ s := by
            have := Real.exp_le_exp.mpr hlogs_1000; rwa [Real.exp_log hs_pos] at this
          have hbound := Real.add_one_le_exp (1000 : ℝ); linarith only [hexp_le', hbound]
        calc 30 * s ^ (2 * (2.01 : ℝ) + 2)
            ≤ s ^ (1 : ℝ) * s ^ (6.02 : ℝ) := by
              rw [Real.rpow_one, show 2 * (2.01 : ℝ) + 2 = 6.02 by norm_num]
              exact mul_le_mul_of_nonneg_right hconst_le (by positivity)
          _ = s ^ (7.02 : ℝ) := by rw [← Real.rpow_add hs_pos]; norm_num
          _ = Real.exp (Real.log s * 7.02) := Real.rpow_def_of_pos hs_pos _
          _ ≤ Real.exp ((Real.log s) ^ 2 / 100) :=
              Real.exp_le_exp.mpr (by nlinarith only [hlogs_1000])
      have hr10_le' : (r10 : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 50) * (r₀ : ℝ) := by
        rw [hr10]; push_cast
        have h10le : (10 : ℝ) * (r_D : ℝ) ≤
            30 * (s ^ (2 * (2.01 : ℝ) + 2) * (r₁ : ℝ)) := by
          linarith only [hrD_le, hF₁_tot, h2s2]
        calc (10 : ℝ) * (r_D : ℝ)
            ≤ (30 * s ^ (2 * (2.01 : ℝ) + 2)) * (r₁ : ℝ) := by linarith only [h10le]
          _ ≤ Real.exp ((Real.log s) ^ 2 / 100) *
              (Real.exp ((Real.log s) ^ 2 / 100) * (r₀ : ℝ)) :=
              mul_le_mul h30s hr₁_le (Nat.cast_nonneg _) (Real.exp_pos _).le
          _ = Real.exp ((Real.log s) ^ 2 / 50) * (r₀ : ℝ) := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      exact_mod_cast hr10_le'.trans (mul_le_mul_of_nonneg_right hMrad (Nat.cast_nonneg _))
    have hsub : rest ⊆ R₀.filter fun x => ∃ y ∈ R₀, y ≠ x ∧
        x - y ∈ ballOn (F₀ ∪ (F_D \ F₀)) (M_rad * r₀) := by
      intro x hx
      obtain ⟨hxR, y, hyR, hyx, hdiff⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxR, y, hyR, hyx, ballOn_mono ?_ hr10_le hdiff⟩
      rw [Finset.union_sdiff_of_subset hF₀FD]
    exact (by exact_mod_cast Finset.card_le_card hsub : (rest.card : ℝ) ≤ _).trans
      (hPack (F_D \ F₀) hFnew_le)
  let R_iso := R₀ \ rest
  let E₁₂' := E₁₂.filter fun q => q.1 ∈ R_iso ∧ q.2 ∈ R_iso
  have hE12'_sub : E₁₂' ⊆ R_iso ×ˢ R_iso := fun q hq => by
    obtain ⟨_, hcardF₁_eq, hs_leBound⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_product.mpr ⟨hcardF₁_eq, hs_leBound⟩
  have hnb : ∀ w ∈ R_iso, (R_iso.filter fun u => u - w ∈ ballOn F_D (10 * r_D)).card ≤
      Nat.floor (s ^ (3 * ε₂)) := by
    intro w hw
    have hsub1 : (R_iso.filter fun u => u - w ∈ ballOn F_D (10 * r_D)) ⊆ {w} := by
      intro u hu
      obtain ⟨huI, hdiff⟩ := Finset.mem_filter.mp hu
      rw [Finset.mem_singleton]
      by_contra hne
      have hwB : w ∈ rest := Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hw).1, u, (Finset.mem_sdiff.mp huI).1, hne, by
          have := neg_mem_ballOn hdiff; rwa [neg_sub, ← hr10] at this⟩
      exact (Finset.mem_sdiff.mp hw).2 hwB
    have h1le : 1 ≤ Nat.floor (s ^ (3 * ε₂)) :=
      Nat.le_floor
        (by simpa using Real.one_le_rpow hs_ge1 (by linarith only [hε₂_pos] : (0 : ℝ) ≤
        3 * ε₂))
    exact (Finset.card_le_card hsub1).trans (by simpa using h1le)
  have hE12'_dens : s ^ (-ε₂) * (R₀.card : ℝ) * (R₀.card : ℝ) ≤
      (E₁₂'.card : ℝ) := by
    have hbad_sub : E₁₂ \ E₁₂' ⊆ (rest ×ˢ R₀) ∪ (R₀ ×ˢ rest) := by
      intro q hq
      obtain ⟨hq12, hqN⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hcardF₁_eq, hs_leBound⟩ := Finset.mem_product.mp (hE12_sub hq12)
      by_cases hb1 : q.1 ∈ rest
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hb1, hs_leBound⟩)
      · have hb2 : q.2 ∈ rest := by
          by_contra hnb2
          exact hqN (Finset.mem_filter.mpr
            ⟨hq12, Finset.mem_sdiff.mpr ⟨hcardF₁_eq, hb1⟩,
              Finset.mem_sdiff.mpr ⟨hs_leBound, hnb2⟩⟩)
        exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hcardF₁_eq, hb2⟩)
    have hbad_card : ((E₁₂ \ E₁₂').card : ℝ) ≤
        2 * θ * (R₀.card : ℝ) * (R₀.card : ℝ) := by
      have hcardE₁₂_le : ((E₁₂ \ E₁₂').card : ℝ) ≤
          (rest.card : ℝ) * (R₀.card : ℝ) + (R₀.card : ℝ) * (rest.card : ℝ) := by
        have h := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
        simp only [Finset.card_product] at h
        exact_mod_cast h
      have hmul := mul_le_mul_of_nonneg_right hcrowded_le (Nat.cast_nonneg R₀.card)
      linarith only [hcardE₁₂_le, hmul]
    have h2θ : 2 * θ ≤ c_W / 8 := by
      have hC1 : 1 ≤ Real.log (C_big + 2) + 2 := by
        have hl := Real.log_nonneg (by linarith only [hCbig_pos] : (1 : ℝ) ≤ C_big + 2)
        linarith only [hl]
      have hpow : (Real.log (C_big + 2) + 2) ≤ (Real.log s) ^ ((3 : ℝ) / 5) := by
        have hlogC_le : ((Real.log (C_big + 2) + 2) ^ 2) ^ ((3 : ℝ) / 5) ≤
            (Real.log s) ^ ((3 : ℝ) / 5) :=
          Real.rpow_le_rpow (by positivity) hlogs_C (by norm_num)
        have hlogC_le' : (Real.log (C_big + 2) + 2) ≤
            ((Real.log (C_big + 2) + 2) ^ 2) ^ ((3 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hC1])]
          calc (Real.log (C_big + 2) + 2)
              = (Real.log (C_big + 2) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (Real.log (C_big + 2) + 2) ^ ((2 : ℕ) * ((3 : ℝ) / 5)) :=
                Real.rpow_le_rpow_of_exponent_le hC1 (by norm_num)
        exact hlogC_le'.trans hlogC_le
      have h2s0 : 16 / c_W ≤ Real.exp (2 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
        calc 16 / c_W ≤ C_big + 2 := by linarith only [h16_le]
          _ = Real.exp (Real.log (C_big + 2)) := (Real.exp_log (by linarith only [hCbig_pos])).symm
          _ ≤ Real.exp (2 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
              Real.exp_le_exp.mpr (by linarith only [hpow, hC1])
      have hinv : Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ c_W / 16 := by
        rw [neg_mul, Real.exp_neg, ← one_div]
        simpa [one_div_div] using one_div_le_one_div_of_le (by positivity : 0 < 16 / c_W) h2s0
      linarith only [hθ, hinv]
    have hadd : (E₁₂.card : ℝ) = (E₁₂'.card : ℝ) + ((E₁₂ \ E₁₂').card : ℝ) :=
        by
      have : E₁₂.card = E₁₂'.card + (E₁₂ \ E₁₂').card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      exact_mod_cast this
    have hE12'_8 : (c_W / 8) * (R₀.card : ℝ) * (R₀.card : ℝ) ≤ (E₁₂'.card : ℝ) := by
      have hle_right' : 2 * θ * ((R₀.card : ℝ) * (R₀.card : ℝ)) ≤
          (c_W / 8) * ((R₀.card : ℝ) * (R₀.card : ℝ)) :=
        mul_le_mul_of_nonneg_right h2θ (by positivity)
      linarith only [hE12_ge, hadd, hbad_card, hle_right']
    have hs_inv : s ^ (-ε₂) ≤ c_W / 8 := by
      have hC_ge : 8 / c_W ≤ s ^ ε₂ := by
        have hc_le : 8 / c_W ≤ C_big := by
          have hle : 8 / c_W ≤ 16 / c_W := div_le_div_of_nonneg_right (by norm_num) hcW.le
          linarith only [h16_le, hle]
        exact hc_le.trans ((le_mul_of_one_le_right hCbig_pos.le (Real.one_le_exp (by
          have : 0 ≤ (Real.log s) ^ ((3 : ℝ) / 5) :=
              Real.rpow_nonneg (by linarith only [hlogs_1000]) _
          positivity))).trans (hC_rpow ε₂ hα_ε₂))
      rw [Real.rpow_neg hs_pos.le, ← one_div]
      simpa [one_div_div] using one_div_le_one_div_of_le (by positivity : 0 < 8 / c_W) hC_ge
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_inv (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)).trans hE12'_8
  have hS₁_small : (S₁.card : ℝ) ≤
      s ^ (-(0.3 : ℝ)) * (R₀.card : ℝ) * (R₀.card : ℝ) := by
    have hR2 : s ^ (4 : ℝ) * Real.exp (-2004 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        (R₀.card : ℝ) * (R₀.card : ℝ) := by
      have h := mul_le_mul hR₀_ge hR₀_ge (by positivity) (Nat.cast_nonneg _)
      calc s ^ (4 : ℝ) * Real.exp (-2004 * (Real.log s) ^ ((3 : ℝ) / 5))
          = (s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) *
            (s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) := by
              rw [mul_mul_mul_comm, ← Real.rpow_add hs_pos, ← Real.exp_add]; congr 2 <;> ring
        _ ≤ (R₀.card : ℝ) * (R₀.card : ℝ) := h
    have hexp_le : Real.exp (2004 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ (0.05 : ℝ) :=
      (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [h100_le])).trans
        (hC_rpow 0.05 hα_005)
    have hs_le : s ^ (3.95 : ℝ) ≤ (R₀.card : ℝ) * (R₀.card : ℝ) := by
      have hs_leUpper : s ^ (3.95 : ℝ) * Real.exp (2004 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
          s ^ (4 : ℝ) := by
        calc s ^ (3.95 : ℝ) * Real.exp (2004 * (Real.log s) ^ ((3 : ℝ) / 5))
            ≤ s ^ (3.95 : ℝ) * s ^ (0.05 : ℝ) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = s ^ (4 : ℝ) := by rw [← Real.rpow_add hs_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_right hs_leUpper
        (Real.exp_pos (-2004 * (Real.log s) ^ ((3 : ℝ) / 5))).le
      rw [mul_assoc, ← Real.exp_add, show 2004 * (Real.log s) ^ ((3 : ℝ) / 5) +
        -2004 * (Real.log s) ^ ((3 : ℝ) / 5) = 0 by ring, Real.exp_zero, mul_one] at hmul
      exact hmul.trans hR2
    calc (S₁.card : ℝ) ≤ s ^ (3.5 + 10 * (0.01 : ℝ)) := hS₁_le
      _ ≤ s ^ (3.65 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
      _ = s ^ (-(0.3 : ℝ)) * s ^ (3.95 : ℝ) := by rw [← Real.rpow_add hs_pos]; norm_num
      _ ≤ s ^ (-(0.3 : ℝ)) * ((R₀.card : ℝ) * (R₀.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hs_le (by positivity)
      _ = s ^ (-(0.3 : ℝ)) * (R₀.card : ℝ) * (R₀.card : ℝ) := by ring
  exact hcontra2 Finset.sdiff_subset Finset.sdiff_subset hE12'_sub hnb hnb
    hE12'_dens hS₁_small (fun e he => hcov12 e (Finset.mem_filter.mp he).1)

/-- Once packing has halted, the sums on a dense subset of the cube of `R₀`
cannot be covered by at most `s ^ 5.5` translates of the original error ball. -/
theorem dense_triple_sums_not_covered (c_W : ℝ) (hcW : 0 < c_W) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R₀ S F₀ : Finset G} {r₀ M_mark M_rad : ℕ}
        {W : Finset (G × G × G)} {s θ : ℝ},
        S₀ ≤ s → 1 ≤ r₀ → R₀.Nonempty →
        s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R₀.card : ℝ) →
        (R₀.card : ℝ) ≤ s ^ (2 : ℝ) →
        (F₀.card : ℝ) ≤ s ^ (2 : ℝ) →
        PackingHalted R₀ F₀ r₀ M_mark M_rad θ →
        s ^ (0.98 : ℝ) ≤ (M_mark : ℝ) →
        Real.exp ((Real.log s) ^ 2 / 50) ≤ (M_rad : ℝ) →
        θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        W ⊆ R₀ ×ˢ (R₀ ×ˢ R₀) →
        c_W * (R₀.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
        (S.card : ℝ) ≤ s ^ (5.5 : ℝ) →
        ¬ (∀ t ∈ W, ∃ z ∈ S, t.1 + t.2.1 + t.2.2 - z ∈ ballOn F₀ r₀) := by
  obtain ⟨S_rm, hSrm2, hrm⟩ := linear_threshold_rank_min 4.01 3.5 1 c_W 0.01
    (by norm_num) (by norm_num)
    (by norm_num) hcW (by norm_num) (by norm_num)
  obtain ⟨ε₂, S_2, hε₂_pos, hS2_2, _, hindep_two⟩ :=
    exists_ball_excluding_dense_pair_cover 2.01 2.01 0.3 (by norm_num) (by norm_num) (by norm_num)
  let C_big : ℝ := max (16 / c_W + 2) 100
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let α_min : ℝ := min (0.01 : ℝ) (min ε₂ 0.05)
  have hαmin_pos : 0 < α_min := lt_min (by norm_num) (lt_min hε₂_pos (by norm_num))
  let U_exp : ℝ := max 2 ((Real.log (max C_big 1) + 2004 + 1) / α_min)
  let L_big : ℝ := max 1000 (max (U_exp ^ 5)
    (max (Real.log (max S_rm S_2)) ((Real.log (C_big + 2) + 2) ^ 2)))
  let S₀ : ℝ := Real.exp L_big
  have hS₀_ge2 : 2 ≤ S₀ := by
    have := Real.add_one_le_exp L_big
    dsimp only [S₀]; linarith [le_max_left (1000 : ℝ)
      (max (U_exp ^ 5) (max (Real.log (max S_rm S_2)) ((Real.log (C_big + 2) + 2) ^ 2)))]
  refine ⟨S₀, hS₀_ge2, ?_⟩
  intro G _ _ R₀ S F₀ r₀ M_mark M_rad W s θ
    hs hr₀ hR₀ hR₀_ge hR₀_le hF₀_le hPack hMmark hMrad hθ hWsub hW_ge hS_le hcovW
  classical
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (hS₀_ge2.trans hs)
  have hlogs_ge : L_big ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs_1000 : 1000 ≤ Real.log s := (le_max_left _ _).trans hlogs_ge
  have hs_rm : S_rm ≤ s := by
    have hlogS_le : Real.log S_rm ≤ L_big :=
      (Real.log_le_log (by linarith) (le_max_left S_rm S_2)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc S_rm = Real.exp (Real.log S_rm) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp L_big := Real.exp_le_exp.mpr hlogS_le
      _ ≤ s := hs
  have hs_2 : S_2 ≤ s := by
    have hlogS_le : Real.log S_2 ≤ L_big :=
      (Real.log_le_log (by linarith) (le_max_right S_rm S_2)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc S_2 = Real.exp (Real.log S_2) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp L_big := Real.exp_le_exp.mpr hlogS_le
      _ ≤ s := hs
  -- Apply `linear_threshold_rank_min` to `Ω₁ = R₀ ×ˢ R₀`, `val(x, y) = x + y`,
  -- `X₂ = R₀`.
  let Ω₁ := R₀ ×ˢ R₀
  let E := W.image fun t => ((t.1, t.2.1), t.2.2)
  have hE_card : E.card = W.card :=
    Finset.card_image_of_injective _ fun a b h => by
      have hcongr'' := congrArg (Prod.fst ∘ Prod.fst) h
      have hcongr := congrArg (Prod.snd ∘ Prod.fst) h
      have hcongr' := congrArg Prod.snd h
      exact Prod.ext hcongr'' (Prod.ext hcongr hcongr')
  have hΩ₁_ne : Ω₁.Nonempty := hR₀.product hR₀
  have hΩ₁_le : (Ω₁.card : ℝ) ≤ s ^ (4.01 : ℝ) := by
    rw [Finset.card_product]; push_cast
    calc (R₀.card : ℝ) * (R₀.card : ℝ) ≤ s ^ (2 : ℝ) * s ^ (2 : ℝ) :=
          mul_le_mul hR₀_le hR₀_le (Nat.cast_nonneg _) (by positivity)
      _ = s ^ (4 : ℝ) := by rw [← Real.rpow_add hs_pos]; norm_num
      _ ≤ s ^ (4.01 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hEsub : E ⊆ Ω₁ ×ˢ R₀ := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hlogS_le, hlastPair⟩ := Finset.mem_product.mp (hWsub ht)
    obtain ⟨hcongr, hcongr'⟩ := Finset.mem_product.mp hlastPair
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hlogS_le, hcongr⟩, hcongr'⟩
  have hE_ge : c_W * (Ω₁.card : ℝ) * (R₀.card : ℝ) ≤ (E.card : ℝ) := by
    rw [hE_card, Finset.card_product]; push_cast
    simpa [pow_succ, mul_assoc] using hW_ge
  have hMmark97 : s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hMmark
  have hMrad100 : Real.exp ((Real.log s) ^ 2 / 100) ≤ (M_rad : ℝ) :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans hMrad
  obtain ⟨S₁, F₁, r₁, hF₀F₁, hr₀r₁, hF₁_diff, hr₁_le, hS₁_le, hE_cov⟩ :=
    hrm (val := fun p : G × G => p.1 + p.2) hs_rm hr₀ hR₀ hΩ₁_ne hR₀ Subset.rfl hΩ₁_le
      hR₀_ge hR₀_le (by simp) hF₀_le hPack hMmark97 hMrad100 hθ hEsub hE_ge
      (by simpa [show (2 : ℝ) + 3.5 = 5.5 by norm_num] using hS_le)
      (fun p hp => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
        exact hcovW t ht)
  -- Project covered pairs onto `E₁₂ ⊆ R₀ ×ˢ R₀` of size `≥ (c_W / 4) *
  -- |R₀|^2`.
  let E_cov := E.filter fun p => p.1.1 + p.1.2 ∈ S₁ + ballOn F₁ r₁
  let E₁₂ := E_cov.image Prod.fst
  have hE12_sub : E₁₂ ⊆ R₀ ×ˢ R₀ := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_product.mp (hEsub (Finset.mem_filter.mp hp).1)).1
  have hE12_ge : (c_W / 4) * (R₀.card : ℝ) * (R₀.card : ℝ) ≤ (E₁₂.card : ℝ) := by
    have hcov_le : E_cov.card ≤ E₁₂.card * R₀.card := by
      have hsub : E_cov ⊆ E₁₂ ×ˢ R₀ := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
          (Finset.mem_product.mp (hEsub (Finset.mem_filter.mp hp).1)).2⟩
      simpa [Finset.card_product] using Finset.card_le_card hsub
    have hRpos : (0 : ℝ) < (R₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR₀)
    have hcardc_le : (c_W / 4) * (R₀.card : ℝ) ^ 3 ≤ (E₁₂.card : ℝ) *
      (R₀.card : ℝ) := by
      have hcov_R : (E_cov.card : ℝ) ≤ (E₁₂.card : ℝ) * (R₀.card : ℝ) := by
          exact_mod_cast hcov_le
      calc (c_W / 4) * (R₀.card : ℝ) ^ 3 = (1 / 4 : ℝ) * (c_W * (R₀.card : ℝ) ^ 3) := by
            ring
        _ ≤ (1 / 4 : ℝ) * (E.card : ℝ) := by rw [hE_card]; linarith
        _ ≤ (E_cov.card : ℝ) := hE_cov
        _ ≤ (E₁₂.card : ℝ) * (R₀.card : ℝ) := hcov_R
    exact le_of_mul_le_mul_right (by simpa [pow_succ, mul_assoc] using hcardc_le) hRpos
  -- Contradict `exists_ball_excluding_dense_pair_cover` via `triple_sum_contradiction`.
  have hR₀_201 : (R₀.card : ℝ) ≤ s ^ (2.01 : ℝ) :=
    hR₀_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hC_rpow : ∀ α' : ℝ, α_min ≤ α' →
      C_big * Real.exp (2004 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ α' := by
    intro α' hα'
    have hU : Real.exp (U_exp ^ 5) ≤ s :=
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_right _ _))).trans hs
    exact (mul_exp_s0_le_rpow hαmin_pos hU).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hα')
  have hlogs_C : (Real.log (C_big + 2) + 2) ^ 2 ≤ Real.log s :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogs_ge
  have hcov12 : ∀ e ∈ E₁₂, ∃ z ∈ S₁, e.1 + e.2 - z ∈ ballOn F₁ r₁ := by
    intro e he
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp he
    have hmem := (Finset.mem_filter.mp hp).2
    rw [hpe] at hmem
    obtain ⟨z, hzS, err, herr, hsum⟩ := Finset.mem_add.mp hmem
    exact ⟨z, hzS, by have heq : e.1 + e.2 - z = err := (by rw [← hsum]; abel); rwa [heq]⟩
  exact triple_sum_contradiction hcW hCbig_pos hε₂_pos (le_max_left _ _) (le_max_right _ _)
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (hS₀_ge2.trans hs) hlogs_1000 hlogs_C
    hr₀ hr₀r₁ hF₀F₁ hR₀ hR₀_ge hF₀_le hPack hMmark hMrad hθ hF₁_diff hr₁_le
      hS₁_le
    hE12_sub hE12_ge hcov12 hC_rpow
    (hindep_two (F₀ := F₁) hs_2 hR₀ hR₀ (by omega : 1 ≤ r₁) hR₀_201 hR₀_201)

end RankMin

end TripleSums
