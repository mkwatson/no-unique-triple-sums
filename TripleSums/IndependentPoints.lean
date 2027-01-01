/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.BinaryCover

/-!
We adjoin independent points to the alphabet and use the projection at minimal rank to derive a
contradiction. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section RankMin

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Second half of `minimal_rank_contradiction`: given the regular subsets `S_reg ⊆ S₁` and
`E_reg ⊆ E_good` (opaque to avoid `whnf` blowup), isolate `X₂` via `PackingHalted`, project
`E_reg'` onto `S_reg ×ˢ X₂_iso`, and invoke `exists_ball_excluding_dense_pair_cover`. -/
private lemma minimal_rank_projection_contradiction
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {α : Type*}
    {R₀ X₂ S F₀ S₁ F₁ F_D S_reg :
      Finset G} {r₀ r₁ r1_2 r_D r10 M_mark M_rad K_bin b : ℕ}
    {Ω₁ Ω_cov : Finset α} {val : α → G} {E E_reg : Finset (α × G)}
    {φ : α → G} {N : G → ℕ}
    {a₁ b₀ c₂ c_E C_deg ε_t ε₀ δ_exp η_cap C_big exp_small s θ η_E thresh : ℝ}
    (ha₁ : 1 ≤ a₁) (hc₂ : 0 < c₂) (hcE : 0 < c_E) (hCdeg : 1 ≤ C_deg)
    (hεs_def : δ_exp = ε₀ / 3) (hεs_pos : 0 < δ_exp)
    (hεs_le : δ_exp ≤ ε_t / 60) (hη_def : η_cap = δ_exp / 2)
    (hKbin_ge1 : 1 ≤ K_bin) (hCbig_pos : 0 < C_big)
    (hCbig_deg : 8 * (K_bin : ℝ) * C_deg / c₂ ≤ C_big)
    (hCbig_c2E : 8 * (K_bin : ℝ) / (c₂ * c_E) ≤ C_big)
    (hCbig_cE : 8 * (K_bin : ℝ) / c_E ≤ C_big)
    (hexp_η : exp_small ≤ η_cap) (hexp_7 : exp_small ≤ 7 * ε_t)
    (hlogs_C2 : (Real.log (C_big + 2) + 2) ^ 2 ≤ Real.log s)
    (hs_ge100 : 100 ≤ s) (hη_ub : η_E ≤ η_cap)
    (hΩ₁ : Ω₁.Nonempty) (hX₂ : X₂.Nonempty) (hX₂sub : X₂ ⊆ R₀)
    (hR₀_ge : s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (R₀.card : ℝ))
    (hX₂_ge : c₂ * (R₀.card : ℝ) ≤ (X₂.card : ℝ))
    (hPack : PackingHalted R₀ F₀ r₀ M_mark M_rad θ)
    (hMmark : s ^ (0.97 : ℝ) ≤ (M_mark : ℝ))
    (hMrad : Real.exp ((Real.log s) ^ 2 / 100) ≤ (M_rad : ℝ))
    (hθ : θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hEsub : E ⊆ Ω₁ ×ˢ X₂)
    (hE_ge : c_E * s ^ (-η_E) * (Ω₁.card : ℝ) * (X₂.card : ℝ) ≤ (E.card : ℝ))
    (hdeg : ∀ x₂ ∈ X₂, ((E.filter fun p => p.2 = x₂).card : ℝ) ≤
      C_deg * (E.card : ℝ) / (X₂.card : ℝ))
    (hS_le : (S.card : ℝ) ≤ s ^ (2 + b₀))
    (hcovS : ∀ p ∈ E, ∃ z ∈ S, val p.1 + p.2 - z ∈ ballOn F₀ r₀)
    (hC_rpow : ∀ α' : ℝ, exp_small ≤ α' →
      C_big * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ α')
    (hC_only : ∀ α' : ℝ, exp_small ≤ α' → C_big ≤ s ^ α')
    (hRad_K : (s ^ (2 * a₁ + 8)) ^ K_bin ≤ Real.exp ((Real.log s) ^ 2 / 100))
    (hb_ge10 : 10 ≤ b) (hdone : 10 * ε_t < (b : ℝ) * δ_exp)
    (hF₀F₁ : F₀ ⊆ F₁) (hr₀r₁ : r₀ ≤ r₁) (hF₀FD : F₀ ⊆ F_D)
    (hr1_2 : r1_2 = 2 * r₁) (hr10 : r10 = 10 * r_D)
    (hFD_F₀_97 : ((F_D \ F₀).card : ℝ) ≤ s ^ (0.97 : ℝ))
    (hr21_le : ((21 * r_D : ℕ) : ℝ) ≤ (s ^ (2 * a₁ + 8)) ^ (K_bin - (b - 1)) * (r₀ : ℝ))
    (hS₁_card : (S₁.card : ℝ) ≤ s ^ (b₀ + (b : ℝ) * δ_exp))
    (hthresh_eq : thresh = (Ω₁.card : ℝ) / s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp))
    (hN_eq : ∀ u : G, N u = (Ω_cov.filter fun ω => φ ω = u).card)
    (hSreg_sub : S_reg ⊆ S₁)
    (hSreg_nb : ∀ w₁ ∈ S_reg, (S_reg.filter fun u =>
      u - w₁ ∈ ballOn F_D (10 * r_D)).card ≤
      Nat.floor (s ^ (3 * ε₀)))
    (hSreg_Nlt : ∀ u ∈ S_reg, (N u : ℝ) < thresh)
    (hEreg_sub : E_reg ⊆ E)
    (hEreg_ge : (1 / (4 * (K_bin : ℝ))) * (E.card : ℝ) ≤ (E_reg.card : ℝ))
    (hEreg_Ω : ∀ p ∈ E_reg, p.1 ∈ Ω_cov)
    (hEreg_φ : ∀ p ∈ E_reg, φ p.1 ∈ S_reg)
    (hφ_err : ∀ ω ∈ Ω_cov, val ω - φ ω ∈ ballOn F₁ r₁)
    (hcontra_441 : ∀ {W₁' W₂' : Finset G} {S' : Finset G} {E' : Finset (G × G)},
      W₁' ⊆ S₁ → W₂' ⊆ X₂ → E' ⊆ W₁' ×ˢ W₂' →
      (∀ w₁ ∈ W₁', (W₁'.filter fun u => u - w₁ ∈ ballOn F_D (10 * r_D)).card ≤
        Nat.floor (s ^ (3 * ε₀))) →
      (∀ w₂ ∈ W₂', (W₂'.filter fun v => v - w₂ ∈ ballOn F_D (10 * r_D)).card ≤
        Nat.floor (s ^ (3 * ε₀))) →
      s ^ (-ε₀) * (S₁.card : ℝ) * (X₂.card : ℝ) ≤ (E'.card : ℝ) →
      (S'.card : ℝ) ≤ s ^ (-ε_t) * (S₁.card : ℝ) * (X₂.card : ℝ) →
      ¬ (∀ e ∈ E', ∃ z ∈ S', e.1 + e.2 - z ∈ ballOn F₁ r1_2)) :
    False := by
  classical
  have hs_pos : 0 < s := by linarith only [hs_ge100]
  have hs_ge1 : (1 : ℝ) ≤ s := by linarith only [hs_ge100]
  have hε₀_pos : 0 < ε₀ := by linarith only [hεs_def, hεs_pos]
  let rest := R₀.filter fun x => ∃ y ∈ R₀, y ≠ x ∧ x - y ∈ ballOn F_D r10
  have hcrowded_le : (rest.card : ℝ) ≤ θ * (R₀.card : ℝ) := by
    have hFnew_le : (F_D \ F₀).card ≤ M_mark := by exact_mod_cast hFD_F₀_97.trans hMmark
    have hr10_le : r10 ≤ M_rad * r₀ := by
      have hr10_le' : (r10 : ℝ) ≤ ((21 * r_D : ℕ) : ℝ) := by
          exact_mod_cast (by omega : r10 ≤ 21 * r_D)
      have hs_le : (s ^ (2 * a₁ + 8)) ^ (K_bin - (b - 1)) ≤ (s ^ (2 * a₁ + 8)) ^ K_bin :=
        pow_le_pow_right₀ (Real.one_le_rpow hs_ge1 (by linarith only [ha₁])) (Nat.sub_le _ _)
      have hr10_le'' : (r10 : ℝ) ≤ (M_rad : ℝ) * (r₀ : ℝ) :=
        hr10_le'.trans (hr21_le.trans (mul_le_mul_of_nonneg_right
          ((hs_le.trans hRad_K).trans hMrad) (Nat.cast_nonneg _)))
      exact_mod_cast hr10_le''
    have hsub : rest ⊆ R₀.filter fun x => ∃ y ∈ R₀, y ≠ x ∧
        x - y ∈ ballOn (F₀ ∪ (F_D \ F₀)) (M_rad * r₀) := by
      intro x hx
      obtain ⟨hxR, y, hyR, hyx, hdiff⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxR, y, hyR, hyx, ballOn_mono ?_ hr10_le hdiff⟩
      rw [Finset.union_sdiff_of_subset hF₀FD]
    exact (by exact_mod_cast Finset.card_le_card hsub : (rest.card : ℝ) ≤ _).trans
      (hPack (F_D \ F₀) hFnew_le)
  let X₂_iso := X₂ \ rest
  let E_reg' := E_reg.filter fun p => p.2 ∈ X₂_iso
  have hEreg'_ge : (c_E / (8 * (K_bin : ℝ))) * s ^ (-η_E) * (Ω₁.card : ℝ) *
      (X₂.card : ℝ) ≤
      (E_reg'.card : ℝ) := by
    have hbad_card : ((E_reg \ E_reg').card : ℝ) ≤
        (1 / (8 * (K_bin : ℝ))) * (E.card : ℝ) := by
      have hsub_fib : E_reg \ E_reg' ⊆ E.filter fun p => p.2 ∈ rest ∩ X₂ := by
        intro p hp
        obtain ⟨hpR, hpN⟩ := Finset.mem_sdiff.mp hp
        have hpE : p ∈ E := hEreg_sub hpR
        have hp2 : p.2 ∈ X₂ := (Finset.mem_product.mp (hEsub hpE)).2
        have hp2B : p.2 ∈ rest := by
          by_contra hnb
          exact hpN (Finset.mem_filter.mpr ⟨hpR, Finset.mem_sdiff.mpr ⟨hp2, hnb⟩⟩)
        exact Finset.mem_filter.mpr ⟨hpE, Finset.mem_inter.mpr ⟨hp2B, hp2⟩⟩
      have hfib_sum := Finset.card_eq_sum_card_fiberwise
        (f := Prod.snd) (s := E.filter fun p => p.2 ∈ rest ∩ X₂) (t := rest ∩ X₂)
        (fun p hp => (Finset.mem_filter.mp hp).2)
      have hcardE_le : ((E_reg \ E_reg').card : ℝ) ≤
          (rest.card : ℝ) * (C_deg * (E.card : ℝ) / (X₂.card : ℝ)) := by
        have hle1 : ((E_reg \ E_reg').card : ℝ) ≤
            ((E.filter fun p => p.2 ∈ rest ∩ X₂).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_fib
        rw [hfib_sum, Nat.cast_sum] at hle1
        have hle2 : ∑ x₂ ∈ rest ∩ X₂,
            (((E.filter fun p => p.2 ∈ rest ∩ X₂).filter fun p => p.2 = x₂).card : ℝ) ≤
            ∑ _x₂ ∈ rest ∩ X₂, (C_deg * (E.card : ℝ) / (X₂.card : ℝ)) := by
          refine Finset.sum_le_sum fun x₂ hx₂ => ?_
          have hsub_x : ((E.filter fun p => p.2 ∈ rest ∩ X₂).filter fun p => p.2 = x₂) ⊆
              E.filter fun p => p.2 = x₂ :=
            Finset.filter_subset_filter _ (Finset.filter_subset _ _)
          exact (by exact_mod_cast Finset.card_le_card hsub_x :
            (_ : ℝ) ≤ ((E.filter fun p => p.2 = x₂).card : ℝ)).trans
              (hdeg x₂ (Finset.mem_inter.mp hx₂).2)
        have hle3 : ((rest ∩ X₂).card : ℝ) ≤ (rest.card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_left
        calc ((E_reg \ E_reg').card : ℝ)
            ≤ ((rest ∩ X₂).card : ℝ) * (C_deg * (E.card : ℝ) / (X₂.card : ℝ)) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using hle1.trans hle2
          _ ≤ (rest.card : ℝ) * (C_deg * (E.card : ℝ) / (X₂.card : ℝ)) :=
              mul_le_mul_of_nonneg_right hle3 (by positivity)
      have hθ_small : θ ≤ c₂ / (8 * (K_bin : ℝ) * C_deg) := by
        have hC1 : 1 ≤ Real.log (C_big + 2) + 2 := by
          have := Real.log_nonneg (by linarith only [hCbig_pos] : (1 : ℝ) ≤ C_big + 2)
          linarith only [this]
        have hpow : (Real.log (C_big + 2) + 2) ≤ (Real.log s) ^ ((3 : ℝ) / 5) := by
          have hlogC_le : ((Real.log (C_big + 2) + 2) ^ 2) ^ ((3 : ℝ) / 5) ≤
              (Real.log s) ^ ((3 : ℝ) / 5) :=
            Real.rpow_le_rpow (by positivity) hlogs_C2 (by norm_num)
          have hlogC_le' : (Real.log (C_big + 2) + 2) ≤
              ((Real.log (C_big + 2) + 2) ^ 2) ^ ((3 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hC1])]
            calc (Real.log (C_big + 2) + 2)
                = (Real.log (C_big + 2) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (Real.log (C_big + 2) + 2) ^ ((2 : ℕ) * ((3 : ℝ) / 5)) :=
                  Real.rpow_le_rpow_of_exponent_le hC1 (by norm_num)
          exact hlogC_le'.trans hlogC_le
        have h2s0 : 8 * (K_bin : ℝ) * C_deg / c₂ ≤
            Real.exp (2 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
          calc 8 * (K_bin : ℝ) * C_deg / c₂ ≤ C_big + 2 := by linarith only [hCbig_deg]
            _ = Real.exp (Real.log (C_big + 2)) :=
                (Real.exp_log (by linarith only [hCbig_pos])).symm
            _ ≤ Real.exp (2 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
                Real.exp_le_exp.mpr (by linarith only [hpow, hC1])
        have hexp_inv : Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
            c₂ / (8 * (K_bin : ℝ) * C_deg) := by
          rw [neg_mul, Real.exp_neg, ← one_div]
          have hpos_d : 0 < 8 * (K_bin : ℝ) * C_deg / c₂ := by positivity
          simpa [one_div_div] using one_div_le_one_div_of_le hpos_d h2s0
        exact hθ.trans hexp_inv
      have hX₂_pos : (0 : ℝ) < (X₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX₂)
      have hR₀_over_X₂ : (R₀.card : ℝ) / (X₂.card : ℝ) ≤ 1 / c₂ := by
        rw [div_le_div_iff₀ hX₂_pos hc₂, one_mul, mul_comm]; exact hX₂_ge
      calc ((E_reg \ E_reg').card : ℝ)
          ≤ (θ * (R₀.card : ℝ)) * (C_deg * (E.card : ℝ) / (X₂.card : ℝ)) :=
            hcardE_le.trans (mul_le_mul_of_nonneg_right hcrowded_le (by positivity))
        _ = θ * ((R₀.card : ℝ) / (X₂.card : ℝ)) * (C_deg * (E.card : ℝ)) := by ring
        _ ≤ (c₂ / (8 * (K_bin : ℝ) * C_deg)) * (1 / c₂) * (C_deg * (E.card : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hθ_small hR₀_over_X₂ (by positivity) (by positivity)) (by positivity)
        _ = (1 / (8 * (K_bin : ℝ))) * (E.card : ℝ) := by
            have hK0 : (K_bin : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
            have hCd0 : C_deg ≠ 0 := by linarith only [hCdeg]
            field_simp [hc₂.ne', hK0, hCd0]
    have hadd : (E_reg.card : ℝ) = (E_reg'.card : ℝ) + ((E_reg \ E_reg').card : ℝ) := by
      have : E_reg.card = E_reg'.card + (E_reg \ E_reg').card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      exact_mod_cast this
    have hcardK_le : (1 / (8 * (K_bin : ℝ))) * (E.card : ℝ) ≤ (E_reg'.card : ℝ) := by
      have hKpos : (0 : ℝ) < (K_bin : ℝ) := Nat.cast_pos.mpr (by omega)
      have hhalf : (1 / (4 * (K_bin : ℝ))) * (E.card : ℝ) =
          2 * ((1 / (8 * (K_bin : ℝ))) * (E.card : ℝ)) := by field_simp; ring
      linarith only [hEreg_ge, hbad_card, hadd, hhalf]
    have hmul : (1 / (8 * (K_bin : ℝ))) *
        (c_E * s ^ (-η_E) * (Ω₁.card : ℝ) * (X₂.card : ℝ)) ≤
        (1 / (8 * (K_bin : ℝ))) * (E.card : ℝ) :=
      mul_le_mul_of_nonneg_left hE_ge (by positivity)
    calc (c_E / (8 * (K_bin : ℝ))) * s ^ (-η_E) * (Ω₁.card : ℝ) * (X₂.card : ℝ)
        = (1 / (8 * (K_bin : ℝ))) *
          (c_E * s ^ (-η_E) * (Ω₁.card : ℝ) * (X₂.card : ℝ)) := by ring
      _ ≤ (1 / (8 * (K_bin : ℝ))) * (E.card : ℝ) := hmul
      _ ≤ (E_reg'.card : ℝ) := hcardK_le
  let E_proj := E_reg'.image fun p => (φ p.1, p.2)
  have hEproj_sub : E_proj ⊆ S_reg ×ˢ X₂_iso := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpR, hpI⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨hEreg_φ p hpR, hpI⟩
  have hEproj_ge : (c_E / (8 * (K_bin : ℝ))) * s ^ (-η_E) *
      s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) * (X₂.card : ℝ) ≤ (E_proj.card : ℝ) := by
    have hfib_sum : (E_reg'.card : ℝ) ≤ (E_proj.card : ℝ) * thresh := by
      have hcardE_mem : E_reg'.card = ∑ q ∈ E_proj, (E_reg'.filter fun p => (φ p.1,
        p.2) = q).card :=
        Finset.card_eq_sum_card_fiberwise fun p hp => Finset.mem_image_of_mem _ hp
      have h1R : (E_reg'.card : ℝ) =
          ∑ q ∈ E_proj, ((E_reg'.filter fun p => (φ p.1, p.2) = q).card : ℝ) := by
        exact_mod_cast hcardE_mem
      rw [h1R]
      calc ∑ q ∈ E_proj, ((E_reg'.filter fun p => (φ p.1, p.2) = q).card : ℝ)
          ≤ ∑ _q ∈ E_proj, thresh := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq1 : q.1 ∈ S_reg := (Finset.mem_product.mp (hEproj_sub hq)).1
            have hN_lt : (N q.1 : ℝ) < thresh := hSreg_Nlt q.1 hq1
            have hfib_le : (E_reg'.filter fun p => (φ p.1, p.2) = q).card ≤ N q.1 := by
              have hinj : Set.InjOn Prod.fst
                  (E_reg'.filter fun p => (φ p.1, p.2) = q : Set (α × G)) := by
                intro p₁ hp₁ p₂ hp₂ hfst
                have hfilter := congrArg Prod.snd (Finset.mem_filter.mp hp₁).2
                have hfilter' := congrArg Prod.snd (Finset.mem_filter.mp hp₂).2
                exact Prod.ext hfst (hfilter.trans hfilter'.symm)
              have hsub_N : (E_reg'.filter fun p => (φ p.1, p.2) = q).image Prod.fst ⊆
                  Ω_cov.filter fun ω => φ ω = q.1 := by
                intro ω hω
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hω
                obtain ⟨hpR', hpeq⟩ := Finset.mem_filter.mp hp
                exact Finset.mem_filter.mpr
                  ⟨hEreg_Ω p (Finset.mem_filter.mp hpR').1, congrArg Prod.fst hpeq⟩
              rw [hN_eq, ← Finset.card_image_of_injOn hinj]
              exact Finset.card_le_card hsub_N
            exact (by exact_mod_cast hfib_le : (_ : ℝ) ≤ (N q.1 : ℝ)).trans hN_lt.le
        _ = (E_proj.card : ℝ) * thresh := by rw [Finset.sum_const, nsmul_eq_mul]
    have hΩpos : (0 : ℝ) < (Ω₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ₁)
    have hpow_pos : (0 : ℝ) < s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) :=
      Real.rpow_pos_of_pos hs_pos _
    have hcardc_le : (c_E / (8 * (K_bin : ℝ))) * s ^ (-η_E) * (Ω₁.card :
      ℝ) * (X₂.card : ℝ) ≤
        (E_proj.card : ℝ) * ((Ω₁.card : ℝ) / s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp)) :=
      hEreg'_ge.trans (hthresh_eq ▸ hfib_sum)
    have hr10_le'' : ((c_E / (8 * (K_bin : ℝ))) * s ^ (-η_E) *
          s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) * (X₂.card : ℝ)) *
        ((Ω₁.card : ℝ) / s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp)) ≤
        (E_proj.card : ℝ) * ((Ω₁.card : ℝ) / s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp)) :=
          by
      have heq : ((c_E / (8 * (K_bin : ℝ))) * s ^ (-η_E) *
            s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) * (X₂.card : ℝ)) *
          ((Ω₁.card : ℝ) / s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp)) =
          (c_E / (8 * (K_bin : ℝ))) * s ^ (-η_E) * (Ω₁.card : ℝ) * (X₂.card : ℝ) := by
        field_simp [hpow_pos.ne']
      rwa [heq]
    exact le_of_mul_le_mul_right hr10_le'' (div_pos hΩpos hpow_pos)
  have hX2iso_sub : X₂_iso ⊆ X₂ := Finset.sdiff_subset
  have hnb2 : ∀ w₂ ∈ X₂_iso, (X₂_iso.filter fun v =>
      v - w₂ ∈ ballOn F_D (10 * r_D)).card ≤
      Nat.floor (s ^ (3 * ε₀)) := by
    intro w₂ hw₂
    have hsub1 : (X₂_iso.filter fun v => v - w₂ ∈ ballOn F_D (10 * r_D)) ⊆ {w₂} := by
      intro v hv
      obtain ⟨hvI, hdiff⟩ := Finset.mem_filter.mp hv
      rw [Finset.mem_singleton]
      by_contra hne
      have hwB : w₂ ∈ rest := Finset.mem_filter.mpr
        ⟨hX₂sub (hX2iso_sub hw₂), v, hX₂sub (hX2iso_sub hvI), hne, by
          have := neg_mem_ballOn hdiff; rwa [neg_sub, ← hr10] at this⟩
      exact (Finset.mem_sdiff.mp hw₂).2 hwB
    have h1le : 1 ≤ Nat.floor (s ^ (3 * ε₀)) :=
      Nat.le_floor
        (by simpa using Real.one_le_rpow hs_ge1 (by linarith only [hε₀_pos] : (0 : ℝ) ≤
        3 * ε₀))
    exact (Finset.card_le_card hsub1).trans (by simpa using h1le)
  have hEproj_dens : s ^ (-ε₀) * (S₁.card : ℝ) * (X₂.card : ℝ) ≤ (E_proj.card : ℝ) :=
      by
    have hC_ge : 8 * (K_bin : ℝ) / c_E ≤ s ^ η_cap := hCbig_cE.trans (hC_only η_cap hexp_η)
    have hinv : s ^ (-η_cap) ≤ c_E / (8 * (K_bin : ℝ)) := by
      rw [Real.rpow_neg hs_pos.le, ← one_div]
      simpa [one_div_div] using one_div_le_one_div_of_le (by positivity : 0 < 8 * (K_bin : ℝ) /
        c_E) hC_ge
    have hη_exp : s ^ (-δ_exp) ≤ s ^ (-η_cap) * s ^ (-η_E) := by
      rw [← Real.rpow_add hs_pos]
      exact Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith only [hη_def, hη_ub])
    have hexp : -ε₀ + (b₀ + (b : ℝ) * δ_exp) =
        -δ_exp + (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) := by
      have hsub : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
      rw [hsub, hεs_def]; ring
    calc s ^ (-ε₀) * (S₁.card : ℝ) * (X₂.card : ℝ)
        ≤ s ^ (-ε₀) * s ^ (b₀ + (b : ℝ) * δ_exp) * (X₂.card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hS₁_card (by positivity)) (Nat.cast_nonneg _)
      _ = s ^ (-ε₀ + (b₀ + (b : ℝ) * δ_exp)) * (X₂.card : ℝ) := by
          rw [← Real.rpow_add hs_pos]
      _ = s ^ (-δ_exp) * s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) * (X₂.card : ℝ) := by
          rw [hexp, Real.rpow_add hs_pos]
      _ ≤ (s ^ (-η_cap) * s ^ (-η_E)) * s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) *
          (X₂.card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hη_exp (by positivity)) (Nat.cast_nonneg _)
      _ ≤ ((c_E / (8 * (K_bin : ℝ))) * s ^ (-η_E)) *
            s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) * (X₂.card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hinv (by positivity)) (by positivity)) (Nat.cast_nonneg _)
      _ ≤ (E_proj.card : ℝ) := hEproj_ge
  have hS_small : (S.card : ℝ) ≤ s ^ (-ε_t) * (S₁.card : ℝ) * (X₂.card : ℝ) := by
    have hprod_ge : (E_proj.card : ℝ) ≤ (S₁.card : ℝ) * (X₂.card : ℝ) := by
      have hsub : E_proj ⊆ S₁ ×ˢ X₂ :=
        hEproj_sub.trans (Finset.product_subset_product hSreg_sub hX2iso_sub)
      have hc : (E_proj.card : ℝ) ≤ ((S₁ ×ˢ X₂).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      simpa [Finset.card_product] using hc
    have hε_le : 8 * ε_t ≤ ((b - 2 : ℕ) : ℝ) * δ_exp - η_E := by
      have hsub : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
      rw [hsub]; linarith only [hdone, hεs_le, hη_def, hη_ub, hεs_pos]
    have hC_ge : 8 * (K_bin : ℝ) / (c₂ * c_E) *
        Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ (7 * ε_t) :=
      (mul_le_mul_of_nonneg_right hCbig_c2E (Real.exp_pos _).le).trans (hC_rpow (7 * ε_t) hexp_7)
    have hX₂_lb : c₂ * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        (X₂.card : ℝ) := by
      calc c₂ * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))
          = c₂ * (s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) := by ring
        _ ≤ c₂ * (R₀.card : ℝ) := mul_le_mul_of_nonneg_left hR₀_ge hc₂.le
        _ ≤ (X₂.card : ℝ) := hX₂_ge
    have hSX : s ^ (2 + b₀ + ε_t) ≤ (S₁.card : ℝ) * (X₂.card : ℝ) := by
      have hr10_le' : s ^ (2 + b₀ + ε_t) * (8 * (K_bin : ℝ) / (c₂ * c_E) *
          Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5))) ≤ s ^ (2 + b₀ + 8 * ε_t) := by
        calc s ^ (2 + b₀ + ε_t) * (8 * (K_bin : ℝ) / (c₂ * c_E) *
              Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)))
            ≤ s ^ (2 + b₀ + ε_t) * s ^ (7 * ε_t) :=
              mul_le_mul_of_nonneg_left hC_ge (by positivity)
          _ = s ^ (2 + b₀ + 8 * ε_t) := by rw [← Real.rpow_add hs_pos]; congr 1; ring
      have hs_le : s ^ (2 + b₀ + 8 * ε_t) ≤
          s ^ (2 + b₀ + (((b - 2 : ℕ) : ℝ) * δ_exp - η_E)) :=
        Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith only [hε_le])
      have hr10_le'' : (c_E / (8 * (K_bin : ℝ))) * s ^ (-η_E) *
          s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) *
          (c₂ * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) ≤
          (S₁.card : ℝ) * (X₂.card : ℝ) :=
        (mul_le_mul_of_nonneg_left hX₂_lb (by positivity)).trans (hEproj_ge.trans hprod_ge)
      have hexp_cancel : Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) *
          Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) = 1 := by
        rw [← Real.exp_add]; simp
      have hrw : s ^ (2 + b₀ + (((b - 2 : ℕ) : ℝ) * δ_exp - η_E)) =
          s ^ (-η_E) * s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) * s ^ (2 : ℝ) := by
        rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]; congr 1; ring
      have hpos_fac : 0 < 8 * (K_bin : ℝ) / (c₂ * c_E) *
          Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) := by positivity
      have hmul_eq : ((c_E / (8 * (K_bin : ℝ))) * s ^ (-η_E) *
          s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) *
          (c₂ * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)))) *
          (8 * (K_bin : ℝ) / (c₂ * c_E) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5))) =
          s ^ (2 + b₀ + (((b - 2 : ℕ) : ℝ) * δ_exp - η_E)) := by
        rw [hrw]
        have hK0 : (K_bin : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
        calc ((c_E / (8 * (K_bin : ℝ))) * s ^ (-η_E) *
            s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) *
              (c₂ * s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)))) *
              (8 * (K_bin : ℝ) / (c₂ * c_E) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)))
            = (c_E / (8 * (K_bin : ℝ)) * c₂ * (8 * (K_bin : ℝ) / (c₂ * c_E))) *
              (Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) *
                Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) *
              (s ^ (-η_E) * s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) * s ^ (2 : ℝ)) := by
                ring
          _ = s ^ (-η_E) * s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) * s ^ (2 : ℝ) := by
              rw [hexp_cancel]; field_simp [hc₂.ne', hcE.ne', hK0]
      exact le_of_mul_le_mul_right ((hr10_le'.trans hs_le).trans (hmul_eq ▸
        mul_le_mul_of_nonneg_right hr10_le'' hpos_fac.le)) hpos_fac
    calc (S.card : ℝ) ≤ s ^ (2 + b₀) := hS_le
      _ = s ^ (-ε_t) * s ^ (2 + b₀ + ε_t) := by rw [← Real.rpow_add hs_pos]; congr 1; ring
      _ ≤ s ^ (-ε_t) * ((S₁.card : ℝ) * (X₂.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hSX (by positivity)
      _ = s ^ (-ε_t) * (S₁.card : ℝ) * (X₂.card : ℝ) := by ring
  have hcov_proj : ∀ e ∈ E_proj, ∃ z ∈ S, e.1 + e.2 - z ∈ ballOn F₁ r1_2 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hpR : p ∈ E_reg := (Finset.mem_filter.mp hp).1
    obtain ⟨z, hzS, hzerr⟩ := hcovS p (hEreg_sub hpR)
    refine ⟨z, hzS, ?_⟩
    have hballOn_mem : val p.1 + p.2 - z ∈ ballOn F₁ r₁ :=
        ballOn_mono hF₀F₁ hr₀r₁ hzerr
    have hballOn_mem' : φ p.1 - val p.1 ∈ ballOn F₁ r₁ := by
      simpa [neg_sub] using neg_mem_ballOn (hφ_err p.1 (hEreg_Ω p hpR))
    have hsum := add_mem_ballOn hballOn_mem hballOn_mem'
    have hr_eq : r₁ + r₁ = r1_2 := by omega
    rw [hr_eq] at hsum
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsum
  exact hcontra_441 hSreg_sub hX2iso_sub hEproj_sub hSreg_nb hnb2 hEproj_dens hS_small hcov_proj

/-- Inductive contradiction step of `linear_threshold_rank_min_rpow`: if the minimal index `b`
satisfies `10 * ε_t < b * δ_exp`, the pair cover contradicts
`exists_ball_excluding_dense_pair_cover` with parameters `(a₁ + 2, 2.01, ε_t)`. -/
lemma minimal_rank_contradiction
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {α : Type*}
    {R₀ X₂ S F₀ S₁ F₁ : Finset G} {r₀ r₁ M_mark M_rad K_bin b : ℕ}
    {Ω₁ : Finset α} {val : α → G} {E : Finset (α × G)}
    {a₁ b₀ c₂ c_E C_deg ε_t ε₀ δ_exp η_cap C_big exp_small s θ η_E : ℝ}
    (ha₁ : 1 ≤ a₁) (hc₂ : 0 < c₂) (hcE : 0 < c_E) (hCdeg : 1 ≤ C_deg)
    (hεt : 0 < ε_t) (hεs_def : δ_exp = ε₀ / 3) (hεs_pos : 0 < δ_exp)
    (hεs_le : δ_exp ≤ ε_t / 60) (hη_def : η_cap = δ_exp / 2)
    (hKbin_ge1 : 1 ≤ K_bin) (hKbin_le : (K_bin : ℝ) * δ_exp ≤ a₁ - b₀ + 2)
    (hCbig_pos : 0 < C_big)
    (hCbig_deg : 8 * (K_bin : ℝ) * C_deg / c₂ ≤ C_big)
    (hCbig_c2E : 8 * (K_bin : ℝ) / (c₂ * c_E) ≤ C_big)
    (hCbig_cE : 8 * (K_bin : ℝ) / c_E ≤ C_big)
    (hCbig_K : (K_bin : ℝ) ≤ C_big) (hCbig_100 : 100 ≤ C_big)
    (hexp_001 : exp_small ≤
      0.01) (hexp_η : exp_small ≤ η_cap) (hexp_7 : exp_small ≤ 7 * ε_t)
    (hlogs_C2 : (Real.log (C_big + 2) + 2) ^ 2 ≤ Real.log s)
    (hs_ge100 : 100 ≤ s) (hr₀ : 1 ≤ r₀) (hη_ub : η_E ≤ η_cap)
    (hΩ₁ : Ω₁.Nonempty) (hX₂ : X₂.Nonempty) (hX₂sub : X₂ ⊆ R₀)
    (hR₀_ge : s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (R₀.card : ℝ))
    (hR₀_le : (R₀.card : ℝ) ≤ s ^ (2 : ℝ))
    (hX₂_ge : c₂ * (R₀.card : ℝ) ≤ (X₂.card : ℝ))
    (hF₀_le : (F₀.card : ℝ) ≤ s ^ (2 : ℝ))
    (hPack : PackingHalted R₀ F₀ r₀ M_mark M_rad θ)
    (hMmark : s ^ (0.97 : ℝ) ≤ (M_mark : ℝ))
    (hMrad : Real.exp ((Real.log s) ^ 2 / 100) ≤ (M_rad : ℝ))
    (hθ : θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hEsub : E ⊆ Ω₁ ×ˢ X₂)
    (hE_ge : c_E * s ^ (-η_E) * (Ω₁.card : ℝ) * (X₂.card : ℝ) ≤ (E.card : ℝ))
    (hdeg : ∀ x₂ ∈ X₂, ((E.filter fun p => p.2 = x₂).card : ℝ) ≤
      C_deg * (E.card : ℝ) / (X₂.card : ℝ))
    (hS_le : (S.card : ℝ) ≤ s ^ (2 + b₀))
    (hcovS : ∀ p ∈ E, ∃ z ∈ S, val p.1 + p.2 - z ∈ ballOn F₀ r₀)
    (hC_rpow : ∀ α' : ℝ, exp_small ≤ α' →
      C_big * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ α')
    (hC_only : ∀ α' : ℝ, exp_small ≤ α' → C_big ≤ s ^ α')
    (hRad_K : (s ^ (2 * a₁ + 8)) ^ K_bin ≤ Real.exp ((Real.log s) ^ 2 / 100))
    (hb_le : b ≤ K_bin) (hdone : 10 * ε_t < (b : ℝ) * δ_exp)
    (hF₀F₁ : F₀ ⊆ F₁) (hr₀r₁ : r₀ ≤ r₁)
    (hF₁_diff : ((F₁ \ F₀).card : ℝ) ≤ ((K_bin - b : ℕ) : ℝ) * s ^ (0.96 : ℝ))
    (hr₁_le : (r₁ : ℝ) ≤ (s ^ (2 * a₁ + 8)) ^ (K_bin - b) * (r₀ : ℝ))
    (hS₁_card : (S₁.card : ℝ) ≤ s ^ (b₀ + (b : ℝ) * δ_exp))
    (hE_cov : ((1 / 4 : ℝ) + (b : ℝ) / (4 * (K_bin : ℝ))) * (E.card : ℝ) ≤
      ((E.filter fun p => val p.1 ∈ S₁ + ballOn F₁ r₁).card : ℝ))
    (hb_min : ¬ ∃ (S' F' : Finset G) (r' : ℕ),
      F₀ ⊆ F' ∧ r₀ ≤ r' ∧
      ((F' \ F₀).card : ℝ) ≤ ((K_bin - (b - 1) : ℕ) : ℝ) * s ^ (0.96 : ℝ) ∧
      (r' : ℝ) ≤ (s ^ (2 * a₁ + 8)) ^ (K_bin - (b - 1)) * (r₀ : ℝ) ∧
      (S'.card : ℝ) ≤ s ^ (b₀ + ((b - 1 : ℕ) : ℝ) * δ_exp) ∧
      ((1 / 4 : ℝ) + ((b - 1 : ℕ) : ℝ) / (4 * (K_bin : ℝ))) * (E.card : ℝ) ≤
        ((E.filter fun p => val p.1 ∈ S' + ballOn F' r').card : ℝ))
    (hindep : ∀ {W₁ W₂ F' : Finset G} {r' : ℕ},
      W₁.Nonempty → W₂.Nonempty → 1 ≤ r' →
      (W₁.card : ℝ) ≤ s ^ (a₁ + 2) → (W₂.card : ℝ) ≤ s ^ (2.01 : ℝ) →
      ∃ (F_D : Finset G) (r_D : ℕ),
        F' ⊆ F_D ∧ r' ≤ r_D ∧
        ((F_D \ F').card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
        (r_D : ℝ) ≤ (F'.card : ℝ) + s ^ (2 * (a₁ + 2) + 2) * (r' : ℝ) ∧
        ∀ {W₁' W₂' : Finset G} {S' : Finset G} {E' : Finset (G × G)},
          W₁' ⊆ W₁ → W₂' ⊆ W₂ → E' ⊆ W₁' ×ˢ W₂' →
          (∀ w₁ ∈ W₁', (W₁'.filter fun u =>
            u - w₁ ∈ ballOn F_D (10 * r_D)).card ≤
            Nat.floor (s ^ (3 * ε₀))) →
          (∀ w₂ ∈ W₂', (W₂'.filter fun v =>
            v - w₂ ∈ ballOn F_D (10 * r_D)).card ≤
            Nat.floor (s ^ (3 * ε₀))) →
          s ^ (-ε₀) * (W₁.card : ℝ) * (W₂.card : ℝ) ≤ (E'.card : ℝ) →
          (S'.card : ℝ) ≤ s ^ (-ε_t) * (W₁.card : ℝ) * (W₂.card : ℝ) →
          ¬ (∀ e ∈ E', ∃ z ∈ S', e.1 + e.2 - z ∈ ballOn F' r')) :
    False := by
  classical
  have hs_pos : 0 < s := by linarith only [hs_ge100]
  have hs_ge1 : (1 : ℝ) ≤ s := by linarith only [hs_ge100]
  have hb_ge10 : 10 ≤ b := by
    by_contra hlt; push Not at hlt
    have hbR : (b : ℝ) ≤ 9 := by exact_mod_cast (by omega : b ≤ 9)
    have hmul : (b : ℝ) * δ_exp ≤ 9 * (ε_t / 60) :=
      mul_le_mul hbR hεs_le hεs_pos.le (by norm_num)
    linarith only [hdone, hmul, hεt]
  have hE_pos : (0 : ℝ) < (E.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (mul_pos (mul_pos hcE (Real.rpow_pos_of_pos hs_pos _))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ₁)))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hX₂))) hE_ge
  let E_good := E.filter fun p => val p.1 ∈ S₁ + ballOn F₁ r₁
  have hEgood_ne : E_good.Nonempty := by
    rw [← Finset.card_pos]
    have hpos : (0 : ℝ) < (E_good.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by positivity) hE_pos) hE_cov
    exact_mod_cast hpos
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨p, hp⟩ := hEgood_ne
    obtain ⟨u, huS, _, _, _⟩ := Finset.mem_add.mp (Finset.mem_filter.mp hp).2
    exact ⟨u, huS⟩
  have hS₁_max : (S₁.card : ℝ) ≤ s ^ (a₁ + 2) :=
    hS₁_card.trans (Real.rpow_le_rpow_of_exponent_le hs_ge1 (by
      have hbK : (b : ℝ) * δ_exp ≤ (K_bin : ℝ) * δ_exp :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hb_le) hεs_pos.le
      linarith only [hbK, hKbin_le]))
  have hX₂_max : (X₂.card : ℝ) ≤ s ^ (2.01 : ℝ) := by
    have hcardX₂_le : (X₂.card : ℝ) ≤ (R₀.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hX₂sub
    exact hcardX₂_le.trans (hR₀_le.trans (Real.rpow_le_rpow_of_exponent_le
      hs_ge1 (by norm_num)))
  obtain ⟨r1_2, hr1_2⟩ : ∃ r1_2 : ℕ, r1_2 = 2 * r₁ := ⟨2 * r₁, rfl⟩
  have hr1_2_pos : 1 ≤ r1_2 := by omega
  obtain ⟨F_D, r_D, hF₁FD, hr12_rD, hFD_diff, hrD_le, hcontra_441⟩ :=
    hindep (F' := F₁) hS₁_ne hX₂ hr1_2_pos hS₁_max hX₂_max
  have hr₁_le_rD : r₁ ≤ r_D := by omega
  have hF₀FD : F₀ ⊆ F_D := hF₀F₁.trans hF₁FD
  have hFD_F₀ : ((F_D \ F₀).card : ℝ) ≤
      ((K_bin - (b - 1) : ℕ) : ℝ) * s ^ (0.96 : ℝ) := by
    have hsub : F_D \ F₀ ⊆ (F_D \ F₁) ∪ (F₁ \ F₀) := by
      intro x hx; obtain ⟨hxD, hx0⟩ := Finset.mem_sdiff.mp hx
      by_cases hx1 : x ∈ F₁
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx1, hx0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxD, hx1⟩)
    have hcard : ((F_D \ F₀).card : ℝ) ≤
        ((F_D \ F₁).card : ℝ) + ((F₁ \ F₀).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hnat : (K_bin - (b - 1) : ℕ) = (K_bin - b) + 1 := by omega
    rw [hnat]; push_cast; linarith only [hcard, hFD_diff, hF₁_diff]
  have hFD_F₀_97 : ((F_D \ F₀).card : ℝ) ≤ s ^ (0.97 : ℝ) := by
    have hKb : ((K_bin - (b - 1) : ℕ) : ℝ) ≤ C_big :=
      (by exact_mod_cast Nat.sub_le K_bin (b - 1) : _ ≤ (K_bin : ℝ)).trans hCbig_K
    calc ((F_D \ F₀).card : ℝ) ≤ ((K_bin - (b - 1) : ℕ) : ℝ) * s ^ (0.96 : ℝ) :=
        hFD_F₀
      _ ≤ s ^ (0.01 : ℝ) * s ^ (0.96 : ℝ) :=
          mul_le_mul_of_nonneg_right (hKb.trans (hC_only 0.01 hexp_001)) (by positivity)
      _ = s ^ (0.97 : ℝ) := by rw [← Real.rpow_add hs_pos]; norm_num
  have hr21_le : ((21 * r_D : ℕ) : ℝ) ≤
      (s ^ (2 * a₁ + 8)) ^ (K_bin - (b - 1)) * (r₀ : ℝ) := by
    have hF₁_tot : (F₁.card : ℝ) ≤ 2 * s ^ (2 : ℝ) := by
      have hcardF₁_eq : F₁.card = F₀.card + (F₁ \ F₀).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hF₀F₁]
      have h1R : (F₁.card : ℝ) = (F₀.card : ℝ) + ((F₁ \ F₀).card : ℝ) := by
          exact_mod_cast hcardF₁_eq
      have hcardF₁_le : ((F₁ \ F₀).card : ℝ) ≤ s ^ (0.97 : ℝ) := by
        have hKb : ((K_bin - b : ℕ) : ℝ) ≤ C_big :=
          (by exact_mod_cast Nat.sub_le K_bin b : _ ≤ (K_bin : ℝ)).trans hCbig_K
        calc ((F₁ \ F₀).card : ℝ) ≤ ((K_bin - b : ℕ) : ℝ) * s ^ (0.96 : ℝ) :=
            hF₁_diff
          _ ≤ s ^ (0.01 : ℝ) * s ^ (0.96 : ℝ) :=
              mul_le_mul_of_nonneg_right (hKb.trans (hC_only 0.01 hexp_001)) (by positivity)
          _ = s ^ (0.97 : ℝ) := by rw [← Real.rpow_add hs_pos]; norm_num
      have hs_le : s ^ (0.97 : ℝ) ≤ s ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
      linarith only [h1R, hF₀_le, hcardF₁_le, hs_le]
    have hr1_ge1 : (1 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (hr₀.trans hr₀r₁)
    have h2s2 : 2 * s ^ (2 : ℝ) ≤ 2 * (s ^ (2 * a₁ + 6) * (r₁ : ℝ)) := by
      have hs_le' : s ^ (2 : ℝ) ≤ s ^ (2 * a₁ + 6) :=
        Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith only [ha₁])
      have hnn : 0 ≤ s ^ (2 * a₁ + 6) := (Real.rpow_pos_of_pos hs_pos _).le
      have hs_le'' : s ^ (2 : ℝ) ≤ s ^ (2 * a₁ + 6) * (r₁ : ℝ) :=
        hs_le'.trans (le_mul_of_one_le_right hnn hr1_ge1)
      linarith only [hs_le'']
    have hconst_le : (84 : ℝ) ≤ s ^ (2 : ℝ) := by
      have : (84 : ℝ) ≤ s ^ (2 : ℕ) := by nlinarith only [hs_ge100]
      simpa [Real.rpow_natCast] using this
    have hstep_r : (21 : ℝ) * (r_D : ℝ) ≤ s ^ (2 * a₁ + 8) * (r₁ : ℝ) := by
      have hexp_eq : 2 * (a₁ + 2) + 2 = 2 * a₁ + 6 := by ring
      have hmul_eq : s ^ (2 * (a₁ + 2) + 2) * (r1_2 : ℝ) =
          2 * (s ^ (2 * a₁ + 6) * (r₁ : ℝ)) := by
        rw [hexp_eq, hr1_2]; push_cast; ring
      have hrD_le' : (r_D : ℝ) ≤ (F₁.card : ℝ) + 2 * (s ^ (2 * a₁ + 6) * (r₁ : ℝ)) :=
          by
        rwa [hmul_eq] at hrD_le
      have hr_le : (21 : ℝ) * (r_D : ℝ) ≤ 84 * (s ^ (2 * a₁ + 6) * (r₁ : ℝ)) := by
        linarith only [hrD_le', hF₁_tot, h2s2]
      calc (21 : ℝ) * (r_D : ℝ)
          ≤ 84 * (s ^ (2 * a₁ + 6) * (r₁ : ℝ)) := hr_le
        _ ≤ s ^ (2 : ℝ) * (s ^ (2 * a₁ + 6) * (r₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right hconst_le (by positivity)
        _ = (s ^ (2 : ℝ) * s ^ (2 * a₁ + 6)) * (r₁ : ℝ) := by ring
        _ = s ^ (2 * a₁ + 8) * (r₁ : ℝ) := by
            rw [← Real.rpow_add hs_pos]; congr 2; ring
    have hnat : K_bin - (b - 1) = (K_bin - b) + 1 := by omega
    rw [hnat, pow_succ']; push_cast
    calc (21 : ℝ) * (r_D : ℝ) ≤ s ^ (2 * a₁ + 8) * (r₁ : ℝ) := hstep_r
      _ ≤ s ^ (2 * a₁ + 8) * ((s ^ (2 * a₁ + 8)) ^ (K_bin - b) * (r₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hr₁_le (by positivity)
      _ = s ^ (2 * a₁ + 8) * (s ^ (2 * a₁ + 8)) ^ (K_bin - b) * (r₀ : ℝ) := by ring
  obtain ⟨r10, hr10⟩ : ∃ r10 : ℕ, r10 = 10 * r_D := ⟨10 * r_D, rfl⟩
  obtain ⟨r21, hr21⟩ : ∃ r21 : ℕ, r21 = 21 * r_D := ⟨21 * r_D, rfl⟩
  let M_nb : ℕ := Nat.floor (s ^ (3 * ε₀))
  let S_heavy :=
      S₁.filter fun u => M_nb < (S₁.filter fun v => v - u ∈ ballOn F_D r10).card
  let S_low := S₁ \ S_heavy
  obtain ⟨S'_heavy, hSh_sub, hSh_cov, hSh_card⟩ := maximal_separated_cover (W := S₁)
    (F := F_D) (r := r10) (M := M_nb)
    (fun w hw => (Finset.mem_filter.mp hw).2)
  have hSh_bound : (S'_heavy.card : ℝ) ≤ s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) := by
    have hlt : s ^ (3 * ε₀) < (M_nb : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : (S'_heavy.card : ℝ) * s ^ (3 * ε₀) ≤ (S₁.card : ℝ) := by
      have hcardS_le : (S'_heavy.card : ℝ) * ((M_nb : ℝ) + 1) ≤ (S₁.card : ℝ) := by
          exact_mod_cast hSh_card
      exact (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hcardS_le
    have hdiv : (S'_heavy.card : ℝ) ≤ (S₁.card : ℝ) / s ^ (3 * ε₀) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hs_pos _)).mpr hmul
    have hexp : b₀ + (b : ℝ) * δ_exp - 3 * ε₀ ≤ b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp :=
        by
      have hsub : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
      rw [hsub]; linarith only [hεs_def, hεs_pos]
    calc (S'_heavy.card : ℝ) ≤ s ^ (b₀ + (b : ℝ) * δ_exp) / s ^ (3 * ε₀) :=
          hdiv.trans (div_le_div_of_nonneg_right hS₁_card (by positivity))
      _ = s ^ (b₀ + (b : ℝ) * δ_exp - 3 * ε₀) := (Real.rpow_sub hs_pos _ _).symm
      _ ≤ s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 hexp
  let Ω_cov := Ω₁.filter fun ω => val ω ∈ S₁ + ballOn F₁ r₁
  have hpick : ∀ ω ∈ Ω_cov, ∃ u ∈ S₁, val ω - u ∈ ballOn F₁ r₁ := by
    intro ω hω
    obtain ⟨u, hu, e, he, hsum⟩ := Finset.mem_add.mp (Finset.mem_filter.mp hω).2
    exact ⟨u, hu, by have heq : val ω - u = e := (by rw [← hsum]; abel); rwa [heq]⟩
  let φ (ω : α) : G := if h : ω ∈ Ω_cov then (hpick ω h).choose else 0
  have hφ_mem : ∀ ω ∈ Ω_cov, φ ω ∈ S₁ ∧ val ω - φ ω ∈ ballOn F₁ r₁ :=
      fun ω hω => by
    simp only [φ, dite_eq_left hω]; exact (hpick ω hω).choose_spec
  let N (u : G) : ℕ := (Ω_cov.filter fun ω => φ ω = u).card
  let thresh : ℝ := (Ω₁.card : ℝ) / s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp)
  let S_super := S_low.filter fun u => thresh ≤ (N u : ℝ)
  have hSsup_bound : (S_super.card : ℝ) ≤ s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) := by
    have hdisj : Set.PairwiseDisjoint (S_super : Set G) fun u => Ω_cov.filter fun ω =>
        φ ω = u := by
      intro u₁ _ u₂ _ hne
      exact disjoint_left.mpr fun ω hcardX₂_le hcardF₁_le =>
        hne ((Finset.mem_filter.mp hcardX₂_le).2.symm.trans (Finset.mem_filter.mp hcardF₁_le).2)
    have hsum_le : (∑ u ∈ S_super, N u) ≤ Ω₁.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card fun ω hω => by
        obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp hω
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hsum_ge : (S_super.card : ℝ) * thresh ≤ (Ω₁.card : ℝ) := by
      calc (S_super.card : ℝ) * thresh
          = ∑ _u ∈ S_super, thresh := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ S_super, (N u : ℝ) := Finset.sum_le_sum fun u hu =>
            (Finset.mem_filter.mp hu).2
        _ ≤ (Ω₁.card : ℝ) := by exact_mod_cast hsum_le
    have hΩpos : (0 : ℝ) < (Ω₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ₁)
    have hpow_pos : (0 : ℝ) < s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) :=
      Real.rpow_pos_of_pos hs_pos _
    dsimp only [thresh] at hsum_ge
    rw [mul_div_assoc', div_le_iff₀ hpow_pos, mul_comm (Ω₁.card : ℝ)] at hsum_ge
    exact le_of_mul_le_mul_right hsum_ge hΩpos
  let S_next := S'_heavy ∪ S_super
  have hSnext_card : (S_next.card : ℝ) ≤ s ^ (b₀ + ((b - 1 : ℕ) : ℝ) * δ_exp) := by
    have hu : (S_next.card : ℝ) ≤ (S'_heavy.card : ℝ) + (S_super.card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have h2s : (2 : ℝ) ≤ s ^ δ_exp :=
      (by linarith only [hCbig_100] : (2 : ℝ) ≤ C_big).trans
        (hC_only δ_exp (hexp_η.trans (by linarith only [hη_def, hεs_pos])))
    have hexp_eq : b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp + δ_exp =
        b₀ + ((b - 1 : ℕ) : ℝ) * δ_exp := by
      have hb_eq : ((b - 2 : ℕ) : ℝ) + 1 = ((b - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (b - 2) + 1 = b - 1)
      rw [← hb_eq]; ring
    calc (S_next.card : ℝ) ≤ 2 * s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) := by
          linarith only [hu, hSh_bound, hSsup_bound]
      _ ≤ s ^ δ_exp * s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp) :=
          mul_le_mul_of_nonneg_right h2s (by positivity)
      _ = s ^ (b₀ + ((b - 2 : ℕ) : ℝ) * δ_exp + δ_exp) := by
          rw [mul_comm, ← Real.rpow_add hs_pos]
      _ = s ^ (b₀ + ((b - 1 : ℕ) : ℝ) * δ_exp) := by rw [hexp_eq]
  have hcov_next_lt :
      ((E.filter fun p => val p.1 ∈ S_next + ballOn F_D r21).card : ℝ) <
        ((1 / 4 : ℝ) + ((b - 1 : ℕ) : ℝ) / (4 * (K_bin : ℝ))) * (E.card : ℝ) := by
    by_contra hge; push Not at hge
    exact hb_min ⟨S_next, F_D, r21, hF₀FD, by omega, hFD_F₀, hr21 ▸ hr21_le, hSnext_card,
      hge⟩
  let S_reg := S_low \ S_super
  let E_reg := E_good.filter fun p => φ p.1 ∈ S_reg
  have hEgood_split : E_good \ E_reg ⊆ E.filter fun p =>
      val p.1 ∈ S_next + ballOn F_D r21 := by
    intro p hp
    obtain ⟨hpG, hpNR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpE, hpval⟩ := Finset.mem_filter.mp hpG
    have hpΩ : p.1 ∈ Ω_cov :=
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hEsub hpE)).1, hpval⟩
    obtain ⟨hφS, hφerr⟩ := hφ_mem p.1 hpΩ
    have hnot_reg : φ p.1 ∉ S_reg := fun h => hpNR (Finset.mem_filter.mpr ⟨hpG, h⟩)
    refine Finset.mem_filter.mpr ⟨hpE, ?_⟩
    have hφerrD : val p.1 - φ p.1 ∈ ballOn F_D r_D :=
      ballOn_mono hF₁FD hr₁_le_rD hφerr
    by_cases hH : φ p.1 ∈ S_heavy
    · obtain ⟨u, hu, e, he, hsum⟩ := Finset.mem_add.mp (hSh_cov hH)
      refine Finset.mem_add.mpr ⟨u, Finset.mem_union_left _ hu, e + (val p.1 - φ p.1), ?_, ?_⟩
      · have hsum_b := add_mem_ballOn he hφerrD
        have hr_eq : 2 * r10 + r_D = r21 := by omega
        rwa [hr_eq] at hsum_b
      · rw [← add_assoc, hsum]; abel
    · have hL : φ p.1 ∈ S_low := Finset.mem_sdiff.mpr ⟨hφS, hH⟩
      have hSup : φ p.1 ∈ S_super := by
        by_contra hns; exact hnot_reg (Finset.mem_sdiff.mpr ⟨hL, hns⟩)
      refine Finset.mem_add.mpr ⟨φ p.1, Finset.mem_union_right _ hSup, val p.1 - φ p.1,
        ballOn_mono Subset.rfl (by omega) hφerrD, by abel⟩
  have hEreg_ge : (1 / (4 * (K_bin : ℝ))) * (E.card : ℝ) ≤ (E_reg.card : ℝ) := by
    have hsub_le : ((E_good \ E_reg).card : ℝ) ≤
        ((E.filter fun p => val p.1 ∈ S_next + ballOn F_D r21).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hEgood_split
    have hadd : (E_good.card : ℝ) = (E_reg.card : ℝ) + ((E_good \ E_reg).card : ℝ) := by
      have : E_good.card = E_reg.card + (E_good \ E_reg).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      exact_mod_cast this
    have hb1 : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by exact_mod_cast (by omega : b - 1 + 1 = b)
    have hdiff_eq : ((1 / 4 : ℝ) + (b : ℝ) / (4 * (K_bin : ℝ))) -
        ((1 / 4 : ℝ) + ((b - 1 : ℕ) : ℝ) / (4 * (K_bin : ℝ))) = 1 / (4 * (K_bin : ℝ)) :=
          by
      rw [← hb1]; ring
    have hdiff_mul : (((1 / 4 : ℝ) + (b : ℝ) / (4 * (K_bin : ℝ))) -
        ((1 / 4 : ℝ) + ((b - 1 : ℕ) : ℝ) / (4 * (K_bin : ℝ)))) * (E.card : ℝ) =
        (1 / (4 * (K_bin : ℝ))) * (E.card : ℝ) := by rw [hdiff_eq]
    linarith only [hE_cov, hcov_next_lt, hsub_le, hadd, hdiff_mul]
  have hSreg_sub : S_reg ⊆ S₁ := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hnb1 : ∀ w₁ ∈ S_reg, (S_reg.filter fun u =>
      u - w₁ ∈ ballOn F_D (10 * r_D)).card ≤
      Nat.floor (s ^ (3 * ε₀)) := by
    intro w₁ hw₁
    have hwL : w₁ ∈ S_low := (Finset.mem_sdiff.mp hw₁).1
    have hnotH := (Finset.mem_sdiff.mp hwL).2
    simp only [S_heavy, Finset.mem_filter, (Finset.mem_sdiff.mp hwL).1, true_and, not_lt] at hnotH
    refine (Finset.card_le_card fun u hu => ?_).trans hnotH
    obtain ⟨huR, hdiff⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hSreg_sub huR, hr10.symm ▸ hdiff⟩
  have hSreg_Nlt : ∀ u ∈ S_reg, (N u : ℝ) < thresh := fun u hu => by
    have hnot := (Finset.mem_sdiff.mp hu).2
    simp only [S_super, Finset.mem_filter, (Finset.mem_sdiff.mp hu).1, true_and, not_le] at hnot
    exact hnot
  exact minimal_rank_projection_contradiction ha₁ hc₂ hcE hCdeg hεs_def
    hεs_pos hεs_le hη_def
    hKbin_ge1 hCbig_pos hCbig_deg hCbig_c2E hCbig_cE hexp_η hexp_7 hlogs_C2 hs_ge100 hη_ub
    hΩ₁ hX₂ hX₂sub hR₀_ge hX₂_ge hPack hMmark hMrad hθ hEsub hE_ge hdeg hS_le hcovS
    hC_rpow hC_only hRad_K hb_ge10 hdone hF₀F₁ hr₀r₁ hF₀FD hr1_2 hr10 hFD_F₀_97 hr21_le
    hS₁_card rfl (fun _ => rfl) hSreg_sub hnb1 hSreg_Nlt
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hEreg_ge
    (fun p hp => by
      have hpG := (Finset.mem_filter.mp hp).1
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_product.mp (hEsub (Finset.mem_filter.mp hpG).1)).1,
          (Finset.mem_filter.mp hpG).2⟩)
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun ω hω => (hφ_mem ω hω).2) hcontra_441

end RankMin

end TripleSums
