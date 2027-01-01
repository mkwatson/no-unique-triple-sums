/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.OccupiedCoordinates
public import TripleSums.CoordinateSplit
public import TripleSums.BinaryReduction

/-!
We distinguish the two ways an output coordinate can leave its cluster and apply the
corresponding fibre estimates. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- One robustness step along coordinate `i : Fin 3` of a dense triple set `W ⊆ X^3`: isolates
`X_iso ⊆ X ⊆ R_S` via `PackingHalted`, maps `W_iso` bijectively into `X_iso × (R_S × R_S)`,
  and
invokes `finitary_robustness` to align `(leftPoint, rightPoint)` with `(letter, witness)`. -/
lemma refine_triple_fibres (c_W : ℝ) (hcW : 0 < c_W) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R_S X V'_raw V_c V_w F₀ marks : Finset G} {r₀ radius M_mark M_rad : ℕ}
        {i : Fin 3} {θ s : ℝ} {W : Finset (G × G × G)},
        S₀ ≤ s → R_S.Nonempty → X ⊆ R_S →
        V'_raw.Nonempty → V_c.Nonempty → V_w.Nonempty →
        F₀ ⊆ marks → 1 ≤ r₀ → r₀ ≤ radius →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
        s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R_S.card : ℝ) →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
        (V'_raw.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
        (V_c.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
        (V_w.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
        s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
        s ^ (20 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        ∀ (leftPoint rightPoint : G → G) (letter witness : G × G × G → G),
          (∀ ω ∈ W, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X) →
          c_W * (R_S.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
          (∀ x ∈ X, leftPoint x ∈ V'_raw ∧ rightPoint x ∈ V'_raw ∧
            x - (leftPoint x + rightPoint x) ∈ ballOn marks radius) →
          (∀ ω ∈ W, letter ω ∈ V_c ∧ witness ω ∈ V_w ∧
            tripleCoord i ω - (letter ω + witness ω) ∈ ballOn marks radius) →
          ∃ (F_rob : Finset G) (r_rob : ℕ) (W_rob : Finset (G × G × G)) (swapped : Bool),
            marks ⊆ F_rob ∧ radius ≤ r_rob ∧
            ((F_rob \ marks).card : ℝ) ≤ s ^ (0.3 : ℝ) ∧
            (r_rob : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) ∧
            W_rob ⊆ W ∧
            (c_W / 64) * (R_S.card : ℝ) ^ 3 ≤ (W_rob.card : ℝ) ∧
            ∀ ω ∈ W_rob,
              (if swapped then rightPoint (tripleCoord i ω) else leftPoint (tripleCoord i ω)) -
                letter ω ∈
                ballOn F_rob r_rob ∧
              (if swapped then leftPoint (tripleCoord i ω) else rightPoint (tripleCoord i ω)) -
                witness ω ∈
                ballOn F_rob r_rob := by
  obtain ⟨S_r, hSr2, hrob⟩ := finitary_robustness (c_W / 2) (by positivity)
  let L_thr : ℝ :=
      max (max ((10 : ℝ) ^ (25 : ℕ)) (Real.log S_r)) ((Real.log (4 / c_W + 2) + 2) ^ 2)
  refine ⟨Real.exp L_thr, by
    have hconst_le' : (2 : ℝ) ≤ L_thr :=
      (by norm_num : (2 : ℝ) ≤
        (10 : ℝ) ^ (25 : ℕ)).trans ((le_max_left _ _).trans (le_max_left _ _))
    have := Real.add_one_le_exp L_thr; linarith, ?_⟩
  intro G _ _ R_S X V'_raw V_c V_w F₀ marks r₀ radius M_mark M_rad i θ s W
    hs hRSne hXsub hV'ne hVcne hVwne hF0cur hr0 hr0c hPack hRS_ge hRS_le hV'le hVcle hVwle
    hMmark hFcur_bud hMrad hθ leftPoint rightPoint letter witness hWsub hWdens hyz hcw
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hlogs : L_thr ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hlogs)
  have hs_r : S_r ≤ s := by
    have hlogS_le : Real.log S_r ≤ Real.log s :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hlogs)
    exact (Real.log_le_log_iff (by linarith) hs0).mp hlogS_le
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  -- Isolate `X_iso ⊆ X` at radius `2 * radius`.
  let crowded := X.filter fun x => ∃ y ∈ R_S, y ≠ x ∧ x - y ∈ ballOn marks (2 * radius)
  let X_iso := X \ crowded
  have hXiso_sub : X_iso ⊆ R_S := Finset.sdiff_subset.trans hXsub
  have hiso : ∀ x ∈ X_iso, ∀ y ∈ X_iso, x - y ∈ ballOn marks (2 * radius) → x = y :=
      by
    intro x hx y hy hdiff
    by_contra hne
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hx).1, y, hXiso_sub hy, Ne.symm hne, hdiff⟩)
  have hXbad_le : (crowded.card : ℝ) ≤ θ * (R_S.card : ℝ) := by
    have hFm : (marks \ F₀).card ≤ M_mark := by
      have : ((marks \ F₀).card : ℝ) ≤ (M_mark : ℝ) := by
        linarith only [hFcur_bud, Nat.cast_nonneg (α := ℝ) M_mark]
      exact_mod_cast this
    have h2r : 2 * radius ≤ M_rad * r₀ := by
      have h2s : (2 : ℝ) ≤ s ^ (20 : ℝ) := by
        have hconst_le : (2 : ℝ) ≤ Real.log s := by norm_num at hlogs25; linarith
        exact hconst_le.trans (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
      have hradius_le : ((2 * radius : ℕ) : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact (mul_le_mul_of_nonneg_right h2s (Nat.cast_nonneg _)).trans hMrad
      exact_mod_cast hradius_le
    have hsub : crowded ⊆ R_S.filter fun x => ∃ y ∈ R_S, y ≠ x ∧
        x - y ∈ ballOn (F₀ ∪ (marks \ F₀)) (M_rad * r₀) := by
      intro x hx; obtain ⟨hxX, y, hyS, hne, hdiff⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hXsub hxX, y, hyS, hne,
        ballOn_mono (by rw [Finset.union_sdiff_of_subset hF0cur]) h2r hdiff⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (crowded.card : ℝ) ≤ _).trans
      (hPack (marks \ F₀) hFm)
  -- Restrict `W` to `W_iso := {ω ∈ W : tripleCoord i ω ∈ X_iso}`.
  let W_iso := W.filter fun ω => tripleCoord i ω ∈ X_iso
  have hWiso_sub : W_iso ⊆ W := Finset.filter_subset _ _
  have hθ_half : θ ≤ c_W / 2 := by
    have hsq : (Real.log (4 / c_W + 2) + 2) ^ 2 ≤ Real.log s := (le_max_right _ _).trans hlogs
    have hnn : 0 ≤ Real.log (4 / c_W + 2) + 2 := by
      have hpos4 : 0 < 4 / c_W := by positivity
      have : 0 ≤ Real.log (4 / c_W + 2) := Real.log_nonneg (by linarith)
      linarith
    have hsqrt : Real.log (4 / c_W + 2) + 2 ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact (Real.le_sqrt hnn hlogs_pos.le).mpr hsq
    have hpow : (Real.log s) ^ ((1 : ℝ) / 2) ≤ (Real.log s) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num at hlogs25; linarith) (by norm_num)
    have h4c : 4 / c_W ≤ Real.exp (2 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
      calc 4 / c_W ≤ 4 / c_W + 2 := by linarith
        _ = Real.exp (Real.log (4 / c_W + 2)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (2 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
            Real.exp_le_exp.mpr (by linarith only [hsqrt, hpow, hnn])
    have hinv : Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ c_W / 4 := by
      rw [show (-2 : ℝ) * (Real.log s) ^ ((3 : ℝ) / 5) =
        -(2 * (Real.log s) ^ ((3 : ℝ) / 5)) by ring,
        Real.exp_neg, ← one_div]
      simpa [one_div_div] using one_div_le_one_div_of_le (by positivity : 0 < 4 / c_W) h4c
    linarith only [hθ, hinv, hcW]
  -- Bijection `φ : G × G × G ≃ G × (G × G)` splitting out coordinate `i`.
  let φ (ω : G × G × G) : G × (G × G) :=
    (tripleCoord i ω, (tripleCoord (otherCoords i).1 ω, tripleCoord (otherCoords i).2 ω))
  let ψ (p : G × (G × G)) : G × G × G :=
    match i with
    | 0 => (p.1, p.2.1, p.2.2)
    | 1 => (p.2.1, p.1, p.2.2)
    | 2 => (p.2.1, p.2.2, p.1)
  have hψφ : ∀ ω, ψ (φ ω) = ω := fun ⟨a, b, c⟩ => by fin_cases i <;> rfl
  have hφψ : ∀ p, φ (ψ p) = p := fun ⟨x, y, z⟩ => by fin_cases i <;> rfl
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hψφ
  have hWiso_ge : (c_W / 2) * (R_S.card : ℝ) ^ 3 ≤ (W_iso.card : ℝ) := by
    have hdrop_sub : (W \ W_iso).image φ ⊆ crowded ×ˢ (R_S ×ˢ R_S) := fun p hp => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hωW, hnot⟩ := Finset.mem_sdiff.mp hω
      have hm := hWsub ω hωW
      have hxi : tripleCoord i ω ∈ X := tripleCoord_mem hm i
      have hxbad : tripleCoord i ω ∈ crowded := by
        by_contra hb
        exact hnot (Finset.mem_filter.mpr ⟨hωW, Finset.mem_sdiff.mpr ⟨hxi, hb⟩⟩)
      exact Finset.mem_product.mpr ⟨hxbad, Finset.mem_product.mpr
        ⟨hXsub (tripleCoord_mem hm (otherCoords i).1),
         hXsub (tripleCoord_mem hm (otherCoords i).2)⟩⟩
    have hdrop_card : ((W \ W_iso).card : ℝ) ≤ θ * (R_S.card : ℝ) ^ 3 := by
      have hnat : (W \ W_iso).card ≤ crowded.card * (R_S.card * R_S.card) := by
        rw [← Finset.card_image_of_injective _ hφ_inj]
        exact (Finset.card_le_card hdrop_sub).trans (by simp [Finset.card_product])
      have hR : ((W \ W_iso).card : ℝ) ≤ (crowded.card : ℝ) * (R_S.card : ℝ) ^ 2 := by
        have : ((W \ W_iso).card : ℝ) ≤
            (crowded.card : ℝ) * ((R_S.card : ℝ) * (R_S.card : ℝ)) := by
          exact_mod_cast hnat
        linarith only [this, show (crowded.card : ℝ) * ((R_S.card : ℝ) * (R_S.card : ℝ)) =
          (crowded.card : ℝ) * (R_S.card : ℝ) ^ 2 by ring]
      calc ((W \ W_iso).card : ℝ) ≤ (crowded.card : ℝ) * (R_S.card : ℝ) ^ 2 := hR
        _ ≤ (θ * (R_S.card : ℝ)) * (R_S.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hXbad_le (sq_nonneg _)
        _ = θ * (R_S.card : ℝ) ^ 3 := by ring
    have hadd : (W_iso.card : ℝ) + ((W \ W_iso).card : ℝ) = (W.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hWiso_sub] : W_iso.card + (W \ W_iso).card = W.card)
    have hθR : θ * (R_S.card : ℝ) ^ 3 ≤ (c_W / 2) * (R_S.card : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hθ_half (by positivity)
    linarith only [hadd, hdrop_card, hθR, hWdens]
  let Idx : Finset (G × G) := R_S ×ˢ R_S
  let Ω_obs : Finset (G × (G × G)) := W_iso.image φ
  have hΩ_sub : Ω_obs ⊆ X_iso ×ˢ Idx := fun p hp => by
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hωW, hxi⟩ := Finset.mem_filter.mp hω
    have hm := hWsub ω hωW
    exact Finset.mem_product.mpr ⟨hxi, Finset.mem_product.mpr
      ⟨hXsub (tripleCoord_mem hm (otherCoords i).1),
       hXsub (tripleCoord_mem hm (otherCoords i).2)⟩⟩
  have hΩ_ge : (c_W / 2) * (R_S.card : ℝ) * (Idx.card : ℝ) ≤ (Ω_obs.card : ℝ) := by
    have hcard : Ω_obs.card = W_iso.card := Finset.card_image_of_injective _ hφ_inj
    have hAux_c : (Idx.card : ℝ) = (R_S.card : ℝ) ^ 2 := by
      dsimp only [Idx]; rw [Finset.card_product]; push_cast; ring
    rw [hcard, hAux_c]; linarith only [hWiso_ge,
      show (c_W / 2) * (R_S.card : ℝ) * (R_S.card : ℝ) ^ 2 =
        (c_W / 2) * (R_S.card : ℝ) ^ 3 by ring]
  obtain ⟨F_rob, r_rob, Ω_rob, swapped, hFsub, hr_le, hFdiff, hr_ub, hΩrob_sub, hΩrob_ge,
      hrob_cov⟩ :=
    hrob hs_r hr0 hr0c hF0cur hRSne (hRSne.product hRSne) hXiso_sub hV'ne hV'ne hVcne hVwne
      hRS_ge hRS_le hV'le hV'le hVcle hVwle hPack hMmark hFcur_bud hMrad hθ hiso hΩ_sub hΩ_ge
      (fun p => leftPoint p.1) (fun p => rightPoint p.1) (fun p => letter (ψ p)) (fun
        p => witness (ψ p))
      (fun p hp => by
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
        have hωW := (Finset.mem_filter.mp hω).1
        have hxi := tripleCoord_mem (hWsub ω hωW) i
        rw [hψφ]
        exact ⟨(hyz _ hxi).1, (hyz _ hxi).2.1, (hcw ω hωW).1, (hcw ω hωW).2.1⟩)
      (fun p hp => by
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
        exact (hyz _ (tripleCoord_mem (hWsub ω (Finset.mem_filter.mp hω).1) i)).2.2)
      (fun p hp => by
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
        rw [hψφ]; exact (hcw ω (Finset.mem_filter.mp hω).1).2.2)
  let W_rob : Finset (G × G × G) := Ω_rob.image ψ
  have hψ_inj : Function.Injective ψ := Function.LeftInverse.injective hφψ
  have hWrob_sub : W_rob ⊆ W := fun ω hω => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hω
    obtain ⟨ω', hω', rfl⟩ := Finset.mem_image.mp (hΩrob_sub hp)
    rw [hψφ]; exact (Finset.mem_filter.mp hω').1
  have hWrob_ge : (c_W / 64) * (R_S.card : ℝ) ^ 3 ≤ (W_rob.card : ℝ) := by
    have hcard : W_rob.card = Ω_rob.card := Finset.card_image_of_injective _ hψ_inj
    have hAux_c : (Idx.card : ℝ) = (R_S.card : ℝ) ^ 2 := by
      dsimp only [Idx]; rw [Finset.card_product]; push_cast; ring
    rw [hcard]; rw [hAux_c] at hΩrob_ge
    linarith only [hΩrob_ge,
      show (c_W / 2 / 32) * (R_S.card : ℝ) * (R_S.card : ℝ) ^ 2 =
        (c_W / 64) * (R_S.card : ℝ) ^ 3 by ring]
  refine ⟨F_rob, r_rob, W_rob, swapped, hFsub, hr_le, hFdiff, hr_ub, hWrob_sub, hWrob_ge, ?_⟩
  intro ω hω
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hω
  have hc := hrob_cov p hp
  have hp1 : tripleCoord i (ψ p) = p.1 := congrArg Prod.fst (hφψ p)
  rw [hp1]
  cases swapped <;> simpa using hc

omit [AddCommGroup G] in
/-- Dense-label immediate win: if a dense subset `W_d ⊆ R_S^3` has coordinate `k` covered by
`(V ∪ V_dense) + (V ∪ V_dense) + B_{r_out}(F_out)`, then `W_d.image (tripleCoord k)` has size
at least `c_d * |R_S|`. -/
lemma dense_coord_proj_ge {R_S : Finset G} {W_d : Finset (G × G × G)} {k : Fin 3}
    {c_d : ℝ} (hRSne : R_S.Nonempty)
    (hWsub : ∀ ω ∈ W_d, ω.1 ∈ R_S ∧ ω.2.1 ∈ R_S ∧ ω.2.2 ∈ R_S)
    (hWd_ge : c_d * (R_S.card : ℝ) ^ 3 ≤ (W_d.card : ℝ)) :
    c_d * (R_S.card : ℝ) ≤ ((W_d.image (tripleCoord k)).card : ℝ) := by
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := tripleCoord k) (s := W_d)
    (t := W_d.image (tripleCoord k)) (fun ω hω => Finset.mem_image_of_mem _ hω)
  have hnat : W_d.card ≤ (W_d.image (tripleCoord k)).card * R_S.card ^ 2 := by
    rw [hfib]
    calc ∑ x ∈ W_d.image (tripleCoord k), (W_d.filter fun ω => tripleCoord k ω = x).card
        ≤ ∑ _x ∈ W_d.image (tripleCoord k), R_S.card ^ 2 :=
          Finset.sum_le_sum fun x _ => card_filter_triple_one_coord_le hWsub k x
      _ = (W_d.image (tripleCoord k)).card * R_S.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
  have hR : (W_d.card : ℝ) ≤ ((W_d.image (tripleCoord k)).card : ℝ) * (R_S.card : ℝ) ^ 2 :=
      by
    exact_mod_cast hnat
  have hmul : (c_d * (R_S.card : ℝ)) * (R_S.card : ℝ) ^ 2 ≤
      ((W_d.image (tripleCoord k)).card : ℝ) * (R_S.card : ℝ) ^ 2 := by
    linarith only [hWd_ge, hR,
      show (c_d * (R_S.card : ℝ)) * (R_S.card : ℝ) ^ 2 = c_d * (R_S.card : ℝ) ^ 3 by ring]
  exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hRSpos)

omit [AddCommGroup G] in
/-- Pair projection bound: projecting `W_sp ⊆ X^3` onto two distinct coordinates `(i_a, i_b)`
yields `P ⊆ X ×ˢ X` of size at least `c_sp * |R_S|^2`. -/
lemma sparse_pair_proj_ge {R_S X : Finset G} {W_sp : Finset (G × G × G)}
    {i_a i_b : Fin 3} (hab : i_a ≠ i_b) {c_sp : ℝ} (hRSne : R_S.Nonempty) (hXsub : X ⊆ R_S)
    (hWsub : ∀ ω ∈ W_sp, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X)
    (hW_ge : c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_sp.card : ℝ)) :
    let P := W_sp.image fun ω => (tripleCoord i_a ω, tripleCoord i_b ω)
    P ⊆ X ×ˢ X ∧ c_sp * (R_S.card : ℝ) ^ 2 ≤ (P.card : ℝ) := by
  classical
  intro P
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  refine ⟨fun p hp => by
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨tripleCoord_mem (hWsub ω hω) i_a,
      tripleCoord_mem (hWsub ω hω) i_b⟩, ?_⟩
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun ω : G × G × G => (tripleCoord i_a ω, tripleCoord i_b ω))
    (s := W_sp) (t := P) (fun ω hω => Finset.mem_image_of_mem _ hω)
  have hnat : W_sp.card ≤ P.card * R_S.card := by
    rw [hfib]
    calc ∑ p ∈ P, (W_sp.filter fun ω => (tripleCoord i_a ω, tripleCoord i_b ω) = p).card
        ≤ ∑ _p ∈ P, R_S.card := by
          refine Finset.sum_le_sum fun p _ => ?_
          let Fp := W_sp.filter fun ω => (tripleCoord i_a ω, tripleCoord i_b ω) = p
          have hinj : Set.InjOn (tripleCoord (thirdCoord i_a i_b)) (Fp : Set (G × G × G)) := by
            intro ω₁ hfst ω₂ hsnd hthird
            have e1 := Prod.mk.inj (Finset.mem_filter.mp hfst).2
            have e2 := Prod.mk.inj (Finset.mem_filter.mp hsnd).2
            exact triple_eq_of_three_coords hab (e1.1.trans e2.1.symm) (e1.2.trans e2.2.symm) hthird
          have him : Fp.image (tripleCoord (thirdCoord i_a i_b)) ⊆ R_S := fun x hx => by
            obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
            exact hXsub (tripleCoord_mem (hWsub ω (Finset.mem_filter.mp hω).1) _)
          calc Fp.card = (Fp.image (tripleCoord (thirdCoord i_a i_b))).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ R_S.card := Finset.card_le_card him
      _ = P.card * R_S.card := by rw [Finset.sum_const, smul_eq_mul]
  have hR : (W_sp.card : ℝ) ≤ (P.card : ℝ) * (R_S.card : ℝ) := by exact_mod_cast hnat
  have hmul : (c_sp * (R_S.card : ℝ) ^ 2) * (R_S.card : ℝ) ≤
      (P.card : ℝ) * (R_S.card : ℝ) := by
    linarith only [hW_ge, hR,
      show (c_sp * (R_S.card : ℝ) ^ 2) * (R_S.card : ℝ) = c_sp * (R_S.card : ℝ) ^ 3 by ring]
  exact le_of_mul_le_mul_right hmul hRSpos

omit [AddCommGroup G] in
/-- Cardinality bound for the dense-label alphabet `V_dense`: every vertex in `V_dense` occurs
strictly more than `|R_S| / (s * exp(19.8 * s0))` times across `(leftPoint, rightPoint)` on `X
⊆ R_S`, so `|V_dense| ≤ 2 * s * exp(19.8 * s0)`. -/
lemma card_V_dense_le {R_S X V'_raw : Finset G} {leftPoint rightPoint : G → G} {s s0 : ℝ}
    (hs0 : 0 < s) (hRSne : R_S.Nonempty) (hXsub : X ⊆ R_S) :
    let V_dense := V'_raw.filter fun v =>
      (R_S.card : ℝ) / (s * Real.exp (19.8 * s0)) <
        ((X.filter fun x => leftPoint x = v).card : ℝ) + ((X.filter fun x => rightPoint x =
          v).card : ℝ)
    (V_dense.card : ℝ) ≤ 2 * s * Real.exp (19.8 * s0) := by
  classical
  intro V_dense
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  have hse_pos : 0 < s * Real.exp (19.8 * s0) := by positivity
  have hsum_y : ∑ v ∈ V_dense, (X.filter fun x => leftPoint x = v).card ≤ X.card := by
    have hdis : (V_dense : Set G).PairwiseDisjoint (fun v => X.filter fun x => leftPoint x =
      v) := by
      intro a _ b _ hab
      exact disjoint_left.mpr fun x hmem_left hmem_right =>
        hab ((Finset.mem_filter.mp hmem_left).2.symm.trans (Finset.mem_filter.mp hmem_right).2)
    rw [← Finset.card_biUnion hdis]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hsum_z : ∑ v ∈ V_dense, (X.filter fun x => rightPoint x = v).card ≤ X.card := by
    have hdis : (V_dense : Set G).PairwiseDisjoint (fun v => X.filter fun x => rightPoint x =
      v) := by
      intro a _ b _ hab
      exact disjoint_left.mpr fun x hmem_left hmem_right =>
        hab ((Finset.mem_filter.mp hmem_left).2.symm.trans (Finset.mem_filter.mp hmem_right).2)
    rw [← Finset.card_biUnion hdis]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hsum_tot : ∑ v ∈ V_dense,
      (((X.filter fun x => leftPoint x = v).card : ℝ) + ((X.filter fun x => rightPoint x =
        v).card : ℝ)) ≤
      2 * (R_S.card : ℝ) := by
    rw [Finset.sum_add_distrib]
    have hcardV_mem : (∑ v ∈ V_dense, ((X.filter fun x => leftPoint x = v).card : ℝ)) ≤
        (R_S.card : ℝ) := by
      exact_mod_cast hsum_y.trans (Finset.card_le_card hXsub)
    have hcardV_mem' : (∑ v ∈ V_dense, ((X.filter fun x => rightPoint x = v).card : ℝ)) ≤
        (R_S.card : ℝ) := by
      exact_mod_cast hsum_z.trans (Finset.card_le_card hXsub)
    linarith only [hcardV_mem, hcardV_mem']
  have hlb : (V_dense.card : ℝ) * ((R_S.card : ℝ) / (s * Real.exp (19.8 * s0))) ≤
      ∑ v ∈ V_dense,
        (((X.filter fun x => leftPoint x = v).card : ℝ) + ((X.filter fun x => rightPoint x =
          v).card : ℝ)) :=
          by
    calc _ = ∑ _v ∈ V_dense, ((R_S.card : ℝ) / (s * Real.exp (19.8 * s0))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2.le
  have hmul := mul_le_mul_of_nonneg_right (hlb.trans hsum_tot) hse_pos.le
  have hlhs : (V_dense.card : ℝ) * ((R_S.card : ℝ) / (s * Real.exp (19.8 * s0))) *
      (s * Real.exp (19.8 * s0)) = (V_dense.card : ℝ) * (R_S.card : ℝ) := by
    field_simp [hse_pos.ne']
  have hrhs : 2 * (R_S.card : ℝ) * (s * Real.exp (19.8 * s0)) =
      (2 * s * Real.exp (19.8 * s0)) * (R_S.card : ℝ) := by ring
  rw [hlhs, hrhs] at hmul
  exact le_of_mul_le_mul_right hmul hRSpos

end

section MainTheorem

/-- Runs two robustness steps on `i₁, i₂` and yields the 3-way dense/sparse partition
of `W_r2`. -/
lemma escape_first_output
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {R_S X V V'_raw V_dense S₁ S₂ F₀ F_E F_A F₁ : Finset G}
    {r₀ r_E r_A r₁ M_mark M_rad : ℕ}
    {W₃ W' : Finset (G × G × G)} {i₁ i₂ : Fin 3}
    {C_A C_r c_1 c_r1 c_r2 c_sp θ s : ℝ}
    (hs1 : 1 < s) (hs0 : 0 < s) (hRSpos : (0 : ℝ) < (R_S.card : ℝ))
    (hc_3sp : 3 * c_sp ≤ c_r2)
    (hi12 : i₁ ≠ i₂) (hRSne : R_S.Nonempty) (hXsub : X ⊆ R_S)
    (h0V : (0 : G) ∈
      V) (hV'ne : V'_raw.Nonempty) (hS1_ne : S₁.Nonempty) (hS2_ne : S₂.Nonempty)
    (hF0E : F₀ ⊆ F_E) (hFEA : F_E ⊆ F_A) (hFA1 : F_A ⊆ F₁)
    (hr0 : 1 ≤ r₀) (hr0E : r₀ ≤ r_E) (hrEA : r_E ≤ r_A) (hrA1 : r_A ≤ r₁)
    (hPack : PackingHalted R_S F₀ r₀ M_mark M_rad θ)
    (hRS_ge : s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (R_S.card : ℝ))
    (hRS_le : (R_S.card : ℝ) ≤ s ^ (2 : ℝ))
    (hV_10001 : (V.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hV'_10001 : (V'_raw.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hS1_le : (S₁.card : ℝ) ≤ s ^ (1 + (1 / 10000 : ℝ)))
    (hS2_le : (S₂.card : ℝ) ≤ s ^ (1 + (1 / 10000 : ℝ)))
    (hMmark_985 : s ^ (0.985 : ℝ) ≤ (M_mark : ℝ))
    (hθ : θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hFAdiff : ((F_A \ F_E).card : ℝ) ≤ s ^ (0.98 : ℝ))
    (hF1diff : ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ))
    (hrA_ub : (r_A : ℝ) ≤ s ^ C_A * (r_E : ℝ))
    (hr1_ub : (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ))
    (hW'sub : W' ⊆ W₃) (hW'ge : c_1 * (R_S.card : ℝ) ^ 3 ≤ (W'.card : ℝ))
    (leftPoint rightPoint : G → G) (firstLetter nextLetter leftValue rightValue :
      G × G × G → G)
    (hW3_X : ∀ ω ∈ W₃, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X)
    (hyz : ∀ x ∈ X, leftPoint x ∈ V'_raw ∧ rightPoint x ∈ V'_raw ∧
      x - (leftPoint x + rightPoint x) ∈ ballOn F_E r_E)
    (hc12 : ∀ ω ∈ W₃, firstLetter ω ∈ V ∧ nextLetter ω ∈ V)
    (hw1_spec : ∀ ω ∈ W₃, leftValue ω ∈ S₁ ∧
      tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈ ballOn F_A r_A)
    (hw2_spec : ∀ ω ∈ W₃, rightValue ω ∈ S₂ ∧
      tripleCoord i₂ ω - (nextLetter ω + rightValue ω) ∈ ballOn F_A r_A)
    (hA1_sum : ∀ ω ∈ W', leftValue ω + rightValue ω ∈ R_S + ballOn F₁ r₁)
    (hrob1 :
      ∀ {i : Fin 3} {V_y V_c V_w marks : Finset G} {radius : ℕ} {W : Finset (G × G × G)},
      R_S.Nonempty → X ⊆ R_S → V_y.Nonempty → V_c.Nonempty → V_w.Nonempty →
      F₀ ⊆ marks → 1 ≤ r₀ → r₀ ≤ radius →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
      s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R_S.card : ℝ) →
      (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
      (V_y.card : ℝ) ≤ s ^ (1.0001 : ℝ) → (V_c.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
      (V_w.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
      s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
      s ^ (20 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
      θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
      ∀ (y_g z_g : G → G) (c_g w_g : G × G × G → G),
        (∀ ω ∈ W, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X) →
        c_1 * (R_S.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
        (∀ x ∈ X, y_g x ∈ V_y ∧ z_g x ∈ V_y ∧
          x - (y_g x + z_g x) ∈ ballOn marks radius) →
        (∀ ω ∈ W, c_g ω ∈ V_c ∧ w_g ω ∈ V_w ∧
          tripleCoord i ω - (c_g ω + w_g ω) ∈ ballOn marks radius) →
        ∃ (F_next : Finset G) (r_next : ℕ) (W_next : Finset (G × G × G)) (sw : Bool),
          marks ⊆ F_next ∧ radius ≤ r_next ∧
          ((F_next \ marks).card : ℝ) ≤ s ^ (0.3 : ℝ) ∧
          (r_next : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) ∧
          W_next ⊆ W ∧ c_r1 * (R_S.card : ℝ) ^ 3 ≤ (W_next.card : ℝ) ∧
          ∀ ω ∈ W_next,
            (if sw then z_g (tripleCoord i ω) else y_g (tripleCoord i ω)) - c_g ω ∈
              ballOn F_next r_next ∧
            (if sw then y_g (tripleCoord i ω) else z_g (tripleCoord i ω)) - w_g ω ∈
              ballOn F_next r_next)
    (hrob2 :
      ∀ {i : Fin 3} {V_y V_c V_w marks : Finset G} {radius : ℕ} {W : Finset (G × G × G)},
      R_S.Nonempty → X ⊆ R_S → V_y.Nonempty → V_c.Nonempty → V_w.Nonempty →
      F₀ ⊆ marks → 1 ≤ r₀ → r₀ ≤ radius →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
      s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R_S.card : ℝ) →
      (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
      (V_y.card : ℝ) ≤ s ^ (1.0001 : ℝ) → (V_c.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
      (V_w.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
      s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
      s ^ (20 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
      θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
      ∀ (y_g z_g : G → G) (c_g w_g : G × G × G → G),
        (∀ ω ∈ W, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X) →
        c_r1 * (R_S.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
        (∀ x ∈ X, y_g x ∈ V_y ∧ z_g x ∈ V_y ∧
          x - (y_g x + z_g x) ∈ ballOn marks radius) →
        (∀ ω ∈ W, c_g ω ∈ V_c ∧ w_g ω ∈ V_w ∧
          tripleCoord i ω - (c_g ω + w_g ω) ∈ ballOn marks radius) →
        ∃ (F_next : Finset G) (r_next : ℕ) (W_next : Finset (G × G × G)) (sw : Bool),
          marks ⊆ F_next ∧ radius ≤ r_next ∧
          ((F_next \ marks).card : ℝ) ≤ s ^ (0.3 : ℝ) ∧
          (r_next : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) ∧
          W_next ⊆ W ∧ c_r2 * (R_S.card : ℝ) ^ 3 ≤ (W_next.card : ℝ) ∧
          ∀ ω ∈ W_next,
            (if sw then z_g (tripleCoord i ω) else y_g (tripleCoord i ω)) - c_g ω ∈
              ballOn F_next r_next ∧
            (if sw then y_g (tripleCoord i ω) else z_g (tripleCoord i ω)) - w_g ω ∈
              ballOn F_next r_next)
    (hmid_ok : ∀ (F_m : Finset G) (r_m : ℕ), F_E ⊆ F_m → r_E ≤ r_m →
      ((F_m \ F_E).card : ℝ) ≤ 4 * s ^ (0.98 : ℝ) →
      (r_m : ℝ) ≤ s ^ (C_A + 50) * (r_E : ℝ) →
      (F_m.card : ℝ) ≤ s ^ (2 : ℝ) ∧
      ((F_m \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) ∧
      Real.exp ((Real.log s) ^ 2 / 20) * (r_m : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) ∧
      s ^ (20 : ℝ) * (r_m : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ))
    (hfinish_dense : ∀ {k : Fin 3} {F_lab : Finset G} {r_lab : ℕ} {W_d : Finset (G × G × G)},
      F_E ⊆ F_lab → r_E ≤ r_lab →
      ((F_lab \ F_E).card : ℝ) ≤ 4 * s ^ (0.98 : ℝ) →
      (r_lab : ℝ) ≤ s ^ (C_A + 50) * (r_E : ℝ) →
      W_d ⊆ W₃ → c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_d.card : ℝ) →
      (∀ ω ∈ W_d, tripleCoord k ω ∈
        (V ∪ V_dense) + (V ∪ V_dense) + ballOn F_lab (2 * r_lab)) →
      ∃ (V_add F_out : Finset G) (r_out : ℕ),
        F_E ⊆ F_out ∧ r_E ≤ r_out ∧
        (V_add.card : ℝ) ≤ s * Real.exp (20.5 * (Real.log s) ^ ((3 : ℝ) / 5)) ∧
        ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) ∧
        (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) ∧
        (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
          ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ))
    (hfinish_sparse : ∀ {i_a i_b : Fin 3} (_ : i_a ≠ i_b)
      {F_lab : Finset G} {r_lab : ℕ} {W_sp : Finset (G × G × G)} {u_a v_a u_b v_b : G → G},
      F_E ⊆ F_lab → r_E ≤ r_lab →
      ((F_lab \ F_E).card : ℝ) ≤ 4 * s ^ (0.98 : ℝ) →
      (r_lab : ℝ) ≤ s ^ (C_A + 50) * (r_E : ℝ) →
      W_sp ⊆ W₃ → c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_sp.card : ℝ) →
      (∀ x ∈ X, (u_a x = leftPoint x ∧ v_a x = rightPoint x) ∨ (u_a x = rightPoint x ∧
        v_a x = leftPoint x)) →
      (∀ x ∈ X, (u_b x = leftPoint x ∧ v_b x = rightPoint x) ∨ (u_b x = rightPoint x ∧
        v_b x = leftPoint x)) →
      (∀ ω ∈ W_sp,
        v_a (tripleCoord i_a ω) ∈ V + ballOn F_lab r_lab ∧
        u_a (tripleCoord i_a ω) ∉ V_dense ∧ u_b (tripleCoord i_b ω) ∉ V_dense ∧
        u_a (tripleCoord i_a ω) + u_b (tripleCoord i_b ω) ∈
          R_S + ballOn F_lab (3 * r_lab)) →
      ∃ (V_add F_out : Finset G) (r_out : ℕ),
        F_E ⊆ F_out ∧ r_E ≤ r_out ∧
        (V_add.card : ℝ) ≤ s * Real.exp (20.5 * (Real.log s) ^ ((3 : ℝ) / 5)) ∧
        ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) ∧
        (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) ∧
        (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
          ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ)) :
    ∃ (V_add F_out : Finset G) (r_out : ℕ),
      F_E ⊆ F_out ∧ r_E ≤ r_out ∧
      (V_add.card : ℝ) ≤ s * Real.exp (20.5 * (Real.log s) ^ ((3 : ℝ) / 5)) ∧
      ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) ∧
      (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) ∧
      (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
        ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) := by
  classical
  have hF1_E : ((F₁ \ F_E).card : ℝ) ≤ 2 * s ^ (0.98 : ℝ) := by
    have hsub : F₁ \ F_E ⊆ (F₁ \ F_A) ∪ (F_A \ F_E) := fun x hx => by
      obtain ⟨hle_left, hE⟩ := Finset.mem_sdiff.mp hx
      by_cases hA : x ∈ F_A
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hA, hE⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hle_left, hA⟩)
    have hcardF₁_le : ((F₁ \ F_E).card : ℝ) ≤ ((F₁ \ F_A).card : ℝ) +
      ((F_A \ F_E).card : ℝ) :=
        by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hs_le' : s ^ (0.96 : ℝ) ≤ s ^ (0.98 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    linarith only [hcardF₁_le, hF1diff, hFAdiff, hs_le']
  have hr1_E : (r₁ : ℝ) ≤ s ^ (C_A + 8) * (r_E : ℝ) := by
    calc (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) := hr1_ub
      _ ≤ s ^ (8 : ℝ) * (s ^ C_A * (r_E : ℝ)) :=
          mul_le_mul_of_nonneg_left hrA_ub (Real.rpow_nonneg hs0.le _)
      _ = s ^ (C_A + 8) * (r_E : ℝ) := by rw [← mul_assoc, ← Real.rpow_add hs0, add_comm]
  obtain ⟨_, hF1_bud, _, hMrad_1⟩ := hmid_ok F₁ r₁ (hFEA.trans hFA1) (hrEA.trans hrA1)
    (by linarith only [hF1_E, Real.rpow_pos_of_pos hs0 (0.98 : ℝ)])
    (hr1_E.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith))
      (Nat.cast_nonneg _)))
  have hMmark_97 : s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)).trans hMmark_985
  obtain ⟨F₂, r₂, W_r1, sw₁, hF12, hr12, hF2diff, hr2_ub, hWr1_sub, hWr1_ge, hrob1_ok⟩ :=
    hrob1 (i := i₁) hRSne hXsub hV'ne ⟨0, h0V⟩ hS1_ne (hF0E.trans (hFEA.trans hFA1))
      hr0 (hr0E.trans (hrEA.trans hrA1)) hPack hRS_ge hRS_le hV'_10001 hV_10001
      (hS1_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
      hMmark_97 hF1_bud hMrad_1 hθ leftPoint rightPoint firstLetter leftValue
      (fun ω hω => hW3_X ω (hW'sub hω)) hW'ge
      (fun x hx => ⟨(hyz x hx).1, (hyz x hx).2.1,
        ballOn_mono (hFEA.trans hFA1) (hrEA.trans hrA1) (hyz x hx).2.2⟩)
      (fun ω hω => ⟨(hc12 ω (hW'sub hω)).1, (hw1_spec ω (hW'sub hω)).1,
        ballOn_mono hFA1 hrA1 (hw1_spec ω (hW'sub hω)).2⟩)
  have hF2_E : ((F₂ \ F_E).card : ℝ) ≤ 3 * s ^ (0.98 : ℝ) := by
    have hsub : F₂ \ F_E ⊆ (F₂ \ F₁) ∪ (F₁ \ F_E) := fun x hx => by
      obtain ⟨hright, hE⟩ := Finset.mem_sdiff.mp hx
      by_cases hle_left : x ∈ F₁
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hle_left, hE⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hright, hle_left⟩)
    have hcardF₂_le : ((F₂ \ F_E).card : ℝ) ≤
        ((F₂ \ F₁).card : ℝ) + ((F₁ \ F_E).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hs_le : s ^ (0.3 : ℝ) ≤ s ^ (0.98 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    linarith only [hcardF₂_le, hF2diff, hF1_E, hs_le]
  have hr2_E : (r₂ : ℝ) ≤ s ^ (C_A + 20) * (r_E : ℝ) := by
    calc (r₂ : ℝ) ≤ s ^ (12 : ℝ) * (r₁ : ℝ) := hr2_ub
      _ ≤ s ^ (12 : ℝ) * (s ^ (C_A + 8) * (r_E : ℝ)) :=
          mul_le_mul_of_nonneg_left hr1_E (Real.rpow_nonneg hs0.le _)
      _ = s ^ (C_A + 20) * (r_E : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add hs0]; congr 2; ring
  obtain ⟨_, hF2_bud, _, hMrad_2⟩ := hmid_ok F₂ r₂ ((hFEA.trans hFA1).trans hF12)
    ((hrEA.trans hrA1).trans hr12)
    (by linarith only [hF2_E, Real.rpow_pos_of_pos hs0 (0.98 : ℝ)])
    (hr2_E.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith))
      (Nat.cast_nonneg _)))
  obtain ⟨F_lab, r_lab, W_r2, sw₂, hF2lab, hr2lab, hFlab_d, hrlab_ub2, hWr2_sub, hWr2_ge,
      hrob2_ok⟩ :=
    hrob2 (i := i₂) hRSne hXsub hV'ne ⟨0, h0V⟩ hS2_ne
      (hF0E.trans ((hFEA.trans hFA1).trans hF12)) hr0 (hr0E.trans ((hrEA.trans hrA1).trans hr12))
      hPack hRS_ge hRS_le hV'_10001 hV_10001
      (hS2_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
      hMmark_97 hF2_bud hMrad_2 hθ leftPoint rightPoint nextLetter rightValue
      (fun ω hω => hW3_X ω (hW'sub (hWr1_sub hω))) hWr1_ge
      (fun x hx => ⟨(hyz x hx).1, (hyz x hx).2.1,
        ballOn_mono ((hFEA.trans hFA1).trans hF12) ((hrEA.trans hrA1).trans hr12)
          (hyz x hx).2.2⟩)
      (fun ω hω =>
        ⟨(hc12 ω (hW'sub (hWr1_sub hω))).2, (hw2_spec ω (hW'sub (hWr1_sub hω))).1,
        ballOn_mono (hFA1.trans hF12) (hrA1.trans hr12)
          (hw2_spec ω (hW'sub (hWr1_sub hω))).2⟩)
  have hFlab_E : ((F_lab \ F_E).card : ℝ) ≤ 4 * s ^ (0.98 : ℝ) := by
    have hsub : F_lab \ F_E ⊆ (F_lab \ F₂) ∪ (F₂ \ F_E) := fun x hx => by
      obtain ⟨hl, hE⟩ := Finset.mem_sdiff.mp hx
      by_cases hright : x ∈ F₂
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hright, hE⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl, hright⟩)
    have hcardF_le : ((F_lab \ F_E).card : ℝ) ≤
        ((F_lab \ F₂).card : ℝ) + ((F₂ \ F_E).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hs_le : s ^ (0.3 : ℝ) ≤ s ^ (0.98 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    linarith only [hcardF_le, hFlab_d, hF2_E, hs_le]
  have hrlab_E : (r_lab : ℝ) ≤ s ^ (C_A + 50) * (r_E : ℝ) := by
    calc (r_lab : ℝ) ≤ s ^ (12 : ℝ) * (r₂ : ℝ) := hrlab_ub2
      _ ≤ s ^ (12 : ℝ) * (s ^ (C_A + 20) * (r_E : ℝ)) :=
          mul_le_mul_of_nonneg_left hr2_E (Real.rpow_nonneg hs0.le _)
      _ = s ^ (C_A + 32) * (r_E : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add hs0]; congr 2; ring
      _ ≤ s ^ (C_A + 50) * (r_E : ℝ) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith)) (Nat.cast_nonneg _)
  let v₁ (x : G) := if sw₁ then rightPoint x else leftPoint x
  let u₁ (x : G) := if sw₁ then leftPoint x else rightPoint x
  let v₂ (x : G) := if sw₂ then rightPoint x else leftPoint x
  let u₂ (x : G) := if sw₂ then leftPoint x else rightPoint x
  have hFElab : F_E ⊆ F_lab := ((hFEA.trans hFA1).trans hF12).trans hF2lab
  have hrElab : r_E ≤ r_lab := ((hrEA.trans hrA1).trans hr12).trans hr2lab
  let W_d1 := W_r2.filter fun ω => u₁ (tripleCoord i₁ ω) ∈ V_dense
  let W_d2 := W_r2.filter fun ω => u₂ (tripleCoord i₂ ω) ∈ V_dense
  let W_sp :=
      W_r2.filter fun ω =>
      u₁ (tripleCoord i₁ ω) ∉ V_dense ∧ u₂ (tripleCoord i₂ ω) ∉ V_dense
  have hcov3 : W_r2 ⊆ W_d1 ∪ (W_d2 ∪ W_sp) := fun ω hω => by
    by_cases hle_left : u₁ (tripleCoord i₁ ω) ∈ V_dense
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hle_left⟩)
    · by_cases hright : u₂ (tripleCoord i₂ ω) ∈ V_dense
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hright⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω,
          hle_left,
          hright⟩))
  have hsum3_le : (W_r2.card : ℝ) ≤ (W_d1.card : ℝ) + (W_d2.card : ℝ) + (W_sp.card : ℝ) :=
      by
    have ha := (Finset.card_le_card hcov3).trans (Finset.card_union_le _ _)
    have hb := Finset.card_union_le W_d2 W_sp
    have : W_r2.card ≤ W_d1.card + W_d2.card + W_sp.card := by omega
    exact_mod_cast this
  have hW_r2_3sp : 3 * (c_sp * (R_S.card : ℝ) ^ 3) ≤ (W_r2.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hc_3sp (pow_nonneg hRSpos.le 3)
    linarith only [hmul, hWr2_ge]
  by_cases hd1 : c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_d1.card : ℝ)
  · refine hfinish_dense (k := i₁) hFElab hrElab hFlab_E hrlab_E
      ((Finset.filter_subset _ _).trans (hWr2_sub.trans (hWr1_sub.trans hW'sub))) hd1 fun ω hω =>
        ?_
    obtain ⟨hω2, hud⟩ := Finset.mem_filter.mp hω
    have hx := tripleCoord_mem (hW3_X ω (hW'sub (hWr1_sub (hWr2_sub hω2)))) i₁
    have hle_left' : v₁ (tripleCoord i₁ ω) - firstLetter ω ∈ ballOn F_lab r_lab :=
      ballOn_mono hF2lab hr2lab (hrob1_ok ω (hWr2_sub hω2)).1
    have hright : tripleCoord i₁ ω - (u₁ (tripleCoord i₁ ω) +
      v₁ (tripleCoord i₁ ω)) ∈
        ballOn F_lab r_lab := by
      cases sw₁ <;> [rw [add_comm]; skip] <;> exact ballOn_mono hFElab hrElab (hyz _ hx).2.2
    have herr := add_mem_ballOn hright hle_left'; rw [← two_mul] at herr
    rw [show tripleCoord i₁ ω = (u₁ (tripleCoord i₁ ω) + firstLetter ω) +
        ((tripleCoord i₁ ω - (u₁ (tripleCoord i₁ ω) + v₁ (tripleCoord i₁ ω))) +
          (v₁ (tripleCoord i₁ ω) - firstLetter ω)) by abel]
    exact Finset.add_mem_add (Finset.add_mem_add (Finset.mem_union_right _ hud)
      (Finset.mem_union_left _ (hc12 ω (hW'sub (hWr1_sub (hWr2_sub hω2)))).1)) herr
  · by_cases hd2 : c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_d2.card : ℝ)
    · refine hfinish_dense (k := i₂) hFElab hrElab hFlab_E hrlab_E
        ((Finset.filter_subset _ _).trans (hWr2_sub.trans (hWr1_sub.trans hW'sub))) hd2 fun ω
          hω => ?_
      obtain ⟨hω2, hud⟩ := Finset.mem_filter.mp hω
      have hx := tripleCoord_mem (hW3_X ω (hW'sub (hWr1_sub (hWr2_sub hω2)))) i₂
      have hle_left' : v₂ (tripleCoord i₂ ω) - nextLetter ω ∈ ballOn F_lab r_lab :=
          (hrob2_ok ω hω2).1
      have hright : tripleCoord i₂ ω - (u₂ (tripleCoord i₂ ω) +
        v₂ (tripleCoord i₂ ω)) ∈
          ballOn F_lab r_lab := by
        cases sw₂ <;> [rw [add_comm]; skip] <;> exact ballOn_mono hFElab hrElab (hyz _ hx).2.2
      have herr := add_mem_ballOn hright hle_left'; rw [← two_mul] at herr
      rw [show tripleCoord i₂ ω = (u₂ (tripleCoord i₂ ω) + nextLetter ω) +
          ((tripleCoord i₂ ω - (u₂ (tripleCoord i₂ ω) + v₂ (tripleCoord i₂ ω))) +
            (v₂ (tripleCoord i₂ ω) - nextLetter ω)) by abel]
      exact Finset.add_mem_add (Finset.add_mem_add (Finset.mem_union_right _ hud)
        (Finset.mem_union_left _ (hc12 ω (hW'sub (hWr1_sub (hWr2_sub hω2)))).2)) herr
    · have hsp : c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_sp.card : ℝ) := by
        linarith only [hW_r2_3sp, hsum3_le, lt_of_not_ge hd1, lt_of_not_ge hd2]
      refine hfinish_sparse (u_a := u₁) (v_a := v₁) (u_b := u₂) (v_b := v₂)
        hi12 hFElab hrElab hFlab_E hrlab_E
        ((Finset.filter_subset _ _).trans (hWr2_sub.trans (hWr1_sub.trans hW'sub))) hsp
        (fun x _ => by cases sw₁ <;> simp [u₁, v₁])
        (fun x _ => by cases sw₂ <;> simp [u₂, v₂]) fun ω hω => ?_
      obtain ⟨hω2, hnd1, hnd2⟩ := Finset.mem_filter.mp hω
      have hle_left := hrob1_ok ω (hWr2_sub hω2); have hright := hrob2_ok ω hω2
      have hv1 : v₁ (tripleCoord i₁ ω) ∈ V + ballOn F_lab r_lab := by
        rw [show v₁ (tripleCoord i₁ ω) =
          firstLetter ω + (v₁ (tripleCoord i₁ ω) - firstLetter ω) by abel]
        exact Finset.add_mem_add (hc12 ω (hW'sub (hWr1_sub (hWr2_sub hω2)))).1
          (ballOn_mono hF2lab hr2lab hle_left.1)
      obtain ⟨r, hrR, e0, he0, hsum0⟩ :=
          Finset.mem_add.mp (hA1_sum ω (hWr1_sub (hWr2_sub hω2)))
      have herr := add_mem_ballOn (ballOn_mono (hF12.trans hF2lab) (hr12.trans hr2lab) he0)
        (add_mem_ballOn (ballOn_mono hF2lab hr2lab hle_left.2) hright.2)
      rw [show r_lab + (r_lab + r_lab) = 3 * r_lab by omega] at herr
      have hsum_mem : u₁ (tripleCoord i₁ ω) + u₂ (tripleCoord i₂ ω) ∈
          R_S + ballOn F_lab (3 * r_lab) := by
        rw [show u₁ (tripleCoord i₁ ω) + u₂ (tripleCoord i₂ ω) =
            r + (e0 +
              ((u₁ (tripleCoord i₁ ω) - leftValue ω) +
              (u₂ (tripleCoord i₂ ω) - rightValue ω))) by
          have : leftValue ω + rightValue ω = r + e0 := hsum0.symm
          calc _ = (leftValue ω + rightValue ω) + ((u₁ (tripleCoord i₁ ω) - leftValue ω) +
                  (u₂ (tripleCoord i₂ ω) - rightValue ω)) := by abel
            _ = _ := by rw [this]; abel]
        exact Finset.add_mem_add hrR herr
      exact ⟨hv1, hnd1, hnd2, hsum_mem⟩

/-- Runs three robustness steps on `i₁, i₂, i₃` and yields the 5-way dense/sparse
partition of `W_r3`. -/
lemma escape_second_output
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {R_S X V V'_raw V_dense S₁ S₂ F₀ F_E F_A F₁ : Finset G}
    {r₀ r_E r_A r₁ M_mark M_rad : ℕ}
    {W₃ W' : Finset (G × G × G)} {i₁ i₂ i₃ : Fin 3}
    {C_A C_r c_1 c_r1 c_r2 c_r3 c_sp θ s : ℝ}
    (hs1 : 1 < s) (hs0 : 0 < s) (hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s)
    (hc_5sp : 5 * c_sp = c_r3)
    (hi12 : i₁ ≠ i₂) (hi3 : i₃ = thirdCoord i₁ i₂)
    (hRSne : R_S.Nonempty) (hXsub : X ⊆ R_S)
    (h0V : (0 : G) ∈
      V) (hV'ne : V'_raw.Nonempty) (hS1_ne : S₁.Nonempty) (hS2_ne : S₂.Nonempty)
    (hF0E : F₀ ⊆ F_E) (hFEA : F_E ⊆ F_A) (hFA1 : F_A ⊆ F₁)
    (hr0 : 1 ≤ r₀) (hr0E : r₀ ≤ r_E) (hrEA : r_E ≤ r_A) (hrA1 : r_A ≤ r₁)
    (hPack : PackingHalted R_S F₀ r₀ M_mark M_rad θ)
    (hRS_ge : s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (R_S.card : ℝ))
    (hRS_le : (R_S.card : ℝ) ≤ s ^ (2 : ℝ))
    (hV_10001 : (V.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hV'_10001 : (V'_raw.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hS1_le : (S₁.card : ℝ) ≤ s ^ (1 + (1 / 10000 : ℝ)))
    (hS2_le : (S₂.card : ℝ) ≤ s ^ (1 + (1 / 10000 : ℝ)))
    (hMmark_985 : s ^ (0.985 : ℝ) ≤ (M_mark : ℝ))
    (hθ : θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hFAdiff : ((F_A \ F_E).card : ℝ) ≤ s ^ (0.98 : ℝ))
    (hF1diff : ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ))
    (hrA_ub : (r_A : ℝ) ≤ s ^ C_A * (r_E : ℝ))
    (hr1_ub : (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ))
    (hW'sub : W' ⊆ W₃) (hW'ge : c_1 * (R_S.card : ℝ) ^ 3 ≤ (W'.card : ℝ))
    (leftPoint rightPoint : G → G) (firstLetter nextLetter leftValue rightValue leftEntry
      rightEntry : G × G × G → G)
    (hW3_X : ∀ ω ∈ W₃, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X)
    (hyz : ∀ x ∈ X, leftPoint x ∈ V'_raw ∧ rightPoint x ∈ V'_raw ∧
      x - (leftPoint x + rightPoint x) ∈ ballOn F_E r_E)
    (hc12 : ∀ ω ∈ W₃, firstLetter ω ∈ V ∧ nextLetter ω ∈ V)
    (hw1_spec : ∀ ω ∈ W₃, leftValue ω ∈ S₁ ∧
      tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈ ballOn F_A r_A)
    (hw2_spec : ∀ ω ∈ W₃, rightValue ω ∈ S₂ ∧
      tripleCoord i₂ ω - (nextLetter ω + rightValue ω) ∈ ballOn F_A r_A)
    (hA2_spec : ∀ ω ∈ W', leftEntry ω ∈ V'_raw ∧ rightEntry ω ∈ V'_raw ∧
      tripleCoord (thirdCoord i₁ i₂) ω - (leftEntry ω + rightEntry ω) ∈ ballOn F_A r_A ∧
      leftValue ω + leftEntry ω ∈ R_S + ballOn F₁ r₁ ∧
      rightValue ω + rightEntry ω ∈ R_S + ballOn F₁ r₁)
    (hrob1 :
      ∀ {i : Fin 3} {V_y V_c V_w marks : Finset G} {radius : ℕ} {W : Finset (G × G × G)},
      R_S.Nonempty → X ⊆ R_S → V_y.Nonempty → V_c.Nonempty → V_w.Nonempty →
      F₀ ⊆ marks → 1 ≤ r₀ → r₀ ≤ radius →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
      s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R_S.card : ℝ) →
      (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
      (V_y.card : ℝ) ≤ s ^ (1.0001 : ℝ) → (V_c.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
      (V_w.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
      s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
      s ^ (20 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
      θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
      ∀ (y_g z_g : G → G) (c_g w_g : G × G × G → G),
        (∀ ω ∈ W, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X) →
        c_1 * (R_S.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
        (∀ x ∈ X, y_g x ∈ V_y ∧ z_g x ∈ V_y ∧
          x - (y_g x + z_g x) ∈ ballOn marks radius) →
        (∀ ω ∈ W, c_g ω ∈ V_c ∧ w_g ω ∈ V_w ∧
          tripleCoord i ω - (c_g ω + w_g ω) ∈ ballOn marks radius) →
        ∃ (F_next : Finset G) (r_next : ℕ) (W_next : Finset (G × G × G)) (sw : Bool),
          marks ⊆ F_next ∧ radius ≤ r_next ∧
          ((F_next \ marks).card : ℝ) ≤ s ^ (0.3 : ℝ) ∧
          (r_next : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) ∧
          W_next ⊆ W ∧ c_r1 * (R_S.card : ℝ) ^ 3 ≤ (W_next.card : ℝ) ∧
          ∀ ω ∈ W_next,
            (if sw then z_g (tripleCoord i ω) else y_g (tripleCoord i ω)) - c_g ω ∈
              ballOn F_next r_next ∧
            (if sw then y_g (tripleCoord i ω) else z_g (tripleCoord i ω)) - w_g ω ∈
              ballOn F_next r_next)
    (hrob2 :
      ∀ {i : Fin 3} {V_y V_c V_w marks : Finset G} {radius : ℕ} {W : Finset (G × G × G)},
      R_S.Nonempty → X ⊆ R_S → V_y.Nonempty → V_c.Nonempty → V_w.Nonempty →
      F₀ ⊆ marks → 1 ≤ r₀ → r₀ ≤ radius →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
      s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R_S.card : ℝ) →
      (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
      (V_y.card : ℝ) ≤ s ^ (1.0001 : ℝ) → (V_c.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
      (V_w.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
      s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
      s ^ (20 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
      θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
      ∀ (y_g z_g : G → G) (c_g w_g : G × G × G → G),
        (∀ ω ∈ W, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X) →
        c_r1 * (R_S.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
        (∀ x ∈ X, y_g x ∈ V_y ∧ z_g x ∈ V_y ∧
          x - (y_g x + z_g x) ∈ ballOn marks radius) →
        (∀ ω ∈ W, c_g ω ∈ V_c ∧ w_g ω ∈ V_w ∧
          tripleCoord i ω - (c_g ω + w_g ω) ∈ ballOn marks radius) →
        ∃ (F_next : Finset G) (r_next : ℕ) (W_next : Finset (G × G × G)) (sw : Bool),
          marks ⊆ F_next ∧ radius ≤ r_next ∧
          ((F_next \ marks).card : ℝ) ≤ s ^ (0.3 : ℝ) ∧
          (r_next : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) ∧
          W_next ⊆ W ∧ c_r2 * (R_S.card : ℝ) ^ 3 ≤ (W_next.card : ℝ) ∧
          ∀ ω ∈ W_next,
            (if sw then z_g (tripleCoord i ω) else y_g (tripleCoord i ω)) - c_g ω ∈
              ballOn F_next r_next ∧
            (if sw then y_g (tripleCoord i ω) else z_g (tripleCoord i ω)) - w_g ω ∈
              ballOn F_next r_next)
    (hrob3 :
      ∀ {i : Fin 3} {V_y V_c V_w marks : Finset G} {radius : ℕ} {W : Finset (G × G × G)},
      R_S.Nonempty → X ⊆ R_S → V_y.Nonempty → V_c.Nonempty → V_w.Nonempty →
      F₀ ⊆ marks → 1 ≤ r₀ → r₀ ≤ radius →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
      s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R_S.card : ℝ) →
      (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
      (V_y.card : ℝ) ≤ s ^ (1.0001 : ℝ) → (V_c.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
      (V_w.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
      s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
      s ^ (20 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
      θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
      ∀ (y_g z_g : G → G) (c_g w_g : G × G × G → G),
        (∀ ω ∈ W, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X) →
        c_r2 * (R_S.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
        (∀ x ∈ X, y_g x ∈ V_y ∧ z_g x ∈ V_y ∧
          x - (y_g x + z_g x) ∈ ballOn marks radius) →
        (∀ ω ∈ W, c_g ω ∈ V_c ∧ w_g ω ∈ V_w ∧
          tripleCoord i ω - (c_g ω + w_g ω) ∈ ballOn marks radius) →
        ∃ (F_next : Finset G) (r_next : ℕ) (W_next : Finset (G × G × G)) (sw : Bool),
          marks ⊆ F_next ∧ radius ≤ r_next ∧
          ((F_next \ marks).card : ℝ) ≤ s ^ (0.3 : ℝ) ∧
          (r_next : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) ∧
          W_next ⊆ W ∧ c_r3 * (R_S.card : ℝ) ^ 3 ≤ (W_next.card : ℝ) ∧
          ∀ ω ∈ W_next,
            (if sw then z_g (tripleCoord i ω) else y_g (tripleCoord i ω)) - c_g ω ∈
              ballOn F_next r_next ∧
            (if sw then y_g (tripleCoord i ω) else z_g (tripleCoord i ω)) - w_g ω ∈
              ballOn F_next r_next)
    (hmid_ok : ∀ (F_m : Finset G) (r_m : ℕ), F_E ⊆ F_m → r_E ≤ r_m →
      ((F_m \ F_E).card : ℝ) ≤ 4 * s ^ (0.98 : ℝ) →
      (r_m : ℝ) ≤ s ^ (C_A + 50) * (r_E : ℝ) →
      (F_m.card : ℝ) ≤ s ^ (2 : ℝ) ∧
      ((F_m \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) ∧
      Real.exp ((Real.log s) ^ 2 / 20) * (r_m : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) ∧
      s ^ (20 : ℝ) * (r_m : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ))
    (hfinish_dense : ∀ {k : Fin 3} {F_lab : Finset G} {r_lab : ℕ} {W_d : Finset (G × G × G)},
      F_E ⊆ F_lab → r_E ≤ r_lab →
      ((F_lab \ F_E).card : ℝ) ≤ 4 * s ^ (0.98 : ℝ) →
      (r_lab : ℝ) ≤ s ^ (C_A + 50) * (r_E : ℝ) →
      W_d ⊆ W₃ → c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_d.card : ℝ) →
      (∀ ω ∈ W_d, tripleCoord k ω ∈
        (V ∪ V_dense) + (V ∪ V_dense) + ballOn F_lab (2 * r_lab)) →
      ∃ (V_add F_out : Finset G) (r_out : ℕ),
        F_E ⊆ F_out ∧ r_E ≤ r_out ∧
        (V_add.card : ℝ) ≤ s * Real.exp (20.5 * (Real.log s) ^ ((3 : ℝ) / 5)) ∧
        ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) ∧
        (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) ∧
        (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
          ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ))
    (hfinish_sparse : ∀ {i_a i_b : Fin 3} (_ : i_a ≠ i_b)
      {F_lab : Finset G} {r_lab : ℕ} {W_sp : Finset (G × G × G)} {u_a v_a u_b v_b : G → G},
      F_E ⊆ F_lab → r_E ≤ r_lab →
      ((F_lab \ F_E).card : ℝ) ≤ 4 * s ^ (0.98 : ℝ) →
      (r_lab : ℝ) ≤ s ^ (C_A + 50) * (r_E : ℝ) →
      W_sp ⊆ W₃ → c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_sp.card : ℝ) →
      (∀ x ∈ X, (u_a x = leftPoint x ∧ v_a x = rightPoint x) ∨ (u_a x = rightPoint x ∧
        v_a x = leftPoint x)) →
      (∀ x ∈ X, (u_b x = leftPoint x ∧ v_b x = rightPoint x) ∨ (u_b x = rightPoint x ∧
        v_b x = leftPoint x)) →
      (∀ ω ∈ W_sp,
        v_a (tripleCoord i_a ω) ∈ V + ballOn F_lab r_lab ∧
        u_a (tripleCoord i_a ω) ∉ V_dense ∧ u_b (tripleCoord i_b ω) ∉ V_dense ∧
        u_a (tripleCoord i_a ω) + u_b (tripleCoord i_b ω) ∈
          R_S + ballOn F_lab (3 * r_lab)) →
      ∃ (V_add F_out : Finset G) (r_out : ℕ),
        F_E ⊆ F_out ∧ r_E ≤ r_out ∧
        (V_add.card : ℝ) ≤ s * Real.exp (20.5 * (Real.log s) ^ ((3 : ℝ) / 5)) ∧
        ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) ∧
        (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) ∧
        (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
          ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ)) :
    ∃ (V_add F_out : Finset G) (r_out : ℕ),
      F_E ⊆ F_out ∧ r_E ≤ r_out ∧
      (V_add.card : ℝ) ≤ s * Real.exp (20.5 * (Real.log s) ^ ((3 : ℝ) / 5)) ∧
      ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) ∧
      (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) ∧
      (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
        ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) := by
  classical
  have hF1_E : ((F₁ \ F_E).card : ℝ) ≤ 2 * s ^ (0.98 : ℝ) := by
    have hsub : F₁ \ F_E ⊆ (F₁ \ F_A) ∪ (F_A \ F_E) := fun x hx => by
      obtain ⟨hle_left, hE⟩ := Finset.mem_sdiff.mp hx
      by_cases hA : x ∈ F_A
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hA, hE⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hle_left, hA⟩)
    have hcardF₁_le : ((F₁ \ F_E).card : ℝ) ≤ ((F₁ \ F_A).card : ℝ) +
      ((F_A \ F_E).card : ℝ) :=
        by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hs_le' : s ^ (0.96 : ℝ) ≤ s ^ (0.98 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    linarith only [hcardF₁_le, hF1diff, hFAdiff, hs_le']
  have hr1_E : (r₁ : ℝ) ≤ s ^ (C_A + 8) * (r_E : ℝ) := by
    calc (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) := hr1_ub
      _ ≤ s ^ (8 : ℝ) * (s ^ C_A * (r_E : ℝ)) :=
          mul_le_mul_of_nonneg_left hrA_ub (Real.rpow_nonneg hs0.le _)
      _ = s ^ (C_A + 8) * (r_E : ℝ) := by rw [← mul_assoc, ← Real.rpow_add hs0, add_comm]
  obtain ⟨_, hF1_bud, _, hMrad_1⟩ := hmid_ok F₁ r₁ (hFEA.trans hFA1) (hrEA.trans hrA1)
    (by linarith only [hF1_E, Real.rpow_pos_of_pos hs0 (0.98 : ℝ)])
    (hr1_E.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith))
      (Nat.cast_nonneg _)))
  have hMmark_97 : s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)).trans hMmark_985
  obtain ⟨F₂, r₂, W_r1, sw₁, hF12, hr12, hF2diff, hr2_ub, hWr1_sub, hWr1_ge, hrob1_ok⟩ :=
    hrob1 (i := i₁) hRSne hXsub hV'ne ⟨0, h0V⟩ hS1_ne (hF0E.trans (hFEA.trans hFA1))
      hr0 (hr0E.trans (hrEA.trans hrA1)) hPack hRS_ge hRS_le hV'_10001 hV_10001
      (hS1_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
      hMmark_97 hF1_bud hMrad_1 hθ leftPoint rightPoint firstLetter leftValue
      (fun ω hω => hW3_X ω (hW'sub hω)) hW'ge
      (fun x hx => ⟨(hyz x hx).1, (hyz x hx).2.1,
        ballOn_mono (hFEA.trans hFA1) (hrEA.trans hrA1) (hyz x hx).2.2⟩)
      (fun ω hω => ⟨(hc12 ω (hW'sub hω)).1, (hw1_spec ω (hW'sub hω)).1,
        ballOn_mono hFA1 hrA1 (hw1_spec ω (hW'sub hω)).2⟩)
  have hF2_E : ((F₂ \ F_E).card : ℝ) ≤ 2.5 * s ^ (0.98 : ℝ) := by
    have hsub : F₂ \ F_E ⊆ (F₂ \ F₁) ∪ (F₁ \ F_E) := fun x hx => by
      obtain ⟨hle_right, hE⟩ := Finset.mem_sdiff.mp hx
      by_cases hle_left : x ∈ F₁
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hle_left, hE⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hle_right, hle_left⟩)
    have hcardF₂_le : ((F₂ \ F_E).card : ℝ) ≤
        ((F₂ \ F₁).card : ℝ) + ((F₁ \ F_E).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hs_le : 2 * s ^ (0.3 : ℝ) ≤ s ^ (0.98 : ℝ) := by
      have hconst_le : (2 : ℝ) ≤ s ^ (0.68 : ℝ) :=
        (by norm_num at hlogs25; linarith only [hlogs25] : (2 : ℝ) ≤ Real.log s).trans
          (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
      calc _ ≤ s ^ (0.68 : ℝ) * s ^ (0.3 : ℝ) :=
            mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hs0.le _)
        _ = s ^ (0.98 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    linarith only [hcardF₂_le, hF2diff, hF1_E, hs_le]
  have hr2_E : (r₂ : ℝ) ≤ s ^ (C_A + 20) * (r_E : ℝ) := by
    calc (r₂ : ℝ) ≤ s ^ (12 : ℝ) * (r₁ : ℝ) := hr2_ub
      _ ≤ s ^ (12 : ℝ) * (s ^ (C_A + 8) * (r_E : ℝ)) :=
          mul_le_mul_of_nonneg_left hr1_E (Real.rpow_nonneg hs0.le _)
      _ = s ^ (C_A + 20) * (r_E : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add hs0]; congr 2; ring
  obtain ⟨_, hF2_bud, _, hMrad_2⟩ := hmid_ok F₂ r₂ ((hFEA.trans hFA1).trans hF12)
    ((hrEA.trans hrA1).trans hr12)
    (by linarith only [hF2_E, Real.rpow_pos_of_pos hs0 (0.98 : ℝ)])
    (hr2_E.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith))
      (Nat.cast_nonneg _)))
  obtain ⟨F₃, r₃, W_r2, sw₂, hF23, hr23, hF3diff, hr3_ub, hWr2_sub, hWr2_ge, hrob2_ok⟩ :=
    hrob2 (i := i₂) hRSne hXsub hV'ne ⟨0, h0V⟩ hS2_ne
      (hF0E.trans ((hFEA.trans hFA1).trans hF12)) hr0 (hr0E.trans ((hrEA.trans hrA1).trans hr12))
      hPack hRS_ge hRS_le hV'_10001 hV_10001
      (hS2_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
      hMmark_97 hF2_bud hMrad_2 hθ leftPoint rightPoint nextLetter rightValue
      (fun ω hω => hW3_X ω (hW'sub (hWr1_sub hω))) hWr1_ge
      (fun x hx => ⟨(hyz x hx).1, (hyz x hx).2.1,
        ballOn_mono ((hFEA.trans hFA1).trans hF12) ((hrEA.trans hrA1).trans hr12)
          (hyz x hx).2.2⟩)
      (fun ω hω =>
        ⟨(hc12 ω (hW'sub (hWr1_sub hω))).2, (hw2_spec ω (hW'sub (hWr1_sub hω))).1,
        ballOn_mono (hFA1.trans hF12) (hrA1.trans hr12)
          (hw2_spec ω (hW'sub (hWr1_sub hω))).2⟩)
  have hF3_E : ((F₃ \ F_E).card : ℝ) ≤ 3 * s ^ (0.98 : ℝ) := by
    have hsub : F₃ \ F_E ⊆ (F₃ \ F₂) ∪ (F₂ \ F_E) := fun x hx => by
      obtain ⟨hthird, hE⟩ := Finset.mem_sdiff.mp hx
      by_cases hle_right : x ∈ F₂
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hle_right, hE⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hthird, hle_right⟩)
    have hcardF₃_le : ((F₃ \ F_E).card : ℝ) ≤
        ((F₃ \ F₂).card : ℝ) + ((F₂ \ F_E).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hs_le : 2 * s ^ (0.3 : ℝ) ≤ s ^ (0.98 : ℝ) := by
      have hconst_le : (2 : ℝ) ≤ s ^ (0.68 : ℝ) :=
        (by norm_num at hlogs25; linarith only [hlogs25] : (2 : ℝ) ≤ Real.log s).trans
          (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
      calc _ ≤ s ^ (0.68 : ℝ) * s ^ (0.3 : ℝ) :=
            mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hs0.le _)
        _ = s ^ (0.98 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    linarith only [hcardF₃_le, hF3diff, hF2_E, hs_le]
  have hr3_E : (r₃ : ℝ) ≤ s ^ (C_A + 32) * (r_E : ℝ) := by
    calc (r₃ : ℝ) ≤ s ^ (12 : ℝ) * (r₂ : ℝ) := hr3_ub
      _ ≤ s ^ (12 : ℝ) * (s ^ (C_A + 20) * (r_E : ℝ)) :=
          mul_le_mul_of_nonneg_left hr2_E (Real.rpow_nonneg hs0.le _)
      _ = s ^ (C_A + 32) * (r_E : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add hs0]; congr 2; ring
  obtain ⟨_, hF3_bud, _, hMrad_3⟩ :=
      hmid_ok F₃ r₃ (((hFEA.trans hFA1).trans hF12).trans hF23)
    (((hrEA.trans hrA1).trans hr12).trans hr23)
    (by linarith only [hF3_E, Real.rpow_pos_of_pos hs0 (0.98 : ℝ)])
    (hr3_E.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith))
      (Nat.cast_nonneg _)))
  obtain ⟨F_lab, r_lab, W_r3, sw₃, hF3lab, hr3lab, hFlab_d, hrlab_ub3, hWr3_sub, hWr3_ge,
      hrob3_ok⟩ :=
    hrob3 (i := i₃) hRSne hXsub hV'ne hV'ne hV'ne
      (hF0E.trans (((hFEA.trans hFA1).trans hF12).trans hF23)) hr0
      (hr0E.trans (((hrEA.trans hrA1).trans hr12).trans hr23))
      hPack hRS_ge hRS_le hV'_10001 hV'_10001 hV'_10001
      hMmark_97 hF3_bud hMrad_3 hθ leftPoint rightPoint leftEntry rightEntry
      (fun ω hω => hW3_X ω (hW'sub (hWr1_sub (hWr2_sub hω)))) hWr2_ge
      (fun x hx => ⟨(hyz x hx).1, (hyz x hx).2.1,
        ballOn_mono (((hFEA.trans hFA1).trans hF12).trans hF23)
          (((hrEA.trans hrA1).trans hr12).trans hr23) (hyz x hx).2.2⟩)
      (fun ω hω =>
        let ha := hA2_spec ω (hWr1_sub (hWr2_sub hω))
        ⟨ha.1, ha.2.1, by
          rw [hi3]; exact ballOn_mono ((hFA1.trans hF12).trans hF23)
            ((hrA1.trans hr12).trans hr23) ha.2.2.1⟩)
  have hFlab_E : ((F_lab \ F_E).card : ℝ) ≤ 4 * s ^ (0.98 : ℝ) := by
    have hsub : F_lab \ F_E ⊆ (F_lab \ F₃) ∪ (F₃ \ F_E) := fun x hx => by
      obtain ⟨hl, hE⟩ := Finset.mem_sdiff.mp hx
      by_cases hthird : x ∈ F₃
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hthird, hE⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl, hthird⟩)
    have hcardF_le : ((F_lab \ F_E).card : ℝ) ≤
        ((F_lab \ F₃).card : ℝ) + ((F₃ \ F_E).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hs_le : s ^ (0.3 : ℝ) ≤ s ^ (0.98 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    linarith only [hcardF_le, hFlab_d, hF3_E, hs_le]
  have hrlab_E : (r_lab : ℝ) ≤ s ^ (C_A + 50) * (r_E : ℝ) := by
    calc (r_lab : ℝ) ≤ s ^ (12 : ℝ) * (r₃ : ℝ) := hrlab_ub3
      _ ≤ s ^ (12 : ℝ) * (s ^ (C_A + 32) * (r_E : ℝ)) :=
          mul_le_mul_of_nonneg_left hr3_E (Real.rpow_nonneg hs0.le _)
      _ = s ^ (C_A + 44) * (r_E : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add hs0]; congr 2; ring
      _ ≤ s ^ (C_A + 50) * (r_E : ℝ) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith)) (Nat.cast_nonneg _)
  let v₁ (x : G) := if sw₁ then rightPoint x else leftPoint x
  let u₁ (x : G) := if sw₁ then leftPoint x else rightPoint x
  let v₂ (x : G) := if sw₂ then rightPoint x else leftPoint x
  let u₂ (x : G) := if sw₂ then leftPoint x else rightPoint x
  let a₃ (x : G) := if sw₃ then rightPoint x else leftPoint x
  let b₃ (x : G) := if sw₃ then leftPoint x else rightPoint x
  have hFElab : F_E ⊆ F_lab := (((hFEA.trans hFA1).trans hF12).trans hF23).trans hF3lab
  have hrElab : r_E ≤ r_lab := (((hrEA.trans hrA1).trans hr12).trans hr23).trans hr3lab
  let W_d1 := W_r3.filter fun ω => u₁ (tripleCoord i₁ ω) ∈ V_dense
  let W_d2 := W_r3.filter fun ω => u₂ (tripleCoord i₂ ω) ∈ V_dense
  let W_d3 :=
      W_r3.filter fun ω =>
      a₃ (tripleCoord i₃ ω) ∈ V_dense ∧ b₃ (tripleCoord i₃ ω) ∈ V_dense
  let W_s1 :=
      W_r3.filter fun ω =>
      u₁ (tripleCoord i₁ ω) ∉ V_dense ∧ a₃ (tripleCoord i₃ ω) ∉ V_dense
  let W_s2 :=
      W_r3.filter fun ω =>
      u₂ (tripleCoord i₂ ω) ∉ V_dense ∧ b₃ (tripleCoord i₃ ω) ∉ V_dense
  have hcov5 : W_r3 ⊆ W_d1 ∪ (W_d2 ∪ (W_d3 ∪ (W_s1 ∪ W_s2))) := fun ω hω => by
    by_cases hle_left : u₁ (tripleCoord i₁ ω) ∈ V_dense
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hle_left⟩)
    · by_cases hle_right : u₂ (tripleCoord i₂ ω) ∈ V_dense
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hle_right⟩))
      · by_cases ha : a₃ (tripleCoord i₃ ω) ∈ V_dense
        · by_cases hb : b₃ (tripleCoord i₃ ω) ∈ V_dense
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, ha, hb⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω,
                hle_right,
                hb⟩))))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω,
              hle_left,
              ha⟩))))
  have hsum5_le : (W_r3.card : ℝ) ≤ (W_d1.card : ℝ) + (W_d2.card : ℝ) + (W_d3.card : ℝ) +
      (W_s1.card : ℝ) + (W_s2.card : ℝ) := by
    have c1 := (Finset.card_le_card hcov5).trans (Finset.card_union_le _ _)
    have c2 := Finset.card_union_le W_d2 (W_d3 ∪ (W_s1 ∪ W_s2))
    have c3 := Finset.card_union_le W_d3 (W_s1 ∪ W_s2)
    have c4 := Finset.card_union_le W_s1 W_s2
    have : W_r3.card ≤ W_d1.card + W_d2.card + W_d3.card + W_s1.card + W_s2.card := by omega
    exact_mod_cast this
  have hW_r3_5sp : 5 * (c_sp * (R_S.card : ℝ) ^ 3) ≤ (W_r3.card : ℝ) := by
    linarith only [hWr3_ge, show 5 * (c_sp * (R_S.card : ℝ) ^ 3) = c_r3 * (R_S.card : ℝ) ^ 3 by
      rw [← mul_assoc, hc_5sp]]
  have hWr3_W3 : W_r3 ⊆ W₃ := hWr3_sub.trans (hWr2_sub.trans (hWr1_sub.trans hW'sub))
  let capture : Prop :=
    ∃ (V_add F_out : Finset G) (r_out : ℕ),
      F_E ⊆ F_out ∧ r_E ≤ r_out ∧
      (V_add.card : ℝ) ≤ s * Real.exp (20.5 * (Real.log s) ^ ((3 : ℝ) / 5)) ∧
      ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) ∧
      (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) ∧
      (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
        ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ)
  have captureFirst (hd1 : c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_d1.card : ℝ)) : capture := by
    refine hfinish_dense (k := i₁) hFElab hrElab hFlab_E hrlab_E
      ((Finset.filter_subset _ _).trans hWr3_W3) hd1 fun ω hω => ?_
    obtain ⟨hω3, hud⟩ := Finset.mem_filter.mp hω
    have hx := tripleCoord_mem (hW3_X ω (hWr3_W3 hω3)) i₁
    have hle_left' : v₁ (tripleCoord i₁ ω) - firstLetter ω ∈ ballOn F_lab r_lab :=
      ballOn_mono (hF23.trans hF3lab) (hr23.trans hr3lab)
        (hrob1_ok ω (hWr2_sub (hWr3_sub hω3))).1
    have hle_right : tripleCoord i₁ ω - (u₁ (tripleCoord i₁ ω) +
      v₁ (tripleCoord i₁ ω)) ∈
        ballOn F_lab r_lab := by
      cases sw₁ <;> [rw [add_comm]; skip] <;> exact ballOn_mono hFElab hrElab (hyz _ hx).2.2
    have herr := add_mem_ballOn hle_right hle_left'; rw [← two_mul] at herr
    rw [show tripleCoord i₁ ω = (u₁ (tripleCoord i₁ ω) + firstLetter ω) +
        ((tripleCoord i₁ ω - (u₁ (tripleCoord i₁ ω) + v₁ (tripleCoord i₁ ω))) +
          (v₁ (tripleCoord i₁ ω) - firstLetter ω)) by abel]
    exact Finset.add_mem_add (Finset.add_mem_add (Finset.mem_union_right _ hud)
      (Finset.mem_union_left _ (hc12 ω (hWr3_W3 hω3)).1)) herr
  have captureOther (hd1 : ¬ (c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_d1.card : ℝ))) : capture := by
    by_cases hd2 : c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_d2.card : ℝ)
    · refine hfinish_dense (k := i₂) hFElab hrElab hFlab_E hrlab_E
        ((Finset.filter_subset _ _).trans hWr3_W3) hd2 fun ω hω => ?_
      obtain ⟨hω3, hud⟩ := Finset.mem_filter.mp hω
      have hx := tripleCoord_mem (hW3_X ω (hWr3_W3 hω3)) i₂
      have hle_left' : v₂ (tripleCoord i₂ ω) - nextLetter ω ∈ ballOn F_lab r_lab :=
        ballOn_mono hF3lab hr3lab (hrob2_ok ω (hWr3_sub hω3)).1
      have hle_right : tripleCoord i₂ ω - (u₂ (tripleCoord i₂ ω) +
        v₂ (tripleCoord i₂ ω)) ∈
          ballOn F_lab r_lab := by
        cases sw₂ <;> [rw [add_comm]; skip] <;> exact ballOn_mono hFElab hrElab (hyz _ hx).2.2
      have herr := add_mem_ballOn hle_right hle_left'; rw [← two_mul] at herr
      rw [show tripleCoord i₂ ω = (u₂ (tripleCoord i₂ ω) + nextLetter ω) +
          ((tripleCoord i₂ ω - (u₂ (tripleCoord i₂ ω) + v₂ (tripleCoord i₂ ω))) +
            (v₂ (tripleCoord i₂ ω) - nextLetter ω)) by abel]
      exact Finset.add_mem_add (Finset.add_mem_add (Finset.mem_union_right _ hud)
        (Finset.mem_union_left _ (hc12 ω (hWr3_W3 hω3)).2)) herr
    · by_cases hd3 : c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_d3.card : ℝ)
      · refine hfinish_dense (k := i₃) hFElab hrElab hFlab_E hrlab_E
          ((Finset.filter_subset _ _).trans hWr3_W3) hd3 fun ω hω => ?_
        obtain ⟨hω3, ha, hb⟩ := Finset.mem_filter.mp hω
        have hx := tripleCoord_mem (hW3_X ω (hWr3_W3 hω3)) i₃
        have hle_right : tripleCoord i₃ ω -
            (a₃ (tripleCoord i₃ ω) + b₃ (tripleCoord i₃ ω)) ∈
            ballOn F_lab (2 * r_lab) := by
          have h' : tripleCoord i₃ ω -
              (a₃ (tripleCoord i₃ ω) + b₃ (tripleCoord i₃ ω)) ∈
              ballOn F_lab r_lab := by
            cases sw₃ <;> [skip; rw [add_comm]] <;> exact ballOn_mono hFElab hrElab
              (hyz _ hx).2.2
          exact ballOn_mono Subset.rfl (by omega) h'
        rw [show tripleCoord i₃ ω = (a₃ (tripleCoord i₃ ω) + b₃ (tripleCoord i₃ ω)) +
            (tripleCoord i₃ ω -
              (a₃ (tripleCoord i₃ ω) + b₃ (tripleCoord i₃ ω))) by abel]
        exact Finset.add_mem_add (Finset.add_mem_add (Finset.mem_union_right _ ha)
          (Finset.mem_union_right _ hb)) hle_right
      · by_cases hs1_c : c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_s1.card : ℝ)
        · have hi13 : i₁ ≠ i₃ := by
            rw [hi3]; revert hi12; fin_cases i₁ <;> fin_cases i₂ <;> decide
          refine hfinish_sparse (u_a := u₁) (v_a := v₁) (u_b := a₃) (v_b := b₃)
            hi13 hFElab hrElab hFlab_E hrlab_E
            ((Finset.filter_subset _ _).trans hWr3_W3) hs1_c
            (fun x _ => by cases sw₁ <;> simp [u₁, v₁])
            (fun x _ => by cases sw₃ <;> simp [a₃, b₃]) fun ω hω => ?_
          obtain ⟨hω3, hnd1, hnda⟩ := Finset.mem_filter.mp hω
          have hle_left := hrob1_ok ω (hWr2_sub (hWr3_sub hω3))
          have hthird := hrob3_ok ω hω3
          have hv1 : v₁ (tripleCoord i₁ ω) ∈ V + ballOn F_lab r_lab := by
            rw [show v₁ (tripleCoord i₁ ω) =
              firstLetter ω + (v₁ (tripleCoord i₁ ω) - firstLetter ω) by abel]
            exact Finset.add_mem_add (hc12 ω (hWr3_W3 hω3)).1
              (ballOn_mono (hF23.trans hF3lab) (hr23.trans hr3lab) hle_left.1)
          obtain ⟨r, hrR, e0, he0, hsum0⟩ :=
            Finset.mem_add.mp (hA2_spec ω (hWr1_sub (hWr2_sub (hWr3_sub hω3)))).2.2.2.1
          have herr := add_mem_ballOn
            (ballOn_mono ((hF12.trans hF23).trans hF3lab) ((hr12.trans hr23).trans hr3lab) he0)
            (add_mem_ballOn (ballOn_mono (hF23.trans hF3lab) (hr23.trans hr3lab)
              hle_left.2) hthird.1)
          rw [show r_lab + (r_lab + r_lab) = 3 * r_lab by omega] at herr
          have hsum_mem : u₁ (tripleCoord i₁ ω) + a₃ (tripleCoord i₃ ω) ∈
              R_S + ballOn F_lab (3 * r_lab) := by
            rw [show u₁ (tripleCoord i₁ ω) + a₃ (tripleCoord i₃ ω) =
                r + (e0 +
                  ((u₁ (tripleCoord i₁ ω) - leftValue ω) +
                  (a₃ (tripleCoord i₃ ω) - leftEntry ω))) by
              have : leftValue ω + leftEntry ω = r + e0 := hsum0.symm
              calc _ = (leftValue ω + leftEntry ω) + ((u₁ (tripleCoord i₁ ω) -
                leftValue ω) +
                      (a₃ (tripleCoord i₃ ω) - leftEntry ω)) := by abel
                _ = _ := by rw [this]; abel]
            exact Finset.add_mem_add hrR herr
          exact ⟨hv1, hnd1, hnda, hsum_mem⟩
        · have hs2_c : c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_s2.card : ℝ) := by
            linarith only [hW_r3_5sp, hsum5_le, lt_of_not_ge hd1, lt_of_not_ge hd2,
              lt_of_not_ge hd3, lt_of_not_ge hs1_c]
          have hi23 : i₂ ≠ i₃ := by
            rw [hi3]; revert hi12; fin_cases i₁ <;> fin_cases i₂ <;> decide
          refine hfinish_sparse (u_a := u₂) (v_a := v₂) (u_b := b₃) (v_b := a₃)
            hi23 hFElab hrElab hFlab_E hrlab_E
            ((Finset.filter_subset _ _).trans hWr3_W3) hs2_c
            (fun x _ => by cases sw₂ <;> simp [u₂, v₂])
            (fun x _ => by cases sw₃ <;> simp [a₃, b₃]) fun ω hω => ?_
          obtain ⟨hω3, hnd2, hndb⟩ := Finset.mem_filter.mp hω
          have hle_right := hrob2_ok ω (hWr3_sub hω3)
          have hthird := hrob3_ok ω hω3
          have hv2 : v₂ (tripleCoord i₂ ω) ∈ V + ballOn F_lab r_lab := by
            rw [show v₂ (tripleCoord i₂ ω) =
              nextLetter ω + (v₂ (tripleCoord i₂ ω) - nextLetter ω) by abel]
            exact Finset.add_mem_add (hc12 ω (hWr3_W3 hω3)).2 (ballOn_mono hF3lab hr3lab
              hle_right.1)
          obtain ⟨r, hrR, e0, he0, hsum0⟩ :=
            Finset.mem_add.mp (hA2_spec ω (hWr1_sub (hWr2_sub (hWr3_sub hω3)))).2.2.2.2
          have herr := add_mem_ballOn
            (ballOn_mono ((hF12.trans hF23).trans hF3lab) ((hr12.trans hr23).trans hr3lab) he0)
            (add_mem_ballOn (ballOn_mono hF3lab hr3lab hle_right.2) hthird.2)
          rw [show r_lab + (r_lab + r_lab) = 3 * r_lab by omega] at herr
          have hsum_mem : u₂ (tripleCoord i₂ ω) + b₃ (tripleCoord i₃ ω) ∈
              R_S + ballOn F_lab (3 * r_lab) := by
            rw [show u₂ (tripleCoord i₂ ω) + b₃ (tripleCoord i₃ ω) =
                r + (e0 +
                  ((u₂ (tripleCoord i₂ ω) - rightValue ω) +
                  (b₃ (tripleCoord i₃ ω) - rightEntry ω))) by
              have : rightValue ω + rightEntry ω = r + e0 := hsum0.symm
              calc _ = (rightValue ω + rightEntry ω) + ((u₂ (tripleCoord i₂ ω) -
                rightValue ω) +
                      (b₃ (tripleCoord i₃ ω) - rightEntry ω)) := by abel
                _ = _ := by rw [this]; abel]
            exact Finset.add_mem_add hrR herr
          exact ⟨hv2, hnd2, hndb, hsum_mem⟩
  exact Classical.byCases captureFirst captureOther

end MainTheorem

end TripleSums
