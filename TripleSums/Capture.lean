/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.BinaryCover

/-!
Heavy fibres allow capture by a small set of marks. For light fibres we derive a contradiction
from the packing hypothesis. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section CaptureEngine

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Absorb a captured basis `B` and iterated error ball `ballOn (ballOn F_P r_P) (2 * d)` into
a single enlarged ball `(F_P ∪ B, max r_P (|B| + 2 * d * r_P))`. -/
lemma signedBall_absorb_capture {F_P B D : Finset G} {r_P : ℕ}
    (hcov : D ⊆ ballOn B B.card + ballOn (ballOn F_P r_P) (2 * D.card)) :
    let F' := F_P ∪ B
    let r' := max r_P (B.card + 2 * D.card * r_P)
    F_P ⊆ F' ∧ r_P ≤ r' ∧ (F' \ F_P).card ≤ B.card ∧ D ⊆ ballOn F' r' := by
  intro F' r'
  refine ⟨Finset.subset_union_left, le_max_left _ _, ?_, ?_⟩
  · have hsub : F' \ F_P ⊆ B := fun x hx => by
      rcases Finset.mem_sdiff.mp hx with ⟨hu, hnot⟩
      rcases Finset.mem_union.mp hu with hF | hB
      · exact absurd hF hnot
      · exact hB
    exact Finset.card_le_card hsub
  · intro x hx
    rcases Finset.mem_add.mp (hcov hx) with ⟨b, hb, e, he, rfl⟩
    have hb' : b ∈ ballOn F' B.card :=
      ballOn_mono Finset.subset_union_right le_rfl hb
    have he' : e ∈ ballOn F' (2 * D.card * r_P) :=
      ballOn_mono Finset.subset_union_left le_rfl
        (ballOn_ballOn_subset F_P (2 * D.card) r_P he)
    exact ballOn_mono Subset.rfl (le_max_right _ _) (add_mem_ballOn hb' he')

/-- Uniform-space wrapper around `insertion_capture`: given `F ⊆ W_set` of density at least
`ρ`, parameter `p : Ω → β`, shift `z : β → G`,
  and letter maps `a` obeying the sum identity and
`Finset.filter.card` conditional ratio bounds on `F`, returns a subset `F' ⊆ F` of size at
least `(ρ / 2) * |W_set|` and a basis `B ⊆ F'.image (z ∘ p)` covering `F'`. -/
lemma insertion_capture_of_unif_subset
    {Ω β : Type*} [DecidableEq β]
    {W_set F : Finset Ω} (hFsub : F ⊆ W_set)
    {ρ : ℝ} (hρ : 0 < ρ) (hFdens : ρ * (W_set.card : ℝ) ≤ (F.card : ℝ))
    (p : Ω → β) (z : β → G)
    {r K : ℕ} (hK : 1 ≤ K) {R : Fin r → Finset G} (hR : ∀ j, (R j).Nonempty)
    (side : Fin r → Bool) (a : Ω → (j : Fin r) → ↥(R j))
    {P : Finset G} (hPsym : -P = P)
    {C_rat : ℝ}
    (hsum : ∀ ω ∈ F,
      z (p ω) - ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a ω j).val)) ∈ P)
    (hrat : ∀ ω ∈ F, ∀ (b : Bool) (J : Finset (Fin r)), J.Nonempty →
      (∀ j ∈ J, side j = b) →
      ((W_set.filter fun t => p t = p ω ∧ ∀ j : ↥J, a t j.val = a ω j.val).card : ℝ) /
        ((W_set.filter fun t => p t = p ω).card : ℝ) ≤
        C_rat * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R j).card : ℝ)) :
    ∃ (F' : Finset Ω) (B : Finset G),
      F' ⊆ F ∧
      (ρ / 2) * (W_set.card : ℝ) ≤ (F'.card : ℝ) ∧
      B ⊆ F'.image (fun ω => z (p ω)) ∧
      (B.card : ℝ) ≤ 64 * (3 : ℝ) ^ r * max 1 (2 * C_rat / ρ) *
        (3 + 2 * (K : ℝ) * ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2) ∧
      ∀ ω ∈ F', z (p ω) ∈ ballOn B B.card +
        ballOn P (2 * (F'.image (fun ω => z (p ω))).card) := by
  classical
  let F' := F.filter fun ω =>
    (ρ / 2) * ((W_set.filter fun t => p t = p ω).card : ℝ) ≤
      ((F.filter fun t => p t = p ω).card : ℝ)
  have hF'sub : F' ⊆ F := Finset.filter_subset _ _
  -- Heavy-fibre pruning retains at least `(ρ / 2) * |W_set|` elements.
  have hF'_card : (ρ / 2) * (W_set.card : ℝ) ≤ (F'.card : ℝ) := by
    let discarded := F \ F'
    have hbad_le : (discarded.card : ℝ) ≤ (ρ / 2) * (W_set.card : ℝ) := by
      have hfib_bad := Finset.card_eq_sum_card_fiberwise
        (f := p) (s := discarded) (t := W_set.image p)
        (fun ω hω => Finset.mem_image_of_mem p (hFsub (Finset.mem_sdiff.mp hω).1))
      have hfib_W := Finset.card_eq_sum_card_fiberwise
        (f := p) (s := W_set) (t := W_set.image p)
        (fun ω hω => Finset.mem_image_of_mem p hω)
      rw [hfib_bad, hfib_W, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rcases (discarded.filter fun ω => p ω = y).eq_empty_or_nonempty with he | ⟨ω₀,
        hω₀⟩
      · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
      · have hω₀_bad : ω₀ ∈ discarded := (Finset.mem_filter.mp hω₀).1
        have hp₀ : p ω₀ = y := (Finset.mem_filter.mp hω₀).2
        have hlt : ((F.filter fun t => p t = p ω₀).card : ℝ) <
            (ρ / 2) * ((W_set.filter fun t => p t = p ω₀).card : ℝ) := by
          by_contra hge
          push Not at hge
          exact (Finset.mem_sdiff.mp hω₀_bad).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hω₀_bad).1, hge⟩)
        rw [hp₀] at hlt
        have hsub_fib : (discarded.filter fun ω => p ω = y) ⊆ F.filter fun t => p t = y :=
          Finset.filter_subset_filter _ Finset.sdiff_subset
        have hle_fib : ((discarded.filter fun ω => p ω = y).card : ℝ) ≤
            ((F.filter fun t => p t = y).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_fib
        exact hle_fib.trans hlt.le
    have hsum_card : F'.card + discarded.card = F.card := by
      have hdis : Disjoint F' discarded := disjoint_sdiff_self_right
      rw [← Finset.card_union_of_disjoint hdis, Finset.union_sdiff_of_subset hF'sub]
    have hsum_cast : (F'.card : ℝ) + (discarded.card : ℝ) = (F.card : ℝ) := by
        exact_mod_cast hsum_card
    linarith
  -- Build insertion-capture witnesses on `D := F'.image (z ∘ p)`.
  let D := F'.image fun ω => z (p ω)
  let C : ℝ := max 1 (2 * C_rat / ρ)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hwit : ∀ d ∈ D, ∃ (W : Type) (_ : Fintype W) (ν : W → ℝ)
      (a_w : W → (j : Fin r) → ↥(R j)),
      (∀ w, 0 ≤ ν w) ∧ (∑ w, ν w = 1) ∧
      (∀ w, 0 < ν w →
        d - ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a_w w j).val) -
          (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a_w w j).val)) ∈ P) ∧
      (∀ (b : Bool) (J : Finset (Fin r)), J.Nonempty → (∀ j ∈ J, side j = b) →
        ∀ t : (j : ↥J) → ↥(R j.val),
          ∑ w ∈ Finset.univ.filter (fun w => ∀ j : ↥J, a_w w j.val = t j), ν w ≤
            C * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R j).card : ℝ)) := by
    intro d hd
    obtain ⟨ω₀, hω₀F', hd_eq⟩ := Finset.mem_image.mp hd
    have hω₀F : ω₀ ∈ F := hF'sub hω₀F'
    have hfib_ge : (ρ / 2) * ((W_set.filter fun t => p t = p ω₀).card : ℝ) ≤
        ((F.filter fun t => p t = p ω₀).card : ℝ) := (Finset.mem_filter.mp hω₀F').2
    let F_p := F.filter fun t => p t = p ω₀
    have hFp_ne : F_p.Nonempty := ⟨ω₀, Finset.mem_filter.mpr ⟨hω₀F, rfl⟩⟩
    let N : ℕ := F_p.card
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFp_ne)
    let eF : Fin (Fintype.card ↥F_p) ≃ ↥F_p := (Fintype.equivFin ↥F_p).symm
    have hcard_eq : (Fintype.card ↥F_p : ℝ) = (N : ℝ) := by simp [N]
    refine ⟨Fin (Fintype.card ↥F_p), inferInstance,
      fun _ => (N : ℝ)⁻¹, fun i => a (eF i).val, ?_, ?_, ?_, ?_⟩
    · intro _; exact inv_nonneg.mpr hN_pos.le
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard_eq,
        mul_inv_cancel₀ hN_pos.ne']
    · intro i _
      have hiF : (eF i).val ∈ F := (Finset.mem_filter.mp (eF i).prop).1
      have hip : p (eF i).val = p ω₀ := (Finset.mem_filter.mp (eF i).prop).2
      rw [← hd_eq, ← hip]
      exact hsum (eF i).val hiF
    · intro b J hJne hJside t
      rw [Finset.sum_const, nsmul_eq_mul]
      let S_t := F_p.filter fun ω => ∀ j : ↥J, a ω j.val = t j
      have hcard_filt : (Finset.univ.filter fun i : Fin (Fintype.card ↥F_p) =>
          ∀ j : ↥J, a (eF i).val j.val = t j).card = S_t.card := by
        refine Finset.card_bij (fun i _ => (eF i).val)
          (fun i hi => Finset.mem_filter.mpr ⟨(eF i).prop, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => eF.injective (Subtype.ext h))
          (fun ω hω => ⟨eF.symm ⟨ω, (Finset.mem_filter.mp hω).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa using (Finset.mem_filter.mp hω).2⟩,
            by simp⟩)
      rw [hcard_filt, ← div_eq_mul_inv]
      rcases S_t.eq_empty_or_nonempty with hSe | ⟨ω₁, hω₁⟩
      · rw [hSe, Finset.card_empty, Nat.cast_zero, zero_div]
        have hprod_pos : 0 < ∏ j ∈ J, ((R j).card : ℝ) :=
          Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (hR j))
        positivity
      · have hω₁_Fp : ω₁ ∈ F_p := (Finset.mem_filter.mp hω₁).1
        have hω₁_F : ω₁ ∈ F := (Finset.mem_filter.mp hω₁_Fp).1
        have hp₁ : p ω₁ = p ω₀ := (Finset.mem_filter.mp hω₁_Fp).2
        have ha₁ : ∀ j : ↥J, a ω₁ j.val = t j := (Finset.mem_filter.mp hω₁).2
        have hSt_sub : S_t ⊆ W_set.filter fun u => p u = p ω₁ ∧
            ∀ j : ↥J, a u j.val = a ω₁ j.val := by
          intro u hu
          have hu_Fp := (Finset.mem_filter.mp hu).1
          exact Finset.mem_filter.mpr ⟨hFsub (Finset.mem_filter.mp hu_Fp).1,
            (Finset.mem_filter.mp hu_Fp).2.trans hp₁.symm,
            fun j => ((Finset.mem_filter.mp hu).2 j).trans (ha₁ j).symm⟩
        have hW_pos : (0 : ℝ) < ((W_set.filter fun u => p u = p ω₁).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ω₁,
            Finset.mem_filter.mpr ⟨hFsub hω₁_F, rfl⟩⟩)
        have hN_ge : (ρ / 2) * ((W_set.filter fun u => p u = p ω₁).card : ℝ) ≤ (N : ℝ) :=
            by
          dsimp only [N, F_p]; simpa only [hp₁] using hfib_ge
        have hrat₁ := hrat ω₁ hω₁_F b J hJne hJside
        have hSt_le : (S_t.card : ℝ) ≤
            ((W_set.filter fun u =>
              p u = p ω₁ ∧ ∀ j : ↥J, a u j.val = a ω₁ j.val).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hSt_sub
        have hprod_pos : 0 < ∏ j ∈ J, ((R j).card : ℝ) :=
          Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (hR j))
        calc (S_t.card : ℝ) / (N : ℝ)
            ≤ ((W_set.filter fun u => p u = p ω₁ ∧
                  ∀ j : ↥J, a u j.val = a ω₁ j.val).card : ℝ) /
                ((ρ / 2) * ((W_set.filter fun u => p u = p ω₁).card : ℝ)) :=
              div_le_div₀ (Nat.cast_nonneg _) hSt_le (mul_pos (by positivity) hW_pos) hN_ge
          _ = (2 / ρ) * (((W_set.filter fun u => p u = p ω₁ ∧
                  ∀ j : ↥J, a u j.val = a ω₁ j.val).card : ℝ) /
                ((W_set.filter fun u => p u = p ω₁).card : ℝ)) := by field_simp
          _ ≤ (2 / ρ) * (C_rat * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R j).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hrat₁ (by positivity)
          _ = (2 * C_rat / ρ) * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R j).card : ℝ) := by ring
          _ ≤ C * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R j).card : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hprod_pos.le
  obtain ⟨B, hBD, hBcard, hBcov⟩ := insertion_capture hK hR side hPsym hC1 hwit
  exact ⟨F', B, hF'sub, hF'_card, hBD, hBcard, fun ω hω =>
    hBcov (Finset.mem_image_of_mem _ hω)⟩

omit [AddCommGroup G] [DecidableEq G] in
/-- Convert an insertion-capture basis bound into a clean `s ^ β` bound. -/
lemma capture_basis_le_rpow {r K : ℕ} {R : Fin r → Finset G} {C s α β : ℝ}
    (hs2 : 2 ≤ s) (hC : 0 < C) (hα : 0 < α) (hR : ∀ j, (R j).Nonempty)
    (hRle : ∀ j, ((R j).card : ℝ) ≤ s ^ (3 : ℝ))
    (hK_le : (K : ℝ) ≤ 2 * s ^ α)
    (hbig : 64 * (3 : ℝ) ^ r * C * (3 + 32 * (r : ℝ) * Real.log s) ≤ s ^ (β - α)) :
    64 * (3 : ℝ) ^ r * C *
      (3 + 2 * (K : ℝ) * ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2) ≤
      s ^ β := by
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h; exact h
  have hlogs : 0 < Real.log s := Real.log_pos hs1
  have hsum_le : ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2 ≤
      8 * (r : ℝ) * Real.log s := by
    have hterm : ∀ j : Fin r,
        Real.log (2 * ((R j).card : ℝ)) / Real.log 2 ≤ 8 * Real.log s := by
      intro j
      have h2R : 2 * ((R j).card : ℝ) ≤ s ^ (4 : ℝ) := by
        calc 2 * ((R j).card : ℝ) ≤ s ^ (1 : ℝ) * s ^ (3 : ℝ) :=
              mul_le_mul (by rwa [Real.rpow_one]) (hRle j) (by positivity) (by positivity)
          _ = s ^ (4 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      have hlog_le : Real.log (2 * ((R j).card : ℝ)) ≤ 4 * Real.log s := by
        calc Real.log (2 * ((R j).card : ℝ))
            ≤ Real.log (s ^ (4 : ℝ)) := Real.log_le_log (by
              have : (1 : ℝ) ≤ ((R j).card : ℝ) := by
                  exact_mod_cast Finset.card_pos.mpr (hR j)
              positivity) h2R
          _ = 4 * Real.log s := Real.log_rpow hs0 4
      rw [div_le_iff₀ hlog2]
      nlinarith only [hlog_le, hlog2_ge, hlogs]
    calc ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2
        ≤ ∑ _j : Fin r, (8 * Real.log s) := Finset.sum_le_sum fun j _ => hterm j
      _ = 8 * (r : ℝ) * Real.log s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hleft : 3 + 2 * (K : ℝ) * ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2 ≤
      (3 + 32 * (r : ℝ) * Real.log s) * s ^ α := by
    have hsα_ge1 : 1 ≤ s ^ α := Real.one_le_rpow hs1.le hα.le
    have hsum_nn : 0 ≤ ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2 :=
      Finset.sum_nonneg fun j _ => div_nonneg (Real.log_nonneg (by
        have : (1 : ℝ) ≤ ((R j).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (hR j)
        linarith)) hlog2.le
    have hprod_le : 2 * (K : ℝ) * ∑ j : Fin r,
        Real.log (2 * ((R j).card : ℝ)) / Real.log 2 ≤
        32 * (r : ℝ) * Real.log s * s ^ α := by
      calc 2 * (K : ℝ) * ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2
          ≤ 2 * (2 * s ^ α) * (8 * (r : ℝ) * Real.log s) :=
            mul_le_mul (by linarith) hsum_le hsum_nn (by positivity)
        _ = 32 * (r : ℝ) * Real.log s * s ^ α := by ring
    nlinarith only [hsα_ge1, hprod_le]
  calc 64 * (3 : ℝ) ^ r * C *
        (3 + 2 * (K : ℝ) * ∑ j : Fin r, Real.log (2 * ((R j).card : ℝ)) / Real.log 2)
      ≤ 64 * (3 : ℝ) ^ r * C * ((3 + 32 * (r : ℝ) * Real.log s) * s ^ α) :=
        mul_le_mul_of_nonneg_left hleft (by positivity)
    _ = (64 * (3 : ℝ) ^ r * C * (3 + 32 * (r : ℝ) * Real.log s)) * s ^ α := by ring
    _ ≤ s ^ (β - α) * s ^ α := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = s ^ β := by rw [← Real.rpow_add hs0, sub_add_cancel]

/-- Auxiliary polynomial-vs-rpow bound: `C * (1 + log s) ≤ s ^ α` for large `s`. -/
lemma poly_log_le_rpow {C α s : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hs : Real.exp (max 2 ((Real.log (4 * C / α + 2) + 2) / (α / 2))) ≤ s) :
    C * (1 + Real.log s) ≤ s ^ α := by
  have hlog : max 2 ((Real.log (4 * C / α + 2) + 2) / (α / 2)) ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs2 : 2 ≤ Real.log s := (le_max_left _ _).trans hlog
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hhalf : Real.log (4 * C / α + 2) + 2 ≤ (α / 2) * Real.log s := by
    have htrans_left := (le_max_right _ _).trans hlog
    have hright := mul_le_mul_of_nonneg_left htrans_left (show (0 : ℝ) ≤ α / 2 by positivity)
    rwa [mul_div_cancel₀ _ (show α / 2 ≠ 0 by positivity)] at hright
  have hC_bound : 4 * C / α ≤ s ^ (α / 2) := by
    rw [Real.rpow_def_of_pos hs0]
    have hpos : 0 < 4 * C / α + 2 := by positivity
    calc 4 * C / α ≤ 4 * C / α + 2 := by linarith
      _ = Real.exp (Real.log (4 * C / α + 2)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (Real.log s * (α / 2)) := Real.exp_le_exp.mpr (by linarith)
  have h1l : 1 + Real.log s ≤ 2 * Real.log s := by linarith
  have hstep : (α / 2) * Real.log s ≤ s ^ (α / 2) := by
    rw [Real.rpow_def_of_pos hs0]
    linarith [Real.add_one_le_exp (Real.log s * (α / 2))]
  calc C * (1 + Real.log s)
      ≤ C * (2 * Real.log s) := mul_le_mul_of_nonneg_left h1l hC.le
    _ = (4 * C / α) * ((α / 2) * Real.log s) := by field_simp; ring
    _ ≤ s ^ (α / 2) * s ^ (α / 2) := mul_le_mul hC_bound hstep (by positivity) (by positivity)
    _ = s ^ α := by rw [← Real.rpow_add hs0]; ring_nf

/-- Sum of `≤ 2` elements of `letters` (with `0 ∈ letters`) lies in `letters + letters`. -/
lemma sum_le_two_mem_add {ι : Type*} {V : Finset G} (hV_mem : 0 ∈ V) {J : Finset ι}
    (hJ : J.card ≤ 2) (f : ι → G) (hf : ∀ m ∈ J, f m ∈ V) :
    ∑ m ∈ J, f m ∈ V + V := by
  classical
  have hcard : J.card = 0 ∨ J.card = 1 ∨ J.card = 2 := by omega
  rcases hcard with h0c | h1c | h2c
  · rw [Finset.card_eq_zero.mp h0c, Finset.sum_empty]
    simpa using Finset.add_mem_add hV_mem hV_mem
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1c
    rw [Finset.sum_singleton]
    simpa using Finset.add_mem_add (hf a (Finset.mem_singleton_self a)) hV_mem
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2c
    rw [Finset.sum_pair hab]
    exact Finset.add_mem_add (hf a (by simp)) (hf b (by simp))

end CaptureEngine

section FinitaryRobustness

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Given a dense heavy subset `Ω_h ⊆ Ω₁` where `N(aux, c, u) ≥
  s ^ 0.94` and `u + v ≈ c + w
(mod 2 errors)`, captures `u - c` and `v - w` inside a single small ball `(F_rob, r_rob)`. -/
lemma robustness_heavy_capture
    {β : Type*} [DecidableEq β]
    {R₀ marks V_u V_v V_c V_w : Finset G} {radius : ℕ} {Idx : Finset β}
    {Ω₁ Ω_h : Finset (G × β)} {s c_Ω : ℝ}
    (hs2 : 2 ≤ s) (hcΩ : 0 < c_Ω) (hradius : 1 ≤ radius)
    (hR₀ : R₀.Nonempty) (hAux : Idx.Nonempty)
    (hVv : V_v.Nonempty) (hVw : V_w.Nonempty)
    (hVu_le : (V_u.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hVv_le : (V_v.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hVc_le : (V_c.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hVw_le : (V_w.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hΩ₁_le : (Ω₁.card : ℝ) ≤ (R₀.card : ℝ) * (Idx.card : ℝ))
    (hΩh_sub : Ω_h ⊆ Ω₁)
    (hΩh_ge : (c_Ω / 16) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (Ω_h.card : ℝ))
    (input output letter witness : G × β → G)
    (hu_mem : ∀ ω ∈ Ω₁, input ω ∈ V_u) (hv_mem : ∀ ω ∈ Ω₁, output ω ∈ V_v)
    (hc_mem : ∀ ω ∈ Ω₁, letter ω ∈ V_c) (hw_mem : ∀ ω ∈ Ω₁, witness ω ∈ V_w)
    (hsum_eq : ∀ ω ∈ Ω₁, (input ω + output ω) - (letter ω + witness ω) ∈
      ballOn marks (2 * radius))
    (hinj_uv : ∀ t₁ ∈ Ω₁, ∀ t₂ ∈ Ω₁, t₁.2 = t₂.2 → input t₁ =
      input t₂ →
      output t₁ = output t₂ → t₁ = t₂)
    (hinj_cw : ∀ t₁ ∈ Ω₁, ∀ t₂ ∈ Ω₁, t₁.2 = t₂.2 → letter t₁ =
      letter t₂ →
      witness t₁ = witness t₂ → t₁ = t₂)
    (hN_lb : ∀ ω ∈ Ω_h,
      s ^ (0.94 : ℝ) ≤
        ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ input t =
          input ω).card : ℝ))
    (hS_cap : 64 * (3 : ℝ) ^ (2 : ℕ) * max 1 (2 * 1 / (c_Ω / 16)) *
      (3 + 32 * (2 : ℝ) * Real.log s) ≤ s ^ (0.15 : ℝ))
    (hS_rpow : (10 : ℝ) * s ^ (2.0002 : ℝ) ≤ s ^ (12 : ℝ)) :
    ∃ (F_rob : Finset G) (r_rob : ℕ) (Ω_rob : Finset (G × β)),
      marks ⊆ F_rob ∧ radius ≤ r_rob ∧
      ((F_rob \ marks).card : ℝ) ≤ s ^ (0.3 : ℝ) ∧
      (r_rob : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) ∧
      Ω_rob ⊆ Ω_h ∧
      (c_Ω / 32) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (Ω_rob.card : ℝ) ∧
      ∀ ω ∈ Ω_rob,
        input ω - letter ω ∈ ballOn F_rob r_rob ∧ output ω - witness ω ∈
          ballOn F_rob r_rob :=
          by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hR₀_pos : (0 : ℝ) < (R₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR₀)
  have hAux_pos : (0 : ℝ) < (Idx.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAux)
  have hΩh_pos : (0 : ℝ) < (Ω_h.card : ℝ) :=
    lt_of_lt_of_le (by positivity) hΩh_ge
  have hΩ₁_ne : Ω₁.Nonempty :=
    (Finset.card_pos.mp (by exact_mod_cast hΩh_pos)).mono hΩh_sub
  have hΩh_dens : (c_Ω / 16) * (Ω₁.card : ℝ) ≤ (Ω_h.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hΩ₁_le (by positivity)).trans (by linarith)
  let K₂ : ℕ := Nat.ceil (s ^ (0.15 : ℝ))
  have hK₂_ge : s ^ (0.15 : ℝ) ≤ (K₂ : ℝ) := Nat.le_ceil _
  have hK₂_pos : 1 ≤ K₂ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hs0 _)
  have hK₂_le : (K₂ : ℝ) ≤ 2 * s ^ (0.15 : ℝ) := by
    have hleft := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs0 (0.15 : ℝ)).le
    have hs_one : (1 : ℝ) ≤ s ^ (0.15 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    dsimp only [K₂]; linarith
  let R_alph : Fin 2 → Finset G := fun j => if j = 0 then V_w else V_v
  have hR_ne : ∀ j : Fin 2, (R_alph j).Nonempty := fun j => by
    fin_cases j <;> simp [R_alph, hVw, hVv]
  have hR_le3 : ∀ j : Fin 2, ((R_alph j).card : ℝ) ≤ s ^ (3 : ℝ) := fun j => by
    have hle1 : ((R_alph j).card : ℝ) ≤ s ^ (1.0001 : ℝ) := by
      fin_cases j <;> simpa [R_alph] using (by first | exact hVw_le | exact hVv_le)
    exact hle1.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
  let side : Fin 2 → Bool := fun j => if j = 0 then true else false
  let p_map : G × β → β × G × G := fun ω => (ω.2, letter ω, input ω)
  let z_map : β × G × G → G := fun q => q.2.2 - q.2.1
  let w_def : ↥V_w := ⟨hVw.choose, hVw.choose_spec⟩
  let v_def : ↥V_v := ⟨hVv.choose, hVv.choose_spec⟩
  let a_map (ω : G × β) (j : Fin 2) : ↥(R_alph j) :=
    if hj : j = 0 then
      ⟨if h : ω ∈ Ω₁ then witness ω else w_def.val, by
        simp only [R_alph, hj, ↓reduceIte]; split_ifs with h
        · exact hw_mem ω h
        · exact w_def.prop⟩
    else
      ⟨if h : ω ∈ Ω₁ then output ω else v_def.val, by
        simp only [R_alph, hj, ↓reduceIte]; split_ifs with h
        · exact hv_mem ω h
        · exact v_def.prop⟩
  have hsum_id : ∀ ω ∈ Ω_h,
      z_map (p_map ω) -
        ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a_map ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a_map ω j).val)) ∈
        ballOn marks (2 * radius) := by
    intro ω hω
    have hω₁ : ω ∈ Ω₁ := hΩh_sub hω
    have ht : (Finset.univ.filter fun j : Fin 2 => side j = true) = {0} := by
      ext j; fin_cases j <;> simp [side]
    have hf : (Finset.univ.filter fun j : Fin 2 => side j = false) = {1} := by
      ext j; fin_cases j <;> simp [side]
    rw [ht, hf, Finset.sum_singleton, Finset.sum_singleton]
    have ha0 : (a_map ω 0).val = witness ω := by simp [a_map, hω₁]
    have ha1 : (a_map ω 1).val = output ω := by simp [a_map, hω₁]
    rw [ha0, ha1]
    have halg : z_map (p_map ω) - (witness ω - output ω) = (input ω + output ω) -
      (letter ω + witness ω) := by
      dsimp only [z_map, p_map]; abel
    rw [halg]; exact hsum_eq ω hω₁
  have hrat : ∀ ω ∈ Ω_h, ∀ (b : Bool) (J : Finset (Fin 2)), J.Nonempty →
      (∀ j ∈ J, side j = b) →
      ((Ω₁.filter fun t =>
        p_map t = p_map ω ∧ ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) /
        ((Ω₁.filter fun t => p_map t = p_map ω).card : ℝ) ≤
        1 * (K₂ : ℝ) ^ J.card / ∏ j ∈ J, ((R_alph j).card : ℝ) := by
    intro ω hω b J hJne hJside
    have hω₁ : ω ∈ Ω₁ := hΩh_sub hω
    have hJ_single : J = {0} ∨ J = {1} := by
      cases b
      · right; ext j; fin_cases j
        · change (0 : Fin 2) ∈ J ↔ (0 : Fin 2) ∈ ({1} : Finset (Fin 2))
          simp only [Finset.mem_singleton, show (0 : Fin 2) ≠ 1 by decide, iff_false]
          intro hcongrArg_zero; have := hJside 0 hcongrArg_zero; simp [side] at this
        · change (1 : Fin 2) ∈ J ↔ (1 : Fin 2) ∈ ({1} : Finset (Fin 2))
          simp only [Finset.mem_singleton, iff_true]
          rcases hJne with ⟨x, hx⟩; fin_cases x
          · have := hJside 0 hx; simp [side] at this
          · exact hx
      · left; ext j; fin_cases j
        · change (0 : Fin 2) ∈ J ↔ (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
          simp only [Finset.mem_singleton, iff_true]
          rcases hJne with ⟨x, hx⟩; fin_cases x
          · exact hx
          · have := hJside 1 hx; simp [side] at this
        · change (1 : Fin 2) ∈ J ↔ (1 : Fin 2) ∈ ({0} : Finset (Fin 2))
          simp only [Finset.mem_singleton, show (1 : Fin 2) ≠ 0 by decide, iff_false]
          intro hleft; have := hJside 1 hleft; simp [side] at this
    have hnum_le1 : ((Ω₁.filter fun t => p_map t = p_map ω ∧
        ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) ≤ 1 := by
      have hsub_sing : (Ω₁.filter fun t => p_map t = p_map ω ∧
          ∀ j : ↥J, a_map t j.val = a_map ω j.val) ⊆ {ω} := by
        intro t ht
        obtain ⟨ht₁, hp, ha⟩ := Finset.mem_filter.mp ht
        have hp' : t.2 = ω.2 ∧ letter t = letter ω ∧ input t = input ω := by
          simpa [p_map] using hp
        rw [Finset.mem_singleton]
        rcases hJ_single with rfl | rfl
        · have hcongr := congrArg Subtype.val (ha ⟨0, Finset.mem_singleton_self 0⟩)
          simp only [a_map, ↓reduceDIte, ht₁, hω₁] at hcongr
          exact hinj_cw t ht₁ ω hω₁ hp'.1 hp'.2.1 hcongr
        · have hleft := congrArg Subtype.val (ha ⟨1, Finset.mem_singleton_self 1⟩)
          simp only [a_map, one_ne_zero, ↓reduceDIte, ht₁, hω₁] at hleft
          exact hinj_uv t ht₁ ω hω₁ hp'.1 hp'.2.2 hleft
      exact_mod_cast (Finset.card_le_card hsub_sing).trans (by simp)
    have hden_ge : s ^ (0.94 : ℝ) ≤ ((Ω₁.filter fun t => p_map t = p_map ω).card : ℝ) :=
        by
      have heq : (Ω₁.filter fun t => p_map t = p_map ω) =
          (Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ input t = input ω) := by
        ext t; simp [p_map]
      rw [heq]; exact hN_lb ω hω
    have hratio_le : 1 / s ^ (0.94 : ℝ) ≤ (K₂ : ℝ) / s ^ (1.0001 : ℝ) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos hs0 _)]
      calc 1 * s ^ (1.0001 : ℝ) = s ^ (1.0001 : ℝ) := one_mul _
        _ ≤ s ^ (0.15 + 0.94 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
        _ = s ^ (0.15 : ℝ) * s ^ (0.94 : ℝ) := Real.rpow_add hs0 _ _
        _ ≤ (K₂ : ℝ) * s ^ (0.94 : ℝ) :=
            mul_le_mul_of_nonneg_right hK₂_ge (Real.rpow_pos_of_pos hs0 _).le
    rcases hJ_single with rfl | rfl
    · rw [Finset.card_singleton, pow_one, Finset.prod_singleton, one_mul]
      have hVw_pos : (0 : ℝ) < (V_w.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hVw)
      calc _ ≤ 1 / s ^ (0.94 : ℝ) :=
              div_le_div₀ zero_le_one hnum_le1 (Real.rpow_pos_of_pos hs0 _) hden_ge
        _ ≤ (K₂ : ℝ) / s ^ (1.0001 : ℝ) := hratio_le
        _ ≤ (K₂ : ℝ) / ((R_alph 0).card : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by simpa [R_alph] using hVw_pos)
              (by simpa [R_alph] using hVw_le)
    · rw [Finset.card_singleton, pow_one, Finset.prod_singleton, one_mul]
      have hVv_pos : (0 : ℝ) < (V_v.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hVv)
      calc _ ≤ 1 / s ^ (0.94 : ℝ) :=
              div_le_div₀ zero_le_one hnum_le1 (Real.rpow_pos_of_pos hs0 _) hden_ge
        _ ≤ (K₂ : ℝ) / s ^ (1.0001 : ℝ) := hratio_le
        _ ≤ (K₂ : ℝ) / ((R_alph 1).card : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by simpa [R_alph] using hVv_pos)
              (by simpa [R_alph] using hVv_le)
  have hΩ₁_pos : (0 : ℝ) < (Ω₁.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ₁_ne)
  let ρ_act : ℝ := (Ω_h.card : ℝ) / (Ω₁.card : ℝ)
  have hρ_act_ge : c_Ω / 16 ≤ ρ_act := by
    dsimp only [ρ_act]; rw [le_div_iff₀ hΩ₁_pos]
    exact (mul_le_mul_of_nonneg_left hΩ₁_le (by positivity)).trans (by linarith)
  have hρ_act_pos : 0 < ρ_act := lt_of_lt_of_le (by positivity) hρ_act_ge
  have hΩh_dens_act : ρ_act * (Ω₁.card : ℝ) ≤ (Ω_h.card : ℝ) := by
    dsimp only [ρ_act]; rw [div_mul_cancel₀ _ hΩ₁_pos.ne']
  obtain ⟨Ω_rob, B, hΩrob_sub, hΩrob_dens, hBD, hBcard, hBcov⟩ :=
    insertion_capture_of_unif_subset hΩh_sub hρ_act_pos hΩh_dens_act p_map z_map
      hK₂_pos hR_ne side a_map (neg_ballOn marks _)
      (C_rat := 1) hsum_id hrat
  have hC_le : max 1 (2 * 1 / ρ_act) ≤ max 1 (2 * 1 / (c_Ω / 16)) :=
    max_le_max le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity) hρ_act_ge)
  have hB_le : (B.card : ℝ) ≤ s ^ (0.3 : ℝ) := by
    have hbig' : 64 * (3 : ℝ) ^ (2 : ℕ) * max 1 (2 * 1 / ρ_act) *
        (3 + 32 * (2 : ℝ) * Real.log s) ≤ s ^ ((0.3 : ℝ) - 0.15) := by
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
      calc 64 * (3 : ℝ) ^ (2 : ℕ) * max 1 (2 * 1 / ρ_act) * (3 + 32 * (2 : ℝ) * Real.log s)
          ≤ 64 * (3 : ℝ) ^ (2 : ℕ) * max 1 (2 * 1 / (c_Ω / 16)) *
            (3 + 32 * (2 : ℝ) * Real.log s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le (by positivity))
              (by positivity)
        _ ≤ s ^ (0.15 : ℝ) := hS_cap
        _ = s ^ ((0.3 : ℝ) - 0.15) := by norm_num
    exact hBcard.trans
      (capture_basis_le_rpow hs2 (by positivity) (by norm_num) hR_ne hR_le3 hK₂_le
      hbig')
  let D := Ω_rob.image fun ω => z_map (p_map ω)
  have hD_le : (D.card : ℝ) ≤ s ^ (2.0002 : ℝ) := by
    have hDsub : D ⊆ (V_u ×ˢ V_c).image fun q => q.1 - q.2 := by
      intro d hd
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨(input ω, letter ω),
        Finset.mem_product.mpr ⟨hu_mem ω (hΩh_sub (hΩrob_sub hω)),
          hc_mem ω (hΩh_sub (hΩrob_sub hω))⟩, rfl⟩
    have hleft : (D.card : ℝ) ≤ (V_u.card : ℝ) * (V_c.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hDsub).trans
        (Finset.card_image_le.trans (by simp [Finset.card_product]))
    calc (D.card : ℝ) ≤ (V_u.card : ℝ) * (V_c.card : ℝ) := hleft
      _ ≤ s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) :=
          mul_le_mul hVu_le hVc_le (Nat.cast_nonneg _) (by positivity)
      _ = s ^ (2.0002 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
  have hDcov : D ⊆ ballOn B B.card + ballOn (ballOn marks (2 * radius)) (2 * D.card) :=
      by
    intro d hd
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
    exact hBcov ω hω
  obtain ⟨hFsub, hr_le1, hFdiff, hD_ball⟩ := signedBall_absorb_capture hDcov
  let F_rob := marks ∪ B
  let r_rob' := max (2 * radius) (B.card + 2 * D.card * (2 * radius))
  let r_rob := r_rob' + 2 * radius
  refine ⟨F_rob, r_rob, Ω_rob, hFsub, by omega,
    (by exact_mod_cast hFdiff : ((F_rob \ marks).card : ℝ) ≤ (B.card : ℝ)).trans hB_le, ?_,
    hΩrob_sub, ?_, ?_⟩
  · have hr_cast : (1 : ℝ) ≤ (radius : ℝ) := by exact_mod_cast hradius
    have hB_le_D : (B.card : ℝ) ≤ s ^ (2.0002 : ℝ) :=
      hB_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    have hr1 : (r_rob' : ℝ) ≤ 5 * s ^ (2.0002 : ℝ) * (radius : ℝ) := by
      have hs_ge1 : (1 : ℝ) ≤ s ^ (2.0002 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
      dsimp only [r_rob']; rw [Nat.cast_max]; refine max_le ?_ ?_
      · push_cast; nlinarith only [hs_ge1, hr_cast]
      · have hB_r : (B.card : ℝ) ≤ s ^ (2.0002 : ℝ) * (radius : ℝ) :=
          hB_le_D.trans (le_mul_of_one_le_right (by positivity) hr_cast)
        have hD_r : (D.card : ℝ) * (radius : ℝ) ≤ s ^ (2.0002 : ℝ) * (radius : ℝ) :=
          mul_le_mul_of_nonneg_right hD_le (by positivity)
        have hfourth : (2 : ℝ) * (D.card : ℝ) * (2 * (radius : ℝ)) =
            4 * ((D.card : ℝ) * (radius : ℝ)) := by
          ring
        have hfifth : 5 * s ^ (2.0002 : ℝ) * (radius : ℝ) =
            s ^ (2.0002 : ℝ) * (radius : ℝ) + 4 * (s ^ (2.0002 : ℝ) *
              (radius : ℝ)) := by ring
        push_cast; linarith only [hB_r, hD_r, hfourth, hfifth]
    have h2r : (2 * radius : ℝ) ≤ 2 * s ^ (2.0002 : ℝ) * (radius : ℝ) := by
      have hs_ge1 : (1 : ℝ) ≤ s ^ (2.0002 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
      nlinarith only [hs_ge1, hr_cast]
    calc (r_rob : ℝ) = (r_rob' : ℝ) + (2 * radius : ℝ) := by
          dsimp only [r_rob]; push_cast; ring
      _ ≤ 5 * s ^ (2.0002 : ℝ) * (radius : ℝ) + 2 * s ^ (2.0002 : ℝ) * (radius : ℝ) :=
          add_le_add hr1 h2r
      _ ≤ (10 * s ^ (2.0002 : ℝ)) * (radius : ℝ) := by
          have : (0 : ℝ) ≤ s ^ (2.0002 : ℝ) * (radius : ℝ) := by positivity
          nlinarith only [this]
      _ ≤ s ^ (12 : ℝ) * (radius : ℝ) := mul_le_mul_of_nonneg_right hS_rpow (by positivity)
  · have hhalf : (ρ_act / 2) * (Ω₁.card : ℝ) = (1 / 2 : ℝ) * (Ω_h.card : ℝ) := by
      dsimp only [ρ_act]; field_simp [hΩ₁_pos.ne']
    linarith [hΩrob_dens, hhalf, hΩh_ge]
  · intro ω hω
    have huc : input ω - letter ω ∈ ballOn F_rob r_rob' :=
      hD_ball (Finset.mem_image_of_mem _ hω)
    have huc' : input ω - letter ω ∈ ballOn F_rob r_rob :=
      ballOn_mono Subset.rfl (Nat.le_add_right _ _) huc
    have hsum := ballOn_mono hFsub le_rfl (hsum_eq ω (hΩh_sub (hΩrob_sub hω)))
    have hvw_eq : output ω - witness ω = ((input ω + output ω) - (letter ω + witness ω)) -
      (input ω - letter ω) :=
        by abel
    have hvw' : output ω - witness ω ∈ ballOn F_rob r_rob := by
      rw [hvw_eq, show r_rob = 2 * radius + r_rob' by dsimp only [r_rob]; omega]
      exact sub_mem_ballOn hsum huc
    exact ⟨huc', hvw'⟩

/-- Second half of `robustness_light_lt`: given the captured basis `B₁` and dense subset `F' ⊆
Ω_obs` where `letter` lies in `ballOn F₁ r₁`, contradict `PackingHalted` on `R₀`. -/
lemma light_packing_contradiction
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {β : Type*}
    {R₀ X_iso F₀ marks V_y V_z V_c V_w B₁ : Finset G} {r₀ radius M_mark M_rad : ℕ}
    {Idx : Finset β} {Ω_obs F' : Finset (G × β)} {c_Ω C_big s θ : ℝ}
    (hcΩ : 0 < c_Ω) (hs2 : 2 ≤ s) (hr_cur1 : 1 ≤ radius)
    (hR₀ : R₀.Nonempty) (hAux : Idx.Nonempty) (hXsub : X_iso ⊆ R₀)
    (hR₀_ge : s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (R₀.card : ℝ))
    (hVc_le : (V_c.card : ℝ) ≤
      s ^ (1.0001 : ℝ)) (hVw_le : (V_w.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hPack : PackingHalted R₀ F₀ r₀ M_mark M_rad θ)
    (hMmark : s ^ (0.97 : ℝ) ≤ (M_mark : ℝ))
    (hFcur_bud : ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ))
    (hrcur_bud : s ^ (20 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ))
    (hθ : θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hΩsub : Ω_obs ⊆ X_iso ×ˢ Idx) (hF'sub : F' ⊆ Ω_obs)
    (hF'_ge : (c_Ω / 16) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (F'.card : ℝ))
    (hB₁_le : (B₁.card : ℝ) ≤ s ^ (0.969 : ℝ))
    (h128_le : 128 / c_Ω + 10 ≤ C_big) (h100_le : 100 ≤ C_big)
    (hlogs1000 : 1000 ≤ Real.log s)
    (hCbig_s009 : C_big * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ (0.009 : ℝ))
    (hCbig_le_s004 : C_big ≤ s ^ (0.004 : ℝ))
    (hL2_le : ((Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ)) ^ 5 ≤ Real.log s)
    (leftPoint rightPoint letter witness : G × β → G)
    (hmem : ∀ ω ∈ Ω_obs, leftPoint ω ∈ V_y ∧ rightPoint ω ∈ V_z ∧ letter ω ∈
      V_c ∧
      witness ω ∈ V_w)
    (hcw : ∀ ω ∈ Ω_obs, ω.1 - (letter ω + witness ω) ∈ ballOn marks radius)
    (hB₁cov : ∀ ω ∈ F', letter ω ∈ ballOn B₁ B₁.card +
      ballOn (ballOn marks (2 * radius)) (2 * (F'.image letter).card)) :
    False := by
  classical
  have hs0 : 0 < s := by linarith only [hs2]
  have hs1 : 1 < s := by linarith only [hs2]
  have hR₀_pos : (0 : ℝ) < (R₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR₀)
  let D₁ := F'.image letter
  have hD₁_le : (D₁.card : ℝ) ≤ s ^ (1.0001 : ℝ) := by
    have hsub : D₁ ⊆ V_c := fun d hd => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
      exact (hmem ω (hF'sub hω)).2.2.1
    exact (by exact_mod_cast Finset.card_le_card hsub : (D₁.card : ℝ) ≤
      (V_c.card : ℝ)).trans hVc_le
  have hD₁cov : D₁ ⊆ ballOn B₁ B₁.card +
      ballOn (ballOn marks (2 * radius)) (2 * D₁.card) := fun d hd => by
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
    exact hB₁cov ω hω
  obtain ⟨hF₁sub, _, hF₁diff, hD₁ball⟩ := signedBall_absorb_capture hD₁cov
  let F₁ := marks ∪ B₁
  let r₁ := max (2 * radius) (B₁.card + 2 * D₁.card * (2 * radius))
  have hexSlice : ∃ idx ∈ Idx,
      (c_Ω / 16) * (R₀.card : ℝ) ≤ ((F'.filter fun ω => ω.2 = idx).card : ℝ) := by
    by_contra hall; push Not at hall
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := F') (t := Idx)
      (fun ω hω => (Finset.mem_product.mp (hΩsub (hF'sub hω))).2)
    have hlt : (F'.card : ℝ) < (c_Ω / 16) * (R₀.card : ℝ) * (Idx.card : ℝ) := by
      rw [hfib, Nat.cast_sum]
      calc ∑ aux ∈ Idx, ((F'.filter fun ω => ω.2 = aux).card : ℝ)
          < ∑ _aux ∈ Idx, ((c_Ω / 16) * (R₀.card : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hAux hall
        _ = (c_Ω / 16) * (R₀.card : ℝ) * (Idx.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith only [hF'_ge, hlt]
  obtain ⟨idx, _, hidx_ge⟩ := hexSlice
  let slice := F'.filter fun ω => ω.2 = idx
  let X_hit := slice.image Prod.fst
  have hXhit_sub : X_hit ⊆ R₀ := fun x hx => by
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
    exact hXsub (Finset.mem_product.mp (hΩsub (hF'sub (Finset.mem_filter.mp hω).1))).1
  have hXhit_card : X_hit.card = slice.card :=
    Finset.card_image_of_injOn fun ω₁ hfst ω₂ hsnd heq =>
      Prod.ext heq ((Finset.mem_filter.mp hfst).2.trans (Finset.mem_filter.mp hsnd).2.symm)
  let X_pair := X_hit.filter fun x => ∃ y ∈ X_hit, y ≠ x ∧ witness (x,
    idx) = witness (y, idx)
  have hXpair_ge : (X_hit.card : ℝ) - (V_w.card : ℝ) ≤ (X_pair.card : ℝ) := by
    let X_sing := X_hit \ X_pair
    have hsing_le : X_sing.card ≤ V_w.card := by
      have hinj : Set.InjOn (fun x => witness (x, idx)) (X_sing : Set G) := by
        intro x₁ hx₁ x₂ hx₂ heq
        by_contra hne
        have hdiff := Finset.mem_sdiff.mp hx₁
        have hdiff' := Finset.mem_sdiff.mp hx₂
        exact hdiff.2 (Finset.mem_filter.mpr ⟨hdiff.1, x₂, hdiff'.1, Ne.symm hne, heq⟩)
      have him_sub : X_sing.image (fun x => witness (x, idx)) ⊆ V_w := by
        intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨ω, hω, hxω⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1
        have hωeq : (x, idx) = ω := Prod.ext hxω.symm (Finset.mem_filter.mp hω).2.symm
        rw [hωeq]; exact (hmem ω (hF'sub (Finset.mem_filter.mp hω).1)).2.2.2
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card him_sub
    have hsum : X_pair.card + X_sing.card = X_hit.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hcardX_le : (X_sing.card : ℝ) ≤ (V_w.card : ℝ) := by exact_mod_cast hsing_le
    have hcardX_eq : (X_pair.card : ℝ) + (X_sing.card : ℝ) = (X_hit.card : ℝ) := by
        exact_mod_cast hsum
    linarith only [hcardX_le, hcardX_eq]
  have hFnew_le : (F₁ \ F₀).card ≤ M_mark := by
    have hsub : F₁ \ F₀ ⊆ (marks \ F₀) ∪ (F₁ \ marks) := fun x hx => by
      rcases Finset.mem_sdiff.mp hx with ⟨hdiff, hnot0⟩
      by_cases hc : x ∈ marks
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hnot0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hdiff, hc⟩)
    have hcardF₁_le : ((F₁ \ F₀).card : ℝ) ≤
        ((marks \ F₀).card : ℝ) + ((F₁ \ marks).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcardF₁_le' : ((F₁ \ marks).card : ℝ) ≤ s ^ (0.969 : ℝ) :=
      (by exact_mod_cast hF₁diff : ((F₁ \ marks).card : ℝ) ≤
        (B₁.card : ℝ)).trans hB₁_le
    have hs_le' : s ^ (0.969 : ℝ) ≤ (3 / 4 : ℝ) * s ^ (0.97 : ℝ) := by
      have hratio_le : (4 / 3 : ℝ) ≤ s ^ (0.001 : ℝ) := by
        have hlog43 : Real.log (4 / 3 : ℝ) ≤ (0.001 : ℝ) * Real.log s := by
          have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
          linarith only [hl, hlogs1000]
        rw [← Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hs0 _), Real.log_rpow hs0]
        exact hlog43
      have hmul : (4 / 3 : ℝ) * s ^ (0.969 : ℝ) ≤ s ^ (0.97 : ℝ) := by
        calc (4 / 3 : ℝ) * s ^ (0.969 : ℝ)
            ≤ s ^ (0.001 : ℝ) * s ^ (0.969 : ℝ) :=
              mul_le_mul_of_nonneg_right hratio_le (Real.rpow_pos_of_pos hs0 _).le
          _ = s ^ (0.97 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      linarith only [hmul]
    exact_mod_cast (by linarith only [hcardF₁_le, hcardF₁_le', hs_le', hFcur_bud, hMmark] :
      ((F₁ \ F₀).card : ℝ) ≤ (M_mark : ℝ))
  have hrad_le : 2 * r₁ + 2 * radius ≤ M_rad * r₀ := by
    have hr_cast : (1 : ℝ) ≤ (radius : ℝ) := by exact_mod_cast hr_cur1
    have hB₁_le_D : (B₁.card : ℝ) ≤ s ^ (1.0001 : ℝ) :=
      hB₁_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    have hs_ge1 : (1 : ℝ) ≤ s ^ (1.0001 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    have hr1 : (r₁ : ℝ) ≤ 5 * s ^ (1.0001 : ℝ) * (radius : ℝ) := by
      dsimp only [r₁]; rw [Nat.cast_max]; refine max_le ?_ ?_
      · push_cast; nlinarith only [hs_ge1, hr_cast]
      · have hB_r : (B₁.card : ℝ) ≤ s ^ (1.0001 : ℝ) * (radius : ℝ) :=
          hB₁_le_D.trans (le_mul_of_one_le_right (by positivity) hr_cast)
        have hD_r : (D₁.card : ℝ) * (radius : ℝ) ≤ s ^ (1.0001 : ℝ) * (radius : ℝ) :=
          mul_le_mul_of_nonneg_right hD₁_le (by positivity)
        have hfourth : (2 : ℝ) * (D₁.card : ℝ) * (2 * (radius : ℝ)) =
            4 * ((D₁.card : ℝ) * (radius : ℝ)) := by
          ring
        have hfifth : 5 * s ^ (1.0001 : ℝ) * (radius : ℝ) =
            s ^ (1.0001 : ℝ) * (radius : ℝ) + 4 * (s ^ (1.0001 : ℝ) *
              (radius : ℝ)) := by ring
        push_cast; linarith only [hB_r, hD_r, hfourth, hfifth]
    have hs_le : (12 : ℝ) * s ^ (1.0001 : ℝ) ≤ s ^ (20 : ℝ) := by
      have h12_le : (12 : ℝ) ≤ s ^ (0.004 : ℝ) :=
        (by norm_num : (12 : ℝ) ≤ 100).trans (h100_le.trans hCbig_le_s004)
      calc (12 : ℝ) * s ^ (1.0001 : ℝ) ≤ s ^ (0.004 : ℝ) * s ^ (1.0001 : ℝ) :=
            mul_le_mul_of_nonneg_right h12_le (Real.rpow_pos_of_pos hs0 _).le
        _ = s ^ (1.0041 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    have htot : ((2 * r₁ + 2 * radius : ℕ) : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) := by
      push_cast
      have hr₁_le : (2 : ℝ) * (r₁ : ℝ) + 2 * (radius : ℝ) ≤
          12 * s ^ (1.0001 : ℝ) * (radius : ℝ) := by
        nlinarith only [hr1, hs_ge1, hr_cast]
      exact hr₁_le.trans ((mul_le_mul_of_nonneg_right hs_le (by positivity)).trans
        (by simpa [Nat.cast_mul] using hrcur_bud))
    exact_mod_cast htot
  have hXpair_sub : X_pair ⊆ R₀.filter fun x => ∃ y ∈ R₀, y ≠ x ∧
      x - y ∈ ballOn (F₀ ∪ (F₁ \ F₀)) (M_rad * r₀) := by
    intro x hx
    obtain ⟨hx_hit, y, hy_hit, hyx, hweq⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hXhit_sub hx_hit, y, hXhit_sub hy_hit, hyx, ?_⟩
    obtain ⟨ω₁, hω₁, hx₁⟩ := Finset.mem_image.mp hx_hit
    obtain ⟨ω₂, hω₂, hy₂⟩ := Finset.mem_image.mp hy_hit
    have hω₁eq : (x, idx) = ω₁ := Prod.ext hx₁.symm (Finset.mem_filter.mp hω₁).2.symm
    have hω₂eq : (y, idx) = ω₂ := Prod.ext hy₂.symm (Finset.mem_filter.mp hω₂).2.symm
    have hxF : (x, idx) ∈ F' := hω₁eq ▸ (Finset.mem_filter.mp hω₁).1
    have hyF : (y, idx) ∈ F' := hω₂eq ▸ (Finset.mem_filter.mp hω₂).1
    have hc1 : letter (x, idx) ∈ ballOn F₁ r₁ :=
        hD₁ball (Finset.mem_image_of_mem _ hxF)
    have hc2 : letter (y, idx) ∈ ballOn F₁ r₁ :=
        hD₁ball (Finset.mem_image_of_mem _ hyF)
    have he1 : x - (letter (x, idx) + witness (x, idx)) ∈ ballOn F₁ radius :=
      ballOn_mono hF₁sub le_rfl (hcw (x, idx) (hF'sub hxF))
    have he2 : y - (letter (y, idx) + witness (y, idx)) ∈ ballOn F₁ radius :=
      ballOn_mono hF₁sub le_rfl (hcw (y, idx) (hF'sub hyF))
    have hdiff_eq : x - y = ((x - (letter (x, idx) + witness (x, idx))) -
        (y - (letter (y, idx) + witness (y, idx)))) + (letter (x, idx) -
          letter (y, idx)) := by
      rw [hweq]; abel
    have hmem1 : x - y ∈ ballOn F₁ (2 * r₁ + 2 * radius) := by
      rw [hdiff_eq, show 2 * r₁ + 2 * radius = (radius + radius) + (r₁ + r₁) by ring]
      exact add_mem_ballOn (sub_mem_ballOn he1 he2) (sub_mem_ballOn hc1 hc2)
    have hF₁eq : F₁ ⊆ F₀ ∪ (F₁ \ F₀) := fun g hg => by
      by_cases hzero : g ∈ F₀
      · exact Finset.mem_union_left _ hzero
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hg, hzero⟩)
    exact ballOn_mono hF₁eq hrad_le hmem1
  have hpair_le : (X_pair.card : ℝ) ≤ θ * (R₀.card : ℝ) :=
    (by exact_mod_cast Finset.card_le_card hXpair_sub :
      (X_pair.card : ℝ) ≤ _).trans (hPack (F₁ \ F₀) hFnew_le)
  have hVw_lt : (V_w.card : ℝ) ≤ (c_Ω / 32) * (R₀.card : ℝ) := by
    have hc_le : 32 / c_Ω ≤ C_big :=
      (by have hle : 32 / c_Ω ≤ 128 / c_Ω := div_le_div_of_nonneg_right (by norm_num) hcΩ.le
          linarith : 32 / c_Ω ≤ 128 / c_Ω + 10).trans h128_le
    have hstep : (32 / c_Ω) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        s ^ (0.009 : ℝ) :=
      (mul_le_mul_of_nonneg_right hc_le (Real.exp_pos _).le).trans hCbig_s009
    have hdiff : s ^ (1.0001 : ℝ) *
        ((32 / c_Ω) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5))) ≤
        s ^ (2 : ℝ) := by
      calc _ ≤ s ^ (1.0001 : ℝ) * s ^ (0.009 : ℝ) :=
            mul_le_mul_of_nonneg_left hstep (Real.rpow_pos_of_pos hs0 _).le
        _ = s ^ (1.0091 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    have hexp_inv : (Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)))⁻¹ =
        Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) := by rw [← Real.exp_neg]; congr 1; ring
    have hs_le'' : s ^ (1.0001 : ℝ) ≤
        (c_Ω / 32) * (s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) := by
      have hpos_f : 0 < (32 / c_Ω) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
        positivity
      have hdiff'' := (le_div_iff₀ hpos_f).mpr hdiff
      rw [div_eq_mul_inv, mul_inv, hexp_inv] at hdiff''
      calc s ^ (1.0001 : ℝ) ≤ s ^ (2 : ℝ) * ((32 / c_Ω)⁻¹ *
            Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) := hdiff''
        _ = _ := by field_simp
    exact hVw_le.trans (hs_le''.trans (mul_le_mul_of_nonneg_left hR₀_ge (by positivity)))
  have hθ_lt : θ < c_Ω / 32 := by
    have hdiff : Real.exp (2 * (Real.log s) ^ ((3 : ℝ) / 5)) > 32 / c_Ω := by
      have hlogmax_le : Real.log (max C_big 1) + 1002 + 1 ≤ (Real.log s) ^ ((3 : ℝ) / 5) := by
        have hnum_nn : 0 ≤ (Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ) := by
          have : 0 ≤ Real.log (max C_big 1) := Real.log_nonneg (le_max_right _ _)
          positivity
        have hpow1 : ((Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ)) ^ (3 : ℝ) ≤
            (Real.log s) ^ ((3 : ℝ) / 5) := by
          have hle' :
              (((Real.log (max C_big 1) + 1002 + 1) /
              (0.009 : ℝ)) ^ (5 : ℝ)) ^ ((3 : ℝ) / 5) ≤
              (Real.log s) ^ ((3 : ℝ) / 5) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hnum_nn _) (by simpa using hL2_le) (by norm_num)
          rwa [← Real.rpow_mul hnum_nn, show (5 : ℝ) * ((3 : ℝ) / 5) = 3 by norm_num] at hle'
        have h1ge : (1 : ℝ) ≤ (Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ) := by
          rw [le_div_iff₀ (by norm_num)]
          have : 0 ≤ Real.log (max C_big 1) := Real.log_nonneg (le_max_right _ _)
          linarith
        have hle3 : Real.log (max C_big 1) + 1002 + 1 ≤
            ((Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ)) ^ (3 : ℝ) := by
          calc Real.log (max C_big 1) + 1002 + 1
              ≤ (Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ) := by
                rw [le_div_iff₀ (by norm_num)]
                have : 0 ≤ Real.log (max C_big 1) := Real.log_nonneg (le_max_right _ _)
                linarith
            _ = ((Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ)) ^ (1 : ℝ) :=
                (Real.rpow_one _).symm
            _ ≤ ((Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ)) ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1ge (by norm_num)
        exact hle3.trans hpow1
      have hc_le : 32 / c_Ω ≤ max C_big 1 :=
        (by have hle : 32 / c_Ω ≤ 128 / c_Ω := div_le_div_of_nonneg_right (by norm_num) hcΩ.le
            linarith : 32 / c_Ω ≤ 128 / c_Ω + 10).trans
          (h128_le.trans (le_max_left _ _))
      have hlog32 : Real.log (32 / c_Ω) < 2 * (Real.log s) ^ ((3 : ℝ) / 5) := by
        have := Real.log_le_log (by positivity) hc_le
        have : 0 ≤ Real.log (max C_big 1) := Real.log_nonneg (le_max_right _ _)
        linarith
      calc 32 / c_Ω = Real.exp (Real.log (32 / c_Ω)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (2 * (Real.log s) ^ ((3 : ℝ) / 5)) := Real.exp_lt_exp.mpr hlog32
    have hexplog_lt : Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) < c_Ω / 32 := by
      rw [show -2 * (Real.log s) ^ ((3 : ℝ) / 5) = -(2 * (Real.log s) ^ ((3 : ℝ) / 5)) by ring,
        Real.exp_neg]
      have := (inv_lt_inv₀ (Real.exp_pos _) (by positivity)).mpr hdiff
      rwa [inv_div] at this
    exact hθ.trans_lt hexplog_lt
  have hXhit_ge : (c_Ω / 16) * (R₀.card : ℝ) ≤ (X_hit.card : ℝ) := by
    rw [hXhit_card]; exact hidx_ge
  nlinarith only [hXpair_ge, hpair_le, hVw_lt, hθ_lt, hXhit_ge, hR₀_pos]

end FinitaryRobustness

end TripleSums
