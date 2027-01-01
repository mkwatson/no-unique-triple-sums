/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Scales

/-!
We absorb the exceptional pairs at a fixed radius and account for the cost of the stable cells.
(Section 7 of the paper.)
-/

public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A F P V J : Finset G} {s : ℝ} {r : ℕ}

omit [AddCommGroup G] [DecidableEq G] in
/-- The matching marks and the diameter required by the projection are affordable. -/
lemma projection_budget (eb : LargeScaleBounds s) (hsq : s ^ 2 = (A.card : ℝ))
    (hP : (P.card : ℝ) ≤ s ^ (0.99991 : ℝ)) :
    (P.card : ℝ) ≤ s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 2) ∧
    ((200 * A.card + 100 : ℕ) : ℝ) ≤ s ^ (4 : ℝ) := by
  have hs := eb.hs_pos
  constructor
  · have hL : 1 ≤ Real.log s := by linarith only [eb.hlogs_25]
    have hu := Real.rpow_le_rpow_of_exponent_le hL
      (show (1 : ℝ) / 4 ≤ 3 / 5 by norm_num)
    refine hP.trans ((Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le ?_).trans
      (eb.hrpow_le_exp14.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hs.le)))
    · norm_num
    · linarith only [hu, eb.hs0_15]
  · have hSquareLower : (300 : ℝ) ≤ s ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact le_trans (by norm_num) (eb.hconst_le_rpow.trans
        (Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le (by norm_num)))
    push_cast
    rw [← hsq, show (4 : ℝ) = (2 : ℕ) + (2 : ℕ) by norm_num, Real.rpow_add hs,
      Real.rpow_natCast]
    nlinarith only [hSquareLower]

/-- A common volume bound for the cyclic-orbit and the closed-box tests. -/
lemma projection_volume (eb : LargeScaleBounds s)
    (hF : (F.card : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hr : Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hP : (P.card : ℝ) ≤ 2 * s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 2))
    {m t : ℕ} (hm : m ≤ 3) (ht : (t : ℝ) ≤ s ^ (200 : ℝ)) :
    Real.log (((m * ⌈s⌉₊) • cost2Ball (signedBall r F) P t).card : ℝ) ≤ 0.02 * s := by
  have h := log_card_nsmul_cost2Ball_le (P := P) (zero_mem_radius_ball r F)
    (m * ⌈s⌉₊) t
  rw [signedBall_nsmul] at h
  linarith only [h, log_card_pool0_le eb hm hF hr ht, log_card_subexp_pool_le eb hm hP ht]

omit [DecidableEq G] in
/-- The subgroup of multiples of a nonzero element cannot fit inside a small set. -/
lemma minFac_le_card_of_multiples [Finite G] {x : G} (hx : x ≠ 0)
    {T : Finset G} (horb : ∀ z : ℤ, z • x ∈ T) :
    (Nat.card G).minFac ≤ T.card := by
  have hsub : ∀ y : AddSubgroup.zmultiples x, y.val ∈ T := by
    intro y
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp y.property
    rw [← hk]
    exact horb k
  have hcard := Nat.card_le_card_of_injective
    (fun y : AddSubgroup.zmultiples x => (⟨y.val, hsub y⟩ : T))
    (fun _ _ h => Subtype.ext (congrArg (fun z : T => z.val) h))
  rw [Nat.card_zmultiples, Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  have hp := (isOfFinAddOrder_of_finite x).addOrderOf_pos
  have hn : addOrderOf x ≠ 1 := fun h => hx (by simpa [h] using addOrderOf_nsmul_eq_zero x)
  exact (Nat.minFac_le_of_dvd (by omega : 2 ≤ addOrderOf x)
    (addOrderOf_dvd_natCard x)).trans hcard

/-- Single-letter absorption into an arbitrary allowed core, with a polynomial bound on the
output radius. -/
lemma absorb_core_at_radius [Finite G] (eb : LargeScaleBounds s)
    (hlog : 1.6 * s < Real.log ((Nat.card G).minFac : ℝ))
    (hU : Uniform A 3 2) {R : G → G → Prop} [DecidableRel R]
    (hcore : CorePairProp V R)
    (hF : (F.card : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hr : Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hP : (P.card : ℝ) ≤ s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 2))
    {L : ℕ} (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ s ^ (4 : ℝ))
    (hsize : ((V ∪ J).card : ℝ) ≤ s ^ (1.02 : ℝ))
    (hcov : A ⊆ (coreSumset V R ∪ J) + cost2Ball (signedBall r F) P L) :
    ∃ (D : Finset G) (t : ℕ),
      A ⊆ coreSumset V R + cost2Ball (signedBall r F) D t ∧
      (t : ℝ) ≤ s ^ (181 : ℝ) ∧
      (D.card : ℝ) ≤ s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) /
        2) + s ^ (0.999 : ℝ) := by
  let E := signedBall r F
  have he : (0 : G) ∈ E := zero_mem_radius_ball _ _
  have hsym : ∀ x ∈ E, -x ∈ E := fun _ h => neg_mem_radius_ball h
  have hs := eb.hs_pos
  have hleft := eb.hs_gt1
  obtain ⟨c, d, q, f, M, hc, hd, hcd, hq, hgeo, hrad, hM, hmarks⟩ :=
    absorption_scales eb hsize hL'
  have noBox : ∀ (D : Finset G) (t : ℕ), P ⊆ D →
      D.card ≤ P.card + f * (26 * q * c) → t ≤ 1000 ^ f * L →
      ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G),
        (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + cost2Ball E D t) →
        ¬ ClosedBox U := by
    intro D t _ hD ht
    have hbudget : (D.card : ℝ) ≤ 2 * s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 2) := by
      have hle := Nat.cast_le (α := ℝ) |>.mpr hD
      push_cast at hle hmarks
      have hl := (Real.rpow_le_rpow_of_exponent_le hleft.le
        (show (0.999 : ℝ) ≤ 9995 / 10000 by norm_num)).trans (u0_bounds eb).2.2.2
      rw [mul_assoc]
      linarith only [hP, hle, hmarks, hl, Nat.cast_nonneg (α := ℝ) M]
    have ht' : (t : ℝ) ≤ s ^ (200 : ℝ) :=
      ((Nat.cast_le.mpr (ht.trans (Nat.le_succ _))).trans hrad).trans
        (Real.rpow_le_rpow_of_exponent_le hleft.le (by norm_num))
    have hk : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil _
    have hvol := projection_volume eb hF hr hbudget (by decide : 1 ≤ 3) ht'
    rw [one_mul] at hvol
    refine no_closed_box_of_ball (cost2Ball E D t) ⌈s⌉₊ (Nat.ceil_pos.mpr hs)
      (zero_mem_cost2Ball he _ _) ?_ ?_
    · nlinarith only [hvol, hk, hs, log_three_halves_gt']
    · linarith only [projection_volume eb hF hr hbudget (le_refl 3) ht', hlog, hs]
  obtain ⟨K, D, t, _, _, _, hD, ht, hcover, hend⟩ :=
    twoPool_split_core_single_letter_absorb hcore hU he hsym hc hd
      hM J P L hL hcd hq hcov noBox
  have hK : K.card ≤ M := by
    rcases hend with h | h
    · exact h
    have hJ : J.card ≤ (V ∪ J).card := card_le_card subset_union_right
    have hlt := h.trans_lt ((Nat.mul_le_mul_left _ hJ).trans_lt hgeo)
    by_contra! hgt
    exact hlt.not_ge (Nat.le_mul_of_pos_right _ (by omega))
  have hS : ((D ∪ K).card : ℝ) ≤ (P.card : ℝ) + ((f * (26 * q * c) + M : ℕ) : ℝ) := by
    exact_mod_cast (card_union_le D K).trans ((Nat.add_le_add hD hK).trans_eq (add_assoc _ _ _))
  have ht' : ((t + 1 : ℕ) : ℝ) ≤ s ^ (181 : ℝ) :=
    (Nat.cast_le.mpr (Nat.succ_le_succ ht)).trans hrad
  refine ⟨D ∪ K, t + 1, ?_, ht', hS.trans (add_le_add hP
    (hmarks.trans (Real.rpow_le_rpow_of_exponent_le hleft.le (by norm_num))))⟩
  intro a ha
  obtain ⟨k, hk, e, he', rfl⟩ := mem_add.mp (hcover ha)
  have herr : Cost2 E (D ∪ K) t e := Cost2.up he he' subset_union_left le_rfl
  rcases mem_union.mp hk with hv | hk
  · exact add_mem_add hv (mem_cost2Ball_iff.mpr (herr.up he Subset.rfl (Nat.le_succ _)))
  · have hsingle : Cost2 E (D ∪ K) 1 k := Cost2.unit he (mem_union_right _ hk)
    have h := add_mem_add (zero_mem_coreSumset hcore) (mem_cost2Ball_iff.mpr (herr.plus hsingle))
    simpa only [zero_add, add_comm e k] using h

/-- Single-letter absorption from a polynomial initial radius, preserving the seed. -/
lemma absorb_at_radius [Finite G] (eb : LargeScaleBounds s)
    (hlog : 1.6 * s < Real.log ((Nat.card G).minFac : ℝ))
    (hU : Uniform A 3 2) (hV_mem : (0 : G) ∈ V)
    (hF : (F.card : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hr : Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hP : (P.card : ℝ) ≤ s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 2))
    {L : ℕ} (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ s ^ (4 : ℝ))
    (hsize : ((V ∪ J).card : ℝ) ≤ s ^ (1.02 : ℝ))
    (hcov : A ⊆ (V + V ∪ J) + cost2Ball (signedBall r F) P L) :
    ∃ (S : Finset G) (t : ℕ),
      A ⊆ V + V + signedBall (t * r) F + signedBall t S ∧
      Real.log (2 + ((t * r : ℕ) : ℝ)) ≤ Real.exp (4 * (Real.log s) ^ ((3 : ℝ) / 5)) ∧
      (S.card : ℝ) ≤ s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 4) ∧
      Real.log (2 + (t : ℝ)) ≤ Real.exp (((Real.log s) ^ ((1 : ℝ) / 4)) / 8) := by
  have heq : coreSumset V (fun _ _ => True) = V + V := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hx
      obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hab).1
      exact add_mem_add ha hb
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
      exact add_mem_coreSumset ha hb trivial
  rw [← heq] at hcov
  obtain ⟨D, t, hc, ht, hD⟩ := absorb_core_at_radius eb hlog hU (corePairProp_fullSquare hV_mem)
    hF hr hP hL hL' hsize hcov
  rw [heq] at hc
  rw [show (0.999 : ℝ) = 999 / 1000 by norm_num] at hD
  refine ⟨D, t, ?_, absorption_pool_bounds eb hr ht hD⟩
  rw [add_assoc]
  intro a ha
  obtain ⟨k, hk, e, he, rfl⟩ := mem_add.mp (hc ha)
  exact add_mem_add hk (cost2_signedBall_mem (mem_cost2Ball_iff.mp he))

end TripleSums
