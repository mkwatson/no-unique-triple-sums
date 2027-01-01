/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.FineCover

/-!
We absorb the columns of a small rectangle while retaining witnesses for its occupied pairs.
(Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

variable {s x : ℝ} {r t d Δ : ℕ}
variable {A V F P K J W I D E : Finset G}
lemma tiny_power_le (eb : LargeScaleBounds s) :
    (10 : ℝ) ^ 8 * s ^ (0.017 : ℝ) ≤ s := by
  calc
    _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ (0.017 : ℝ) := mul_le_mul_of_nonneg_right
      ((show (10 : ℝ) ^ 8 ≤ 10 ^ 50 by norm_num).trans eb.hconst_le_rpow)
      (Real.rpow_nonneg eb.hs_pos.le _)
    _ ≤ _ := by
      rw [← Real.rpow_add eb.hs_pos]
      exact Real.rpow_le_self_of_one_le eb.hs_gt1.le (by norm_num)

omit [AddCommGroup G] in
lemma core_linear (eb : LargeScaleBounds s) (hsq : s ^ 2 = (A.card : ℝ))
    (hΔ : (Δ : ℝ) ≤ s ^ (0.017 : ℝ)) (hd : (10 : ℝ) ^ (-7 : ℤ) * s ≤ d)
    (hdeg : (K ∪ J).card * (d - Δ) ≤ 2 * A.card)
    (hw : ((W ∪ K).card : ℝ) ≤ 2.001 * s) :
    ((W ∪ K ∪ J).card : ℝ) ≤ (10 ^ 8 + 3) * s := by
  have hsub : (d : ℝ) ≤ ((d - Δ : ℕ) : ℝ) + Δ :=
    by exact_mod_cast (show d ≤ d - Δ + Δ by omega)
  have hlow : s ≤ 4 * 10 ^ 7 * ((d - Δ : ℕ) : ℝ) := by
    norm_num at hd
    linarith only [hd, hsub, hΔ, tiny_power_le eb, eb.hs_pos]
  have hR : ((K ∪ J).card : ℝ) ≤ 10 ^ 8 * s := by
    apply le_of_mul_le_mul_right _ eb.hs_pos
    have h : ((K ∪ J).card : ℝ) * ((d - Δ : ℕ) : ℝ) ≤ 2 *
      A.card := by exact_mod_cast hdeg
    linarith only [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (K ∪ J).card), h, hsq,
      Nat.cast_nonneg (α := ℝ) A.card]
  have hcast : ((W ∪ K ∪ J).card : ℝ) ≤ ((W ∪ K).card : ℝ) +
    ((K ∪ J).card : ℝ) := by
    exact_mod_cast (card_union_le (W ∪ K) J).trans
      (Nat.add_le_add_left (card_le_card (subset_union_right (s₁ := K))) _)
  linarith only [hcast, hw, hR, eb.hs_pos]

lemma rectangle_from_split (W K I J : Finset G) :
    (W + (W ∪ K ∪ I ∪ J)) ∪ (K + (K ∪ J)) ⊆
      ((W ∪ K ∪ J) + (W ∪ K ∪ J)) ∪ (I + W) := by
  refine union_subset ?_ (Subset.trans (add_subset_add ?_ ?_) subset_union_left)
  · intro a ha
    obtain ⟨w, hw, b, hb, rfl⟩ := mem_add.mp ha
    by_cases h : b ∈ I
    · rw [add_comm w b]
      exact mem_union_right _ (add_mem_add h hw)
    exact mem_union_left _ (add_mem_add (mem_union_left _ (mem_union_left _ hw))
      (by grind only [mem_union]))
  · exact subset_union_right.trans subset_union_left
  · exact union_subset (subset_union_right.trans subset_union_left) subset_union_right

/-- Express the aspect ratio in terms of the long side alone. This gives a uniform bound on the
cost of subsequent matching marks. -/
lemma long_side_scale (eb : LargeScaleBounds s) {w i C : ℝ}
    (hC : 10 ^ 9 ≤ C) (hi : C * s < i) (hi' : i ≤ s ^ (1 + (1 : ℝ) / 50000) + 1)
    (hp : i * (w - 1 - s ^ (0.017 : ℝ)) ≤ 2 * s ^ 2) :
    ∃ x : ℝ, s ^ (-(1 : ℝ) / 100) < x ∧ x ≤ (10 : ℝ) ^ (-7 : ℤ) ∧ C * x ≤ 2 ∧
      w ≤ 2 * x * s ∧ s ^ (0.99991 : ℝ) ≤ x * s ∧ 2 * i ≤ 4 / x * s := by
  have hs := eb.hs_pos
  have hi0 : 0 < i := lt_trans (mul_pos (by linarith only [hC]) hs) hi
  let x := 2 * s / i
  have hx : 0 < x := by unfold x; positivity
  have hx' : x * i = 2 * s := div_mul_cancel₀ _ hi0.ne'
  have hCx : C * x ≤ 2 := by
    apply le_of_mul_le_mul_right _ hi0
    rw [mul_assoc, hx']
    linarith only [hi]
  have hu : (1 : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) :=
    Real.one_le_rpow eb.hs_gt1.le (by norm_num)
  have hl : s ^ (-(1 : ℝ) / 50000) ≤ x := by
    apply le_of_mul_le_mul_right _ hi0
    rw [hx']
    calc
      _ ≤ s ^ (-(1 : ℝ) / 50000) * (2 * s ^ (1 + (1 : ℝ) / 50000)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hu, hi']) (by positivity)
      _ = _ := by rw [mul_left_comm, ← Real.rpow_add hs]; norm_num
  refine ⟨x, (Real.rpow_lt_rpow_of_exponent_lt eb.hs_gt1 (by norm_num)).trans_le hl,
    ?_, hCx, ?_, ?_, ?_⟩
  · norm_num
    linarith only [hCx, mul_le_mul_of_nonneg_right hC hx.le]
  · have hsmall : 1 + s ^ (0.017 : ℝ) ≤ x * s := by
      calc
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ (0.017 : ℝ) := by
          have hpow := Real.one_le_rpow eb.hs_gt1.le (by norm_num : (0 : ℝ) ≤ 0.017)
          have hconst_le : 2 ≤ s ^ ((1 : ℝ) / 1000000) :=
            le_trans (by norm_num) eb.hconst_le_rpow
          nlinarith only [hpow, hconst_le]
        _ ≤ s ^ (-(1 : ℝ) / 50000) * s := by
          rw [← Real.rpow_add hs, ← Real.rpow_add_one hs.ne']
          exact Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right hl hs.le
    apply le_of_mul_le_mul_left _ hi0
    linarith only [hp, mul_le_mul_of_nonneg_left hsmall hi0.le, congrArg (· * s) hx']
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hs.le)
    rw [← Real.rpow_add_one hs.ne']
    exact Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le (by norm_num)
  apply le_of_mul_le_mul_left _ hx
  rw [← mul_assoc x (4 / x), mul_div_cancel₀ _ hx.ne']
  linarith only [hx']

attribute [local irreducible] Cost2 cost2Ball
lemma base_cost {x : G} (h : x ∈ E) : Cost2 E P 1 x := by
  rw [Cost2, one_nsmul]
  simpa using add_mem_add h (zero_mem_signedBall 1 P)

lemma split_input (hE_mem : (0 : G) ∈ E)
    (hcov : A ⊆ (W + (W ∪ K ∪ I ∪ J) ∪ (K + (K ∪ J))) + E) :
    let U := insert (0 : G) K
    let C := fun a b => a ∈ U ∨ b ∈ U ∨ (a ∈ U ∧ b ∈ U)
    let _ : DecidableRel C := Classical.decRel C
    A ⊆ (coreSumset (U ∪ U ∪ J) C ∪ I) + cost2Ball E W 2 := by
  intro U C dec
  have cp : CorePairProp (U ∪ U ∪ J) C :=
    corePairProp_three_parts U U J (mem_insert_self _ _)
  have hK : K ⊆ U := subset_insert _ _
  have hU : U ⊆ U ∪ U ∪ J := subset_union_left.trans subset_union_left
  have hR : K ∪ J ⊆ U ∪ U ∪ J :=
    union_subset (hK.trans hU) subset_union_right
  intro a ha
  obtain ⟨z, hz, e, he, rfl⟩ := mem_add.mp (hcov ha)
  have he1 := base_cost (P := W) he
  rcases mem_union.mp hz with hz | hz
  · obtain ⟨w, hw, y, hy, rfl⟩ := mem_add.mp hz
    have hw1 := Cost2.unit hE_mem hw
    by_cases hyw : y ∈ W
    · have hcost : Cost2 E W 2 (w + y + e) := by
        rw [Cost2]
        have he2 : e ∈ (2 : ℕ) • E :=
          nsmul_subset_nsmul_of_zero hE_mem (by decide : 1 ≤ 2) (by simpa)
        exact mem_add.mpr ⟨_, he2, _, signedBall_add_mem
          (mem_signedBall_one hw) (mem_signedBall_one hyw), by abel⟩
      exact mem_add.mpr ⟨0, mem_union_left _ (zero_mem_coreSumset cp), _,
        mem_cost2Ball_iff.mpr hcost, zero_add _⟩
    have hy' : y ∈ coreSumset (U ∪ U ∪ J) C ∪ I := by
      by_cases h : y ∈ I
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_coreSumset_of_mem_V cp (hR (by grind only [mem_union])))
    have hw1e : Cost2 E W 2 (w + e) := hw1.plus he1
    exact mem_add.mpr ⟨y, hy', w + e, mem_cost2Ball_iff.mpr hw1e, by abel⟩
  obtain ⟨k, hk, y, hy, rfl⟩ := mem_add.mp hz
  have hky : k + y ∈ coreSumset (U ∪ U ∪ J) C :=
    mem_image.mpr ⟨(k, y), mem_filter.mpr ⟨mem_product.mpr ⟨hU (hK hk), hR hy⟩,
      Or.inl (hK hk)⟩, rfl⟩
  exact add_mem_add (mem_union_left _ hky) (mem_cost2Ball_iff.mpr (he1.up hE_mem Subset.rfl))

/-- Absorbing the singles leaves each pair with an endpoint in the smaller alphabet. We retain
the original error radius in the definition of the base. -/
lemma absorb_columns {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A K W I J F : Finset G} (eb : LargeScaleBounds s)
    (hlog : 1.6 * s < Real.log ((Nat.card G).minFac : ℝ))
    (hU : Uniform A 3 2) (hw : (0 : G) ∈ W)
    (hF : (F.card : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hr : Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hlo : s ^ (-(1 : ℝ) / 100) < x) (hhi : x ≤ (10 : ℝ) ^ (-7 : ℤ))
    (hW : (W.card : ℝ) ≤ 2 * x * s) (hv : (W ∪ K ∪ J).card ≤ I.card)
    (hi : 2 * (I.card : ℝ) ≤ 4 / x * s)
    (hc : A ⊆ (W + (W ∪ K ∪ I ∪ J) ∪ (K + (K ∪ J))) + signedBall r F) :
    ∃ (D : Finset G) (t : ℕ), (D.card : ℝ) ≤ 4 * x * s ∧
      (t : ℝ) ≤ Real.exp 80 * (4 / x) ^ (112 : ℕ) ∧
      A ⊆ insert 0 K + (insert 0 K ∪ J) + cost2Ball (signedBall r F) D t := by
  classical
  let U := insert (0 : G) K
  let R := U ∪ U ∪ J
  let C := fun a b => a ∈ U ∨ b ∈ U ∨ (a ∈ U ∧ b ∈ U)
  let _ : DecidableRel C := Classical.decRel C
  let E := signedBall r F
  have he : (0 : G) ∈ E := zero_mem_radius_ball _ _
  have hsym : ∀ z ∈ E, -z ∈ E := fun _ hz => neg_mem_radius_ball hz
  have cp : CorePairProp R C :=
    corePairProp_three_parts U U J (mem_insert_self _ _)
  have hcov : A ⊆ (coreSumset R C ∪ I) + cost2Ball E W 2 := split_input he hc
  have hs := eb.hs_pos
  have hx := lt_trans (Real.rpow_pos_of_pos hs _) hlo
  have hrad := reciprocal_radius_bound eb hlo
  have vol : ∀ m n : ℕ, m ≤ 3 → (n : ℝ) ≤ Real.exp 80 * (4 / x) ^ (112 : ℕ) →
      Real.log (((m * ⌈s⌉₊ * n) • E).card : ℝ) ≤ 0.04 * s := by
    intro m n hm hn
    unfold E
    rw [signedBall_nsmul]
    have hn' := (hn.trans hrad).trans (Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le
      (by norm_num : (4 : ℝ) ≤ 200))
    linarith only [log_card_pool0_le eb hm hF hr hn', hs]
  have hsub : R ⊆ W ∪ K ∪ J := by
    unfold R U
    grind only [mem_union, mem_insert, Finset.subset_iff]
  have hsize : ((R ∪ I).card : ℝ) ≤ 10 / x * s := by
    have hsum : ((R ∪ I).card : ℝ) ≤ 2 * (I.card : ℝ) := by
      have := (card_le_card hsub).trans hv
      exact_mod_cast (show (R ∪ I).card ≤ 2 * I.card by have := card_union_le R I; omega)
    exact (hsum.trans hi).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) hx.le) hs.le)
  obtain ⟨D, t, _, hd, ht, hcov'⟩ := absorb_wing_large eb hlog hlo hhi cp hU he hsym vol
    hW (by linarith only [hi, Nat.cast_nonneg (α := ℝ) I.card]) hsize hcov
  refine ⟨D, t, hd, ht, hcov'.trans (add_subset_add_right ?_)⟩
  intro a ha
  obtain ⟨⟨b, c⟩, h, rfl⟩ := mem_image.mp ha
  obtain ⟨hm, hc⟩ := mem_filter.mp h
  obtain ⟨hb, hc'⟩ := mem_product.mp hm
  have hR : R = U ∪ J := by simp [R]
  rcases hc with h | h | ⟨h, _⟩
  · exact add_mem_add h (hR ▸ hc')
  · change b + c ∈ U + (U ∪ J)
    rw [add_comm b c]
    exact add_mem_add h (hR ▸ hb)
  exact add_mem_add h (hR ▸ hc')

lemma merge_columns (he : (0 : G) ∈ E)
    (hP : (P.card : ℝ) ≤ x * s) (hW : (W.card : ℝ) ≤ 2 * x * s)
    (hD : (D.card : ℝ) ≤ 4 * x * s)
    (ht : (t : ℝ) ≤ Real.exp 80 * (4 / x) ^ (112 : ℕ)) :
    ∃ (M : Finset G) (u : ℕ), (M.card : ℝ) ≤ 7 * x * s ∧
      (u : ℝ) ≤ 101 + Real.exp 80 * (4 / x) ^ (112 : ℕ) ∧
      W + cost2Ball E P 100 ⊆ cost2Ball E M u ∧ E ⊆ cost2Ball E M u ∧
      cost2Ball E D t ⊆ cost2Ball E M u := by
  let M := W ∪ P ∪ D
  refine ⟨M, 101 + t, ?_, by push_cast; linarith only [ht], ?_, ?_, ?_⟩
  · have hsum : (M.card : ℝ) ≤ (W.card : ℝ) + P.card + D.card := by
      exact_mod_cast (card_union_le (W ∪ P) D).trans (Nat.add_le_add_right (card_union_le W P) _)
    linarith only [hP, hW, hD, hsum]
  · intro a ha
    obtain ⟨w, hw, e, he', rfl⟩ := mem_add.mp ha
    have hw' : Cost2 E M 1 w := Cost2.unit he (mem_union_left _ (mem_union_left _ hw))
    have he'' : Cost2 E M 100 e :=
      (mem_cost2Ball_iff.mp he').up he (subset_union_right.trans subset_union_left)
    exact mem_cost2Ball_iff.mpr ((hw'.plus he'').up he Subset.rfl)
  · exact fun a ha => mem_cost2Ball_iff.mpr ((base_cost (P := M) ha).up he Subset.rfl)
  exact fun a ha => mem_cost2Ball_iff.mpr ((mem_cost2Ball_iff.mp ha).up he subset_union_right)

/-- Incidences and the two-pool error after the columns have been absorbed. -/
structure Projected (A K J F M : Finset G) (r t d Δ : ℕ) (s x : ℝ) : Prop where
  disjoint : Disjoint K J
  core : (K.card : ℝ) ≤ 2.001 * s
  lower : (10 : ℝ) ^ (-7 : ℤ) * s ≤ d
  upper : K.card ≤ d
  approx : (d : ℝ) ≤ K.card + (2 * x * s + s ^ (0.999 : ℝ))
  small : (Δ : ℝ) ≤ s ^ (0.017 : ℝ)
  edges : (K ∪ J).card * (d - Δ) ≤ 2 * A.card
  generators : (F.card : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5))
  radius : Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5))
  marks : (M.card : ℝ) ≤ 7 * x * s
  cost : (t : ℝ) ≤ 101 + Real.exp 80 * (4 / x) ^ (112 : ℕ)
  cover : A ⊆ insert 0 K + (insert 0 K ∪ J) + cost2Ball (signedBall r F) M t
  degrees : ∀ v ∈ K ∪ J, (d : ℝ) ≤ (occupied A (signedBall r F) (K ∪ J) v).card +
    (2 * x * s + s ^ (0.999 : ℝ))
  cross : ∀ v ∈ J, (d : ℝ) ≤ (occupied A (signedBall r F) K v).card +
    (2 * x * s + s ^ (0.999 : ℝ))

lemma small_rectangle {G : Type} [AddCommGroup G] [DecidableEq G]
    {A V I W F : Finset G} {C : ℝ} (eb : LargeScaleBounds s) (hs : s = Real.sqrt (A.card : ℝ))
    (hF : (F.card : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hr : Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hw : W ⊆ V) (hv : (V.card : ℝ) ≤ (10 ^ 8 + 3) * s) (hi : (I.card : ℝ) ≤ C * s)
    (hc : A ⊆ ((V + V) ∪ (I + W)) + signedBall r F) :
    LinearCoverAt A (10 ^ 8 + 3 + C) := by
  subst s
  let s := Real.sqrt (A.card : ℝ)
  let u := (Real.log s) ^ ((1 : ℝ) / 4)
  have hs := eb.hs_pos
  refine ⟨V ∪ I, F, ∅, r, 0, ?_, ?_, hF.trans ?_, hr.trans ?_, ?_, ?_⟩
  · have hsub : (V + V) ∪ (I + W) ⊆ (V ∪ I) + (V ∪ I) :=
      union_subset (add_subset_add subset_union_left subset_union_left)
        (add_subset_add subset_union_right (hw.trans subset_union_left))
    exact fun a ha => mem_add.mpr ⟨a, add_subset_add_right hsub (hc ha), 0,
      zero_mem_radius_ball _ _, add_zero a⟩
  · have hsum : ((V ∪ I).card : ℝ) ≤ (V.card : ℝ) + I.card := by
      exact_mod_cast card_union_le V I
    linarith only [hsum, hv, hi]
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [eb.hs0_15])) hs.le
  · exact Real.exp_le_exp.mpr (by linarith only [eb.hs0_15])
  · simp only [card_empty, Nat.cast_zero]
    positivity
  · have hu : 0 ≤ u := Real.rpow_nonneg (Real.log_nonneg eb.hs_gt1.le) _
    rw [Nat.cast_zero, add_zero]
    linarith only [Real.log_two_lt_d9, Real.add_one_le_exp (u / 8), hu]

lemma include_columns {U : Finset G} (hw : W ⊆ U) (hu : U ⊆ E)
    (h : ScoredCover A (K ∪ J) E) :
    ScoredCover A (W ∪ K ∪ J) U := by
  obtain ⟨Y, B, f, hy, hb, hn, he, hv, rest⟩ := h
  refine ⟨Y, B, f, hy, hb, hn, hu.trans he, ?_, rest⟩
  rw [union_assoc]
  exact union_subset (fun w h => by simpa using add_mem_add hy (he (hu (hw h)))) hv

end TripleSums
