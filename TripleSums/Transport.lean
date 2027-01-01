/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Columns
public import TripleSums.Normalization

/-!
We transfer the cover to the scored alphabet and estimate the error on projecting back to the
original scale. (Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums
open Filter Finset Real
open scoped Pointwise
variable {n d h f c q : ℕ} {s ε : ℝ}
variable {H : Type} [AddCommGroup H] [Finite H] [DecidableEq H]
variable {A V E S F P Q Y K J M U D : Finset H}
variable {r t l v a : ℕ} {x y : ℝ}

lemma Volumes.tests {B : MatchingBalls Y E 1 d} (w : Window f h ε)
    (b : Volumes Y B.P₃ n d h f c q s ε)
    (he : ε ≤ 0.00001) (hs : 0 < s) (hu : Uniform A 3 2)
    (hp : Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card H).minFac : ℝ))
    (hp' : 9 ^ h < (Nat.card H).minFac) (hz : (0 : H) ∈ Y)
    (hE : ballOn E 1 = E)
    (hbad : (Y.filter fun x => ∃ z ∈ Y, z ≠ x ∧
      x - z ∈ ballOn (divMarks B.P₃ hp') (2 * (10000 * 90 ^ h * B.r₃))).card ≤ n / h)
    (ha : (a : ℝ) ≤ s) :
    ∃ S : Finset H, Tests A Y E S n d h B ∧ h * (Y \ S).card ≤ 2 * n ∧
      Real.log (((9 * a) • E).card : ℝ) < Real.log ((Nat.card H).minFac : ℝ) := by
  let R := Y.filter fun x => ∃ z ∈ Y, z ≠ x ∧
    x - z ∈ ballOn (divMarks B.P₃ hp') (2 * (10000 * 90 ^ h * B.r₃))
  let S := Y \ insert 0 R
  have hn := w.pos.trans b.hh
  have hsn : s ≤ (n : ℝ) := b.ceil.symm ▸ Nat.le_ceil s
  have hpn : ε * s < Real.log ((Nat.card H).minFac : ℝ) := by
    linarith only [hp, mul_lt_mul_of_pos_right radix_rates.2 hs,
      mul_le_mul_of_nonneg_right he hs.le, hs]
  have hl : 60 * n ≤ markLength f h * n :=
    Nat.mul_le_mul_right _ ((by decide : 60 ≤ 10 ^ 14).trans (rule_length f).2.2.2)
  have hvol (k : ℕ) (hk : k ≤ 60 * n) : Real.log ((ballOn E k).card : ℝ) ≤ ε * s :=
    (log_ball (matchingBalls_subset B).1 (hk.trans hl)).trans b.marks
  refine ⟨S, ⟨hn, w.pos, hp', hu, hz, sdiff_subset, ?_, hE, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun e => (mem_sdiff.mp e).2 (mem_insert_self _ _)
  · have hm := hvol (20 * n * 1) (by omega)
    push_cast
    linarith only [hm, mul_le_mul_of_nonneg_right he hs.le, hsn, hs,
      mul_le_mul_of_nonneg_left log_three_halves_gt'.le (Nat.cast_nonneg (α := ℝ) n)]
  · exact (hvol _ (by omega)).trans_lt hpn
  · intro x hx z hz hne hmem
    obtain ⟨hx, h⟩ := mem_sdiff.mp hx
    exact h (mem_insert_of_mem (mem_filter.mpr ⟨hx, z, hz, hne, hmem⟩))
  · have ht : Y \ S ⊆ insert 0 R := by
      intro x hx
      obtain ⟨hx, nh⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h => nh (mem_sdiff.mpr ⟨hx, h⟩)
    have hcount := Nat.mul_le_mul_left h (((card_le_card ht).trans (card_insert_le 0 R)).trans
      (Nat.add_le_add_right hbad 1))
    rw [mul_add, mul_one, mul_comm h (n / h)] at hcount
    have := b.hh
    have := Nat.div_mul_le_self n h
    omega
  have hle : a ≤ n := Nat.cast_le.mp (ha.trans hsn)
  have h' := hvol (9 * a) (by omega)
  rw [show ballOn E (9 * a) = (9 * a) • E by
    conv => rhs; rw [← hE, nsmul_ballOn, mul_one]] at h'
  exact h'.trans_lt hpn

/-- A separated cover at the chosen scales gives a prepared alphabet with two error balls. -/
theorem Window.prepare (w : Window f h ε) (he : 0 < ε) (he' : ε ≤ 0.00001) :
    ∀ᶠ y : ℝ in atTop, ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H]
      (A V F M : Finset H) (n c d q l r t : ℕ) (s : ℝ),
      LargeScaleBounds s → y ≤ s ^ (0.01 : ℝ) → Uniform A 3 2 →
      9 ^ h < (Nat.card H).minFac →
      Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card H).minFac : ℝ) →
      Layout V.card n h f c d q l s ε y → (0 : H) ∈ V →
      (F.card : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)) →
      Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)) →
      (M.card : ℝ) ≤ 7 * y⁻¹ * s →
      (t : ℝ) ≤ 101 + Real.exp 80 * (4 * y) ^ (112 : ℕ) →
      ∃ (Y E S F' P : Finset H) (r' t' : ℕ) (g : H → H) (B : MatchingBalls Y E 1 d),
        Y ⊆ V ∧ MovesPairs V (ballOn F ((t + 1) * r) + ballOn M (t + 1)) Y E g ∧
        E = ballOn F' r' + ballOn P t' ∧
        Volumes Y B.P₃ n d h f c q s ε ∧ Tests A Y E S n d h B ∧
        h * (Y \ S).card ≤ 2 * n ∧
        Real.log (((9 * (F'.card + P.card)) • E).card : ℝ) <
          Real.log ((Nat.card H).minFac : ℝ) ∧
        F'.card * (Real.log (4 * (r' : ℝ) + 1) + Real.log 9) +
          P.card * (Real.log (4 * (t' : ℝ) + 1) + Real.log 9) ≤ 0.01 * s := by
  let u := 2 * h * 10 ^ 9
  let L := (9 ^ h) ^ u * (u + 1) + packingRadiusFactor h ^ u + 1
  have hL : 0 < L := by unfold L; omega
  have hmark : 1 ≤ markLength f h :=
    (by decide : 1 ≤ 10 ^ 14).trans (rule_length f).2.2.2
  obtain ⟨τ, M₀, hτ, hτ', hM, tol⟩ := pool_tolerance (markLength f h) he
  filter_upwards [initial_cost (by positivity : 0 < τ / (L * (L + 1) : ℝ))] with y hy
  intro H _ _ _ A V F M n c d q l r t s eb hys hu hp' hp layout hz hF hr hM' ht
  have hf : 2 * h * V.card ≤ u * n := by
    unfold u
    rw [mul_assoc (2 * h)]
    exact Nat.mul_le_mul_left _ layout.width
  obtain ⟨Y, F', P', r', t', g, B, hzero, hsub, hm, hF', hP', hr', ht₁, ht', hb, hbad⟩ :=
    pack_with_pairs w.pos layout.hc layout.hd hp' u hz (Nat.succ_pos t)
      layout.blocks layout.choices hf F M ((t + 1) * r)
  let E := ballOn F' r' + ballOn P' t'
  have hE : ballOn E 1 = E := by
    unfold E
    rw [signed_sum_pool, one_mul, one_mul]
  have hsn : (n : ℝ) ≤ 2 * s := by
    rw [layout.ceil]
    linarith only [Nat.ceil_lt_add_one eb.hs_pos.le, eb.hs_gt1]
  obtain ⟨hc₁, hc₂⟩ := hy s eb hys _ _ _ _ _ hF hr hM' ht layout.marks
  obtain ⟨hcost, hcost'⟩ := LowCost.after_absorption hc₁ hc₂ rfl hF' hP' hr' ht'
  obtain ⟨hnum, hdet, hvol⟩ :=
    hcost.packed hcost' (matchingBalls_subset B).1 hb eb.hs_pos hsn hM hmark tol ht₁ hτ hτ'
  have hv := card_le_card hsub
  have b := w.make he eb.hs_gt1.le layout.ceil layout.hh (hv.trans layout.width)
    layout.hc layout.hd (hv.trans layout.blocks)
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv _)).trans_lt layout.choices)
    layout.add layout.residue hvol
  obtain ⟨S, hm', hb', hlog⟩ :=
    b.tests (B := B) w he' eb.hs_pos hu hp hp' hzero hE hbad
      (by rwa [Nat.cast_add] : ((F'.card + P'.card : ℕ) : ℝ) ≤ s)
  exact ⟨Y, E, S, F', P', r', t', g, B, hsub, hm, rfl, b, hm', hb', hlog, hdet⟩

omit [Finite H] in
lemma MovesPairs.degree {g : H → H} (hm : MovesPairs V D Y E g) (hD : Q ⊆ D)
    {T : Finset H} (hT : T ⊆ V) {x : H} (hx : x ∈ V)
    (ho : (a : ℝ) ≤ (occupied A Q T x).card + (2 * y⁻¹ * s + s ^ (0.999 : ℝ)))
    (hl : 2 * y⁻¹ * s + s ^ (0.999 : ℝ) + 1 ≤ l) :
    ((insert 0 T).image g).card + a ≤
      (occupied A E ((insert 0 T).image g) (g x)).card + T.card + l := by
  have hocc : occupied A Q T x ⊆ occupied A D T x := by
    intro t ht
    obtain ⟨ht, z, hz⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht, z, inter_subset_inter Subset.rfl (add_subset_add_left hD) hz⟩
  have hsub : T.image g ⊆ (insert 0 T).image g := image_mono _ (subset_insert _ _)
  have hn : occupied A E (T.image g) (g x) ⊆ occupied A E ((insert 0 T).image g) (g x) :=
    filter_subset_filter _ hsub
  have hsize : ((insert 0 T).image g).card ≤ (T.image g).card + 1 := by
    rw [image_insert]
    exact card_insert_le _ _
  have hnum : a + 1 ≤ (occupied A Q T x).card + l := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [ho, hl]
  have := hm.transfer (A := A) hT hx
  have := card_le_card hocc
  have := card_le_card hn
  omega

lemma Layout.unit (b : Layout v n h f c d q l s ε y) (w : Window f h ε) :
    1 ≤ ε * s ∧ (l : ℝ) ≤ ε * s := by
  have ht : 1 ≤ n / h := (Nat.le_div_iff_mul_le w.pos).mpr (by simpa using b.hh)
  have hu : l ≤ n / h := by
    apply (Nat.le_div_iff_mul_le w.pos).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _
      (show 0 < 10 ^ 11 * h from Nat.mul_pos (by decide) w.pos))).trans b.small
  exact ⟨le_trans (by exact_mod_cast ht : (1 : ℝ) ≤ ((n / h : ℕ) : ℝ)) b.scale,
    (Nat.cast_le.mpr hu).trans b.scale⟩

omit [Finite H] in
lemma Projected.census {a Δ : ℕ} {g : H → H}
    (p : Projected A K J F M r t a Δ s y⁻¹)
    (w : Window f h ε) (he : 0 < ε) (he' : ε ≤ 0.00001)
    (b : Layout (insert 0 K ∪ J).card n h f c d q l s ε y)
    (ha : A.Nonempty) (hs : s ^ 2 = A.card)
    (hp : Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card H).minFac : ℝ))
    (hm : MovesPairs (insert 0 K ∪ J) D Y E g) (hD : signedBall r F ⊆ D)
    (hb : h * (Y \ S).card ≤ 2 * n) (hrough : 1.01 * s < (Y.card : ℝ))
    (hc : A ⊆ (insert 0 K).image g + Y + E) :
    Census A Y E S ((insert 0 K).image g) n h l K.card (K ∪ J).card s ε := by
  have hY : (insert 0 (K ∪ J)).image g = Y := by rw [← insert_union]; exact hm.2.1
  have hV : K ∪ J ⊆ insert 0 K ∪ J := by rw [insert_union]; exact subset_insert _ _
  have hK : K ⊆ insert 0 K ∪ J := subset_union_left.trans hV
  have hu : (insert 0 K).image g ⊆ Y :=
    (image_mono g (subset_union_left (s₁ := insert 0 K))).trans hm.2.1.subset
  have htotal : Y.card ≤ (K ∪ J).card + 1 := by
    rw [← hY]
    exact card_image_le.trans (card_insert_le _ _)
  obtain ⟨hfst, hsnd⟩ := b.unit w
  refine ⟨zero_lt_one.trans b.hs, he, he', hfst, b.scale, hsnd, b.small, hb, hp, ha, hs, hu,
    card_image_le.trans (card_insert_le _ _), htotal, card_le_card subset_union_left,
    ?_, hrough, hc, ?_, ?_⟩
  · have hsub : K.card ≤ a - Δ + Δ := by have := p.upper; omega
    have hk : (K.card : ℝ) ≤ ((a - Δ : ℕ) : ℝ) + Δ := by exact_mod_cast hsub
    have hh : (K.card : ℝ) - ε * s ≤ ((a - Δ : ℕ) : ℝ) := by
      linarith only [hk, p.small, b.error]
    apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
    rw [hs]
    exact_mod_cast p.edges
  · intro x hx hne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp hu with rfl | hu
    · exact (hne hm.1).elim
    have hv := mem_union_left J hu
    have ht := hm.degree hD hV (hV hv) (p.degrees u hv) b.loss
    rw [hY] at ht
    have := p.upper
    omega
  intro x hx
  obtain ⟨hx, hno⟩ := mem_sdiff.mp hx
  rw [← hm.2.1] at hx
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  have hj : u ∈ J :=
    (mem_union.mp hu).resolve_left fun e => hno (mem_image_of_mem _ e)
  have ht := hm.degree hD hK hu (p.cross u hj) b.loss
  have := p.upper
  omega

omit [Finite H] in
lemma Projected.width {a Δ : ℕ} (p : Projected A K J F M r t a Δ s x)
    (eb : LargeScaleBounds s) (hs : s ^ 2 = (A.card : ℝ)) :
    (insert 0 K ∪ J).card ≤ 10 ^ 9 * ⌈s⌉₊ := by
  have h := core_linear (W := ∅) eb hs p.small p.lower p.edges (by simpa using p.core)
  rw [empty_union] at h
  rw [insert_union]
  have hh : ((insert 0 (K ∪ J)).card : ℝ) ≤ (K ∪ J).card + (1 : ℝ) :=
    by exact_mod_cast card_insert_le 0 (K ∪ J)
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [hh, eb.hs_gt1, h, Nat.le_ceil s]

omit [Finite H] in
lemma projection_error (F M : Finset H) (r t : ℕ) :
    let D := ballOn F ((t + 1) * r) + ballOn M (t + 1)
    (0 : H) ∈ D ∧ signedBall r F ⊆ D ∧
      cost2Ball (signedBall r F) M t ⊆ D := by
  dsimp only
  rw [signedBall_eq_ballOn, cost2Ball, nsmul_ballOn,
    signedBall_eq_ballOn]
  have hr : r ≤ (t + 1) * r := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_, ?_, add_subset_add (ballOn_mono Subset.rfl (Nat.mul_le_mul_right r (by omega)))
    (ballOn_mono Subset.rfl (by omega))⟩
  · simpa using add_mem_add (zero_mem_ballOn F ((t + 1) * r)) (zero_mem_ballOn M (t + 1))
  intro x hx
  simpa using add_mem_add (ballOn_mono Subset.rfl hr hx) (zero_mem_ballOn M (t + 1))

lemma inverse_scale {C N : ℝ} (hs : 1 < s)
    (hx : s ^ (-(1 : ℝ) / 100) < x) (hc : C * x ≤ 2) (hn : 2 * N ≤ C) :
    N ≤ x⁻¹ ∧ x⁻¹ ≤ s ^ (0.01 : ℝ) ∧ x⁻¹ ≤ s := by
  have hs' := zero_lt_one.trans hs
  rw [show -(1 : ℝ) / 100 = -0.01 by norm_num, Real.rpow_neg hs'.le] at hx
  have hp : 0 < x := lt_trans (by positivity) hx
  have hl : x⁻¹ ≤ s ^ (0.01 : ℝ) := by
    simpa using (inv_le_inv₀ hp (by positivity)).mpr hx.le
  refine ⟨?_, hl, hl.trans (Real.rpow_le_self_of_one_le hs.le (by norm_num))⟩
  rw [← one_div, le_div_iff₀ hp]
  linarith only [hc, mul_le_mul_of_nonneg_right hn hp.le]

end TripleSums
