/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.CrossIncidence
public import TripleSums.Diagonal

/-!
We pack the alphabet while retaining witnesses for occupied pairs and bound the number of
missing pairs. (Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums
open Filter Finset Real
open scoped Pointwise
variable {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]
variable {V E F P Q Y : Finset H} {r t k n c d q h : ℕ}

/-- A retraction retains the entire original error on every pair. -/
def MovesPairs (V E Y B : Finset H) (f : H → H) : Prop :=
  f 0 = 0 ∧ V.image f = Y ∧
    ∀ a ∈ V, ∀ b ∈ V, ∀ e ∈ E, (a - f a) + (b - f b) + e ∈ B

omit [Finite H] in
lemma MovesPairs.comp {U D : Finset H} {f g : H → H}
    (hfst : MovesPairs V E U D f) (hsnd : MovesPairs U D Y Q g) :
    MovesPairs V E Y Q (g ∘ f) := by
  refine ⟨by simp [hfst.1, hsnd.1], by rw [← image_image, hfst.2.1, hsnd.2.1], ?_⟩
  have mem (x) (hx : x ∈ V) : f x ∈ U := hfst.2.1 ▸ mem_image_of_mem f hx
  intro a ha b hb e he
  convert hsnd.2.2 _ (mem a ha) _ (mem b hb) _ (hfst.2.2 a ha b hb e he) using 1
  simp only [Function.comp_apply]
  abel

omit [Finite H] in
lemma signed_sum_pool (F P : Finset H) (r t n : ℕ) :
    ballOn (ballOn F r + ballOn P t) n =
      ballOn F (n * r) + ballOn P (n * t) := by
  let B := ballOn F r + ballOn P t
  have he : insert (0 : H) (B ∪ -B) = B := by
    have hB_mem : (0 : H) ∈ B := by
      simpa [B] using add_mem_add (zero_mem_ballOn F r) (zero_mem_ballOn P t)
    have hneg : -B = B := by simp [B, neg_ballOn, add_comm]
    rw [hneg, union_idempotent, insert_eq_of_mem hB_mem]
  change n • (insert (0 : H) (B ∪ -B)) = _
  rw [he]
  unfold B
  rw [nsmul_add, nsmul_ballOn, nsmul_ballOn]

lemma divide_pool (hp : k < (Nat.card H).minFac)
    (hQ : Q ⊆ ballOn F r + ballOn P t) :
    divMarks Q hp ⊆ ballOn (divMarks F hp) r + ballOn (divMarks P hp) t := by
  intro x hx
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp (hQ hu)
  obtain ⟨hl, hr⟩ := mem_Icc.mp j.prop
  let e := nsmulAddEquiv hl (hr.trans_lt hp)
  have he (x) : j.val • e.symm x = x := e.apply_symm_apply _
  rw [map_add]
  exact add_mem_add (mem_signedBall_divMarks hp hl hr (by rw [he]; exact ha))
    (mem_signedBall_divMarks hp hl hr (by rw [he]; exact hb))

omit [Finite H] in
lemma enlarge_pool (ht : 1 ≤ t) :
    Q ⊆ ballOn F r + ballOn (P ∪ (Q \ (ballOn F r + ballOn P t))) t := by
  intro a ha
  by_cases h : a ∈ ballOn F r + ballOn P t
  · exact add_subset_add_left (ballOn_mono subset_union_left le_rfl) h
  have hnew : a ∈ P ∪ (Q \ (ballOn F r + ballOn P t)) :=
    mem_union_right _ (mem_sdiff.mpr ⟨ha, h⟩)
  simpa using add_mem_add (zero_mem_ballOn F r)
    (ballOn_mono Subset.rfl ht (mem_ballOn_one hnew))

omit [Finite H] in
/-- When the set of nonisolated letters is large, a separated net removes enough letters to pay
for one round. -/
lemma extend_packing (hV_mem : (0 : H) ∈ V) (hE : E ⊆ Q) (hh : 1 ≤ h)
    (hbad : n / h < (V.filter fun x =>
      ∃ y ∈ V, y ≠ x ∧ x - y ∈ ballOn Q (2 * r)).card) :
    ∃ (Y : Finset H) (f : H → H), (0 : H) ∈ Y ∧ Y ⊆ V ∧
      2 * h * Y.card + n ≤ 2 * h * V.card ∧
      MovesPairs V E Y (ballOn Q (1 + 8 * r)) f := by
  let D := ballOn Q (2 * r)
  have hz : ∀ a ∈ ({0} : Finset H), ∀ b ∈ ({0} : Finset H),
      a - b ∈ (2 : ℕ) • D → a = b := by simp
  obtain ⟨U, hU, hzu, _, hcov, hcnt⟩ := exists_separated_net_shrink V D {0}
    (zero_mem_ballOn _ _) (neg_ballOn _ _) (singleton_subset_iff.mpr hV_mem) hz
  have hzu' := hzu (mem_singleton_self 0)
  have hD : (2 : ℕ) • D = ballOn Q (4 * r) := by
    rw [show D = ballOn Q (2 * r) from rfl, nsmul_ballOn, show 2 * (2 * r) = 4 * r by ring]
  rw [hD] at hcov
  have hret (x : H) : ∃ y, (x ∈ V → y ∈ U ∧ x - y ∈ ballOn Q (4 * r)) ∧
      (x = 0 → y = 0) := by
    by_cases h : x = 0
    · exact ⟨0, fun _ => ⟨hzu', by rw [h, sub_self]; exact zero_mem_ballOn _ _⟩,
        fun _ => rfl⟩
    by_cases hx : x ∈ V
    · obtain ⟨y, hy, he⟩ := hcov x hx
      exact ⟨y, fun _ => ⟨hy, he⟩, fun hx => (h hx).elim⟩
    exact ⟨0, fun h => (hx h).elim, fun _ => rfl⟩
  choose f hf hf₀ using hret
  have he : V.image f ⊆ U := image_subset_iff.mpr fun x hx => (hf x hx).1
  refine ⟨V.image f, f, mem_image.mpr ⟨0, hV_mem, hf₀ 0 rfl⟩, he.trans hU, ?_,
    hf₀ 0 rfl, rfl, ?_⟩
  · have hbadSpec := hbad.trans_le hcnt
    have hn_lt : n < 2 * h * (V \ U).card := by
      nlinarith only [Nat.mul_le_mul_left h (show n/h + 1 ≤ 2 * (V \ U).card from hbadSpec),
        Nat.div_add_mod n h, Nat.mod_lt n hh]
    have hcongr := congrArg (2 * h * ·) (card_sdiff_add_card_eq_card hU)
    linarith only [hn_lt, hcongr, Nat.mul_le_mul_left (2 * h) (card_le_card he)]
  intro a ha b hb e he'
  rw [show 1 + 8 * r = 4 * r + 4 * r + 1 by ring]
  exact add_mem_ballOn (add_mem_ballOn (hf a ha).2 (hf b hb).2)
    (mem_ballOn_one (hE he'))

lemma restart_cost {m b u : ℕ} (hk : 1 ≤ k) (hm : m ≤ k * (n + b)) :
    k ^ u * (m + u * b) ≤ k ^ (u + 1) * (n + (u + 1) * b) := by
  rw [pow_succ, mul_assoc]
  apply Nat.mul_le_mul_left
  have hle := Nat.mul_le_mul_right (u * b) hk
  linarith only [hm, hle]

/-- Prepare the six matching tests after each retraction. Store the two error pools separately,
so that division never increases the radius on the second pool by a factor depending on the
radius on the first. -/
theorem pack_with_pairs (hh : 1 ≤ h) (hc : 0 < c) (hd : 0 < d)
    (hp : 9 ^ h < (Nat.card H).minFac) (fuel : ℕ) (hV_mem : (0 : H) ∈ V)
    (ht : 1 ≤ t) (hv : V.card ≤ c * d) (hq : V.card ^ 11 * d ^ 7 < 4 ^ q)
    (hf : 2 * h * V.card ≤ fuel * n) (F P : Finset H) (r : ℕ) :
    ∃ (Y F' P' : Finset H) (r' t' : ℕ) (f : H → H)
        (B : MatchingBalls Y (ballOn F' r' + ballOn P' t') 1 d),
      (0 : H) ∈ Y ∧ Y ⊆ V ∧
      MovesPairs V (ballOn F r + ballOn P t) Y (ballOn F' r' + ballOn P' t') f ∧
      F'.card ≤ (9 ^ h) ^ fuel * F.card ∧
      P'.card ≤ (9 ^ h) ^ fuel * (P.card + fuel * (84 * q * c)) ∧
      r' ≤ packingRadiusFactor h ^ fuel * r ∧ 1 ≤ t' ∧
        t' ≤ packingRadiusFactor h ^ fuel * t ∧
      B.P₃.card ≤ (ballOn F' r' + ballOn P' t').card + 84 * q * c ∧
      (Y.filter fun x => ∃ y ∈ Y, y ≠ x ∧
        x - y ∈ ballOn (divMarks B.P₃ hp) (2 * (10000 * 90 ^ h *
          B.r₃))).card ≤ n / h := by
  induction fuel generalizing V F P t r with
  | zero =>
    have := card_pos.mpr (show V.Nonempty from ⟨0, hV_mem⟩)
    rw [zero_mul] at hf
    exact (Nat.not_le_of_gt (by positivity) hf).elim
  | succ u ih =>
    let E := ballOn F r + ballOn P t
    obtain ⟨B, hb⟩ := exists_matchingBalls V E 1 c d q hV_mem hv hc hd hq
    let R := 10000 * 90 ^ h * B.r₃
    let Q := divMarks B.P₃ hp
    have hk := Nat.one_le_pow h 9 (by decide)
    have hw : 1 ≤ packingRadiusFactor h := by unfold packingRadiusFactor; omega
    by_cases hstop : (V.filter fun x => ∃ y ∈ V, y ≠ x ∧
        x - y ∈ ballOn Q (2 * R)).card ≤ n / h
    · have le (k l : ℕ) (h : 1 ≤ k) : l ≤ k ^ (u + 1) * l :=
        Nat.le_mul_of_pos_left l (Nat.one_le_pow _ _ h)
      refine ⟨V, F, P, r, t, id, B, hV_mem, Subset.rfl, ⟨rfl, image_id, ?_⟩, le _ _ hk,
        (le _ _ hk).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),
        le _ _ hw, ht, le _ _ hw, hb, hstop⟩
      intro a _ b _ e he
      simpa using he
    have hEB : E ⊆ B.P₃ := B.sub_E.trans (B.sub_11.trans (B.sub_12.trans
      (B.sub_13.trans (B.sub_2a.trans B.sub_2b))))
    have he : E ⊆ Q := hEB.trans (subset_divMarks _ hk hp)
    obtain ⟨U, f, hu, huv, hdrop, hmove⟩ := extend_packing hV_mem he hh (lt_of_not_ge hstop)
    let M := P ∪ (B.P₃ \ E)
    let F₁ := divMarks F hp
    let P₁ := divMarks M hp
    let a := 1 + 8 * R
    have hsub : Q ⊆ ballOn F₁ r + ballOn P₁ t :=
      divide_pool hp (enlarge_pool ht)
    have hball : ballOn Q a ⊆ ballOn F₁ (a * r) + ballOn P₁ (a * t) := by
      rw [← signed_sum_pool]
      exact ballOn_mono hsub le_rfl
    have hfirst : MovesPairs V E U (ballOn F₁ (a * r) + ballOn P₁ (a * t)) f :=
      ⟨hmove.1, hmove.2.1, fun x hx y hy z hz => hball (hmove.2.2 x hx y hy z hz)⟩
    have hcard := card_le_card huv
    have hq' := (Nat.mul_le_mul_right (d ^ 7) (Nat.pow_le_pow_left hcard 11)).trans_lt hq
    have hf' : 2 * h * U.card ≤ u * n := by rw [Nat.succ_mul u n] at hf; omega
    have hat : 1 ≤ a * t := Nat.mul_pos (by unfold a; omega) ht
    obtain ⟨Y, F', P', r', t', g, B', hy, hys, hm, hf₁, hp₁, hr₁, ht', ht₁, rest⟩ :=
      ih hu hat (hcard.trans hv) hq' hf' F₁ P₁ (a * r)
    have ha : a ≤ packingRadiusFactor h := by
      have hr : B.r₃ ≤ 2 ^ 29 := by simpa using matching_radius_le le_rfl B
      unfold a R packingRadiusFactor
      linarith only [Nat.mul_le_mul_left (90 ^ h) hr]
    refine ⟨Y, F', P', r', t', g ∘ f, B', hy, hys.trans huv, hfirst.comp hm,
      hf₁.trans ?_, hp₁.trans ?_, hr₁.trans ?_, ht', ht₁.trans ?_, rest⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (card_divMarks_le _ hp)
    · apply restart_cost hk
      apply (card_divMarks_le _ hp).trans
      apply Nat.mul_le_mul_left
      apply (card_union_le _ _).trans
      have := card_sdiff_add_card_eq_card hEB
      omega
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)

/-! ## Occupied pairs under the retraction -/

omit [Finite H] in
lemma MovesPairs.transfer {A U B : Finset H} {f : H → H}
    (hm : MovesPairs V E Y B f) (hs : U ⊆ V) {x : H} (hx : x ∈ V) :
    (U.image f).card + (occupied A E U x).card ≤
      U.card + (occupied A B (U.image f) (f x)).card := by
  let S := occupied A E U x
  let T := occupied A B (U.image f) (f x)
  have hS : S ⊆ U := filter_subset _ _
  have ht : T ⊆ U.image f := filter_subset _ _
  have hsub : U.image f \ T ⊆ (U \ S).image f := by
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨a, mem_sdiff.mpr ⟨ha, ?_⟩, rfl⟩
    intro h
    apply hn
    refine mem_filter.mpr ⟨mem_image_of_mem _ ha, ?_⟩
    obtain ⟨z, hz⟩ := (mem_filter.mp h).2
    obtain ⟨hz, hsum⟩ := mem_inter.mp hz
    obtain ⟨w, hw, e, he, rfl⟩ := mem_add.mp hsum
    obtain rfl := mem_singleton.mp hw
    exact ⟨_, mem_inter.mpr ⟨hz, mem_add.mpr ⟨_, mem_singleton_self _,
      _, hm.2.2 x hx a (hs ha) e he, by abel⟩⟩⟩
  have := (card_le_card hsub).trans card_image_le
  have := card_sdiff_add_card_eq_card hS
  have := card_sdiff_add_card_eq_card ht
  change (U.image f).card + S.card ≤ U.card + T.card
  omega

omit [Finite H] in
lemma MovesPairs.cover {A U B : Finset H} {f : H → H}
    (hm : MovesPairs V E Y B f) (hs : U ⊆ V) (hc : A ⊆ U + V + E) :
    A ⊆ U.image f + Y + B := by
  intro a ha
  obtain ⟨z, hz, e, he, rfl⟩ := mem_add.mp (hc ha)
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  have hy' : f y ∈ Y := hm.2.1 ▸ mem_image_of_mem f hy
  exact mem_add.mpr ⟨_, add_mem_add (mem_image_of_mem f hx) hy',
    _, hm.2.2 x (hs hx) y hy e he, by abel⟩

omit [Finite H] in
lemma MovesPairs.contains {B : Finset H} {f : H → H}
    (hm : MovesPairs V E Y B f) (hv : (0 : H) ∈ V) (he : (0 : H) ∈ E) :
    E ⊆ B ∧ V ⊆ Y + B := by
  refine ⟨fun e h => by simpa [hm.1] using hm.2.2 0 hv 0 hv e h, ?_⟩
  intro x hx
  have h : x - f x ∈ B := by simpa [hm.1] using hm.2.2 x hx 0 hv 0 he
  rw [← hm.2.1]
  exact mem_add.mpr ⟨_, mem_image_of_mem f hx, _, h, by abel⟩

omit [Finite H] in
lemma few_missing {A U T : Finset H} {m l : ℕ}
    (hd : ∀ t ∈ T, U.card ≤ (occupied A E U t).card + l) :
    (U.filter fun a => (occupied A E T a).card + m < T.card).card * m ≤ T.card * l := by
  let D := U.filter fun a => (occupied A E T a).card + m < T.card
  have hD : D ⊆ U := filter_subset _ _
  let missing (a t : H) := if (A ∩ ({a+t} + E)).Nonempty then (0 : ℕ) else 1
  have row (X : Finset H) (a : H) :
      (occupied A E X a).card + ∑ t ∈ X, missing a t = X.card := by
    unfold occupied
    rw [← Nat.cast_id (card _), ← sum_boole, ← sum_add_distrib]
    have hterm (t : H) : (if (A ∩ ({a+t} + E)).Nonempty then 1 else 0) + missing a t = 1 := by
      unfold missing
      split <;> decide
    simp_rw [hterm, sum_const, smul_eq_mul, mul_one]
  have symm (a t : H) : missing a t = missing t a := by unfold missing; rw [add_comm a t]
  calc
    _ = ∑ _a ∈ D, m := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ D, ∑ t ∈ T, missing a t := by
      apply sum_le_sum
      intro a ha
      have h : (occupied A E T a).card + m < T.card := (mem_filter.mp ha).2
      have := row T a
      omega
    _ = ∑ t ∈ T, ∑ a ∈ D, missing t a := by
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun a _ => symm a t
    _ ≤ T.card * l := by
      apply sum_le_card_nsmul
      intro t ht
      apply (sum_le_sum_of_subset hD).trans
      have := row U t
      have := hd t ht
      omega

end TripleSums
