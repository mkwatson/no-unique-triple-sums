/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.WingSize

/-!
We pass from the counts of the different types of pairs to the score in the mixed digit bound.
(Section 7 of the paper.)
-/

@[expose] public section
namespace TripleSums
open Filter Finset Real
open scoped Pointwise
variable {n d h f c q : ℕ} {s ε : ℝ}
variable {H : Type} [AddCommGroup H] [Finite H] [DecidableEq H]
variable {A V E S U I W X D : Finset H} {B : MatchingBalls V E 1 d}

variable {l u z : ℕ}

/-- The counts needed after packing. The original first alphabet has size u, and the union of
the original alphabets has size z. -/
structure Census (A V E S U : Finset H) (n h l u z : ℕ) (s ε : ℝ) : Prop where
  pos : 0 < s
  eps : 0 < ε
  small : ε ≤ 0.00001
  large : 1 ≤ ε * s
  scale : ((n / h : ℕ) : ℝ) ≤ ε * s
  loss : (l : ℝ) ≤ ε * s
  minor : 10 ^ 11 * h * h * l ≤ n
  bad : h * (V \ S).card ≤ 2 * n
  prime : Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card H).minFac : ℝ)
  nonempty : A.Nonempty
  area : s ^ 2 = A.card
  first : U ⊆ V
  first_size : U.card ≤ u + 1
  total : V.card ≤ z + 1
  order : u ≤ z
  product : (z : ℝ) * (u - ε * s) ≤ 2 * s ^ 2
  rough : 1.01 * s < (V.card : ℝ)
  cover : A ⊆ U + V + E
  degrees : ∀ x ∈ U, x ≠ 0 → V.card + u ≤ (occupied A E V x).card + z + l
  cross : ∀ x ∈ V \ U, U.card ≤ (occupied A E U x).card + l

lemma scaled_card {a b : ℕ} (hh : 1 ≤ h) (ha : h * a ≤ b * n)
    (hs : ((n / h : ℕ) : ℝ) ≤ ε * s) (he : 1 ≤ ε * s) :
    (a : ℝ) ≤ (2 * b : ℝ) * (ε * s) := by
  have hk : a ≤ b * (n / h + 1) := by
    apply Nat.le_of_mul_le_mul_left _ hh
    rw [mul_left_comm]
    exact ha.trans (Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ n hh).le)
  have hk' : (a : ℝ) ≤ b * (((n / h : ℕ) : ℝ) + 1) := by exact_mod_cast hk
  rw [mul_right_comm 2, mul_comm _ (b : ℝ)]
  exact hk'.trans (mul_le_mul_of_nonneg_left (by linarith only [hs, he]) (by positivity))

omit [Finite H] in
lemma Census.either (p : Census A V E S U n h l u z s ε) :
    2 * (U.card : ℝ) ≤ 2.01 * s ∨ (V.card : ℝ) ≤ 2.01 * s := by
  by_contra! h
  have hcardU_le : (U.card : ℝ) ≤ (u : ℝ) + 1 := by exact_mod_cast p.first_size
  have hcardV_le : (V.card : ℝ) ≤ (z : ℝ) + 1 := by exact_mod_cast p.total
  have hs := mul_le_mul_of_nonneg_right p.small p.pos.le
  have hu : s < u - ε * s := by linarith only [h.1, hcardU_le, p.large, hs, p.pos]
  have hz : 2 * s < z := by linarith only [h.2, hcardV_le, p.large, hs, p.pos]
  have hm := mul_lt_mul_of_pos_of_nonneg' hz hu.le p.pos (Nat.cast_nonneg _)
  linarith only [hm, p.product]

omit [Finite H] in
lemma Census.core (p : Census A V E S U n h l u z s ε) (hh : 1 ≤ h)
    (hw : h * (V \ U).card ≤ 5 * n) :
    (V.card : ℝ) ≤ Real.sqrt 2 * s + 12 * (ε * s) ∧
    V.card ≤ u + 1 + (V \ U).card ∧ (z : ℝ) ≤ 2 * s := by
  have hcard := card_sdiff_add_card_eq_card p.first
  have hnum : V.card ≤ u + 1 + (V \ U).card := by have := p.first_size; omega
  have hv : (V.card : ℝ) ≤ u + 1 + ((V \ U).card : ℝ) := by exact_mod_cast hnum
  have hr := scaled_card hh hw p.scale p.large
  push_cast at hr
  have hu : s < u - ε * s := by
    linarith only [p.rough, hv, hr, p.large, p.pos, mul_le_mul_of_nonneg_right p.small p.pos.le]
  have ho : (u : ℝ) ≤ z := Nat.cast_le.mpr p.order
  have hmax : (u : ℝ) ≤ Real.sqrt 2 * s + ε * s := by
    by_contra! h
    have ht : Real.sqrt 2 * s < u - ε * s := by linarith only [h]
    have hz : Real.sqrt 2 * s < z := by linarith only [ho, ht, p.large]
    have hm := mul_lt_mul_of_pos_of_nonneg' hz ht.le
      (mul_pos (by positivity) p.pos) (Nat.cast_nonneg _)
    have he : Real.sqrt 2 * s * (Real.sqrt 2 * s) = 2 * s ^ 2 := by
      rw [← sq, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [hm, he, p.product]
  refine ⟨by linarith only [hv, hr, hmax, p.large], hnum, ?_⟩
  apply le_of_mul_le_mul_right _ p.pos
  linarith only [p.product, mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg (α := ℝ) z)]

lemma Census.dense (p : Census A V E S U n h l u z s ε) (m : Tests A V E S n d h B)
    (hw : h * (V \ U).card ≤ 5 * n)
    (hex : 2 * (7 * (14 * d ^ 7 + 1) ^ 6 + 1) ≤ n / h)
    (x : H) (hx : x ∈ U ∩ S) :
    7 * (14 * d ^ 7 + 1) ^ 6 < (occupied A E S x).card := by
  obtain ⟨_, hsize, htotal⟩ := p.core m.depth hw
  obtain ⟨hu, hs⟩ := mem_inter.mp hx
  have ha := p.degrees x hu (by rintro rfl; exact m.nonzero hs)
  have hw' := scaled_card m.depth hw p.scale p.large
  have hb' := scaled_card m.depth p.bad p.scale p.large
  have he' : (((7 * (14 * d ^ 7 + 1) ^ 6 : ℕ) : ℝ)) ≤ ε * s :=
    (Nat.cast_le.mpr (by omega : 7 * (14 * d ^ 7 + 1) ^ 6 ≤ n / h)).trans p.scale
  have hdeg := degree_after_deletion (A := A) (B := E) m.iso x
  have hk : 2 * V.card ≤ (occupied A E S x).card + z + l + (V \ S).card +
      1 + (V \ U).card := by
    have := card_sdiff_add_card_eq_card m.iso
    omega
  have hk' : 2 * (V.card : ℝ) ≤ (occupied A E S x).card + (z : ℝ) + l +
      (V \ S).card + 1 + (V \ U).card := by exact_mod_cast hk
  push_cast at hw' hb'
  apply Nat.cast_lt (α := ℝ) |>.mp
  linarith only [hk', htotal, hw', hb', he', p.rough, p.large, p.loss, p.pos,
    mul_le_mul_of_nonneg_right p.small p.pos.le]

omit [Finite H] in
lemma Census.saturate (p : Census A V E S U n h l u z s ε)
    (hh : 1 ≤ h) (hw : h * (V \ U).card ≤ 5 * n)
    (hx : X ⊆ V)
    (hl : Real.sqrt 2 * Real.log 5 * s ≤
      X.card * Real.log 5 + ((V.card : ℝ) - X.card) * Real.log 3 + 5 * (ε * s)) :
    Real.sqrt 2 * s ≤ V.card + 5 * (ε * s) ∧
    (V.card : ℝ) ≤ X.card + 106 * (ε * s) ∧
    (z : ℝ) ≤ u + 60 * (ε * s) := by
  obtain ⟨hupper, hsize, ht⟩ := p.core hh hw
  have hl₅ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
  have hm : 0.5 ≤ Real.log 5 - Real.log 3 := by linarith only [log5_gt_16', radix_rates.1]
  have hv : 0 ≤ (V.card : ℝ) - X.card := sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hx))
  have hg := mul_le_mul_of_nonneg_left hm hv
  have hl' : Real.sqrt 2 * s ≤ V.card + 5 * (ε * s) := by
    apply le_of_mul_le_mul_right _ (by linarith only [log5_gt_16'] : 0 < Real.log 5)
    linarith only [hl, hg, hv, mul_le_mul_of_nonneg_left log5_gt_16'.le (mul_pos p.eps p.pos).le,
      p.large]
  have hx' : (V.card : ℝ) ≤ X.card + 106 * (ε * s) := by
    linarith only [hl, hg, mul_le_mul_of_nonneg_right hupper
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)),
      mul_le_mul_of_nonneg_left hl₅ (mul_pos p.eps p.pos).le]
  have hu : (V.card : ℝ) ≤ u + 11 * (ε * s) := by
    have hw' := scaled_card hh hw p.scale p.large
    push_cast at hw'
    have h : (V.card : ℝ) ≤ u + 1 + ((V \ U).card : ℝ) := by exact_mod_cast hsize
    linarith only [hw', h, p.large]
  have hz : (z : ℝ) ≤ Real.sqrt 2 * s + 34 * (ε * s) := by
    have hs_le : s ≤ Real.sqrt 2 * s :=
      le_mul_of_one_le_left p.pos.le (by norm_num [Real.one_le_sqrt])
    have hk : Real.sqrt 2 * s ≤ u + 16 * (ε * s) := by linarith only [hu, hl']
    have he : Real.sqrt 2 * s * (Real.sqrt 2 * s) = 2 * s ^ 2 := by
      rw [← sq, mul_pow, Real.sq_sqrt (by norm_num)]
    apply le_of_mul_le_mul_right _ (p.pos.trans_le hs_le)
    linarith only [p.product, he, mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) z),
      mul_le_mul_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_left hs_le
        (by norm_num : (0 : ℝ) ≤ 2))) (mul_pos p.eps p.pos).le]
  exact ⟨hl', hx', by linarith only [hz, hu, hl', p.large]⟩

lemma count_digits {a b j K : ℕ} (hk : 0 < K) (hs : s ≤ (j : ℝ))
    (he : 110 * ε * K ≤ 1) (hpos : 0 < s) (ha : (a : ℝ) ≤ b + 110 * (ε * s)) :
    a ≤ b + j / K := by
  by_cases hab : a ≤ b
  · exact hab.trans (Nat.le_add_right _ _)
  suffices a - b ≤ j / K by omega
  apply (Nat.le_div_iff_mul_le hk).mpr
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) K),
    mul_le_mul_of_nonneg_right he hpos.le, hs]

omit [Finite H] in
lemma Census.squared (p : Census A V E S U n h l u z s ε)
    (hl : Real.sqrt 2 * s ≤ V.card + 5 * (ε * s))
    {K : ℕ} (hk : 0 < K) (he : 110 * ε * K ≤ 1) :
    2 * A.card ≤ V.card ^ 2 + V.card / K * V.card := by
  have hv : s ≤ V.card := by linarith only [p.rough, p.pos]
  have hh : ⌈15 * (ε * s)⌉₊ ≤ 0 + V.card / K := by
    apply count_digits hk hv he p.pos
    rw [Nat.cast_zero]
    linarith only [Nat.ceil_lt_add_one (by linarith only [p.large] : 0 ≤ 15 * (ε * s)), p.large]
  rw [zero_add] at hh
  have ht : 15 * (ε * s) ≤ ((V.card / K : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hh)
  have hsqrts_le : Real.sqrt 2 * s ≤ 2 * (V.card : ℝ) :=
    mul_le_mul (by norm_num [Real.sqrt_le_iff]) hv p.pos.le (by norm_num)
  have hsqrts_eq : Real.sqrt 2 * s * (Real.sqrt 2 * s) = 2 * A.card := by
    rw [← sq, mul_pow, Real.sq_sqrt (by norm_num), p.area]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hmul := mul_le_mul_of_nonneg_right hl (add_nonneg
    (mul_nonneg (Real.sqrt_nonneg 2) p.pos.le) (Nat.cast_nonneg (α := ℝ) V.card))
  linarith only [hmul, hsqrts_eq, mul_le_mul_of_nonneg_right hsqrts_le (mul_pos p.eps p.pos).le,
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) V.card)]

lemma Census.ready (p : Census A V E S U n h l u z s ε)
    (b : Volumes V B.P₃ n d h f c q s ε) (m : Tests A V E S n d h B)
    (hex : 2 * (7 * (14 * d ^ 7 + 1) ^ 6 + 1) ≤ n / h)
    {K : ℕ} {δ : ℝ} (hk : 0 < K) (he : 110 * ε * K ≤ 1) (he' : 50 * ε ≤ δ) :
    ∃ X D : Finset H, X ⊆ V ∧ V.card ≤ X.card + V.card / K ∧
      2 * A.card ≤ V.card ^ 2 + V.card / K * V.card ∧
      (∀ x ∈ X, x ∈ occupied A E V x ∧ V.card ≤ (occupied A E V x).card + V.card / K) ∧
      (0 : H) ∈ D ∧
      (2 * (150 * n)) • V ⊆ digitBox V (fun _ => 5) + D ∧
      V.card * Real.log 5 + Real.log ((V.card • ((10000 : ℕ) • E) +
        (D + (150 * n) • E)).card : ℝ) ≤ Real.sqrt 2 * Real.log 5 * s + δ * V.card := by
  have hw := b.wing m p.pos p.eps (by linarith only [p.small]) p.nonempty p.prime p.cover
    p.first p.either p.bad hex p.minor p.cross
  let T := U ∩ S
  let R := V \ T
  have ht : T ⊆ V := inter_subset_left.trans p.first
  have hr : V \ R = T := Finset.sdiff_sdiff_eq_self ht
  have hz : (0 : H) ∈ R := mem_sdiff.mpr ⟨m.zero, fun he => m.nonzero (mem_inter.mp he).2⟩
  have hR : h * R.card ≤ 10 * n := by
    have hsub : R ⊆ (V \ U) ∪ (V \ S) := by
      intro a ha
      simp only [R, T, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at ha ⊢
      tauto
    have h' := Nat.mul_le_mul_left h ((card_le_card hsub).trans (card_union_le _ _))
    rw [mul_add] at h'
    have := p.bad
    omega
  have hcov := p.cover.trans (add_subset_add_right (add_subset_add_right p.first))
  obtain ⟨X, hx, hloop, k, lo, up, move, hsum⟩ :=
    m.rules (U := T) hcov inter_subset_right (p.dense m hw hex)
  have hi : V \ R ⊆ S := hr.subset.trans inter_subset_right
  rw [← hr] at move
  obtain ⟨J, hj, hnorm, hvol⟩ := b.positive m hz hi hR lo up move
  have hprice := b.normalize m Subset.rfl (show R ⊆ V from sdiff_subset) hz hi hR lo
    (fun x => (up x).trans (by decide)) move
  rw [hr] at hprice
  have hl := b.lower p.pos p.eps p.nonempty m.uniform p.prime m.zero (m.lift hcov)
  have hXV := hx.trans ht
  obtain ⟨hfst, hsnd, hother⟩ := p.saturate m.depth hw hXV (by linarith only [hl, hprice, hsum])
  have hsv : s ≤ V.card := by linarith only [p.pos, p.rough]
  refine ⟨X, J, hXV, count_digits hk hsv he p.pos (by linarith only [hsnd, p.large]),
    p.squared hfst hk he, ?_, hj, hnorm, ?_⟩
  · intro x h
    obtain ⟨hu, hs⟩ := mem_inter.mp (hx h)
    have ha := p.degrees x hu (by rintro rfl; exact m.nonzero hs)
    have hb : (V.card : ℝ) + u ≤ (occupied A E V x).card + (z : ℝ) + l := by
      exact_mod_cast ha
    exact ⟨hloop x h, count_digits hk hsv he p.pos (by linarith only [hb,
      p.loss, hother, p.large])⟩
  have hv := (p.core m.depth hw).1
  have hl₅ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
  have hd : 0 ≤ δ := by linarith only [he', p.eps]
  linarith only [mul_le_mul_of_nonneg_right hv (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)),
    hvol, mul_le_mul_of_nonneg_right he' p.pos.le, mul_le_mul_of_nonneg_left hsv hd,
    mul_le_mul_of_nonneg_left hl₅ (mul_pos p.eps p.pos).le]

/-- Under the stated volume bounds the census gives a scored cover on `Y`. -/
theorem score_of_census :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 0.00001 ∧
      ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H]
        (A V E S U F P Y Q : Finset H) (n d h f c q l u z r t : ℕ) (s : ℝ)
        (B : MatchingBalls V E 1 d),
        Census A V E S U n h l u z s ε →
        Volumes V B.P₃ n d h f c q s ε → Tests A V E S n d h B →
        2 * (7 * (14 * d ^ 7 + 1) ^ 6 + 1) ≤ n / h →
        E = ballOn F r + ballOn P t →
        Real.log (((9 * (F.card + P.card)) • E).card : ℝ) <
          Real.log ((Nat.card H).minFac : ℝ) →
        Q ⊆ E → Y ⊆ V + E → ScoredCover A Y Q := by
  obtain ⟨K, δ, hk, hd, score⟩ := score_of_normalization
  let ε := min 0.00001 (min (1 / (110 * K : ℝ)) (δ / 50))
  have he : 110 * ε * K ≤ 1 := by
    rw [mul_comm 110, mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have he' : 50 * ε ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 50)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, by unfold ε; positivity, min_le_left _ _, ?_⟩
  intro H _ _ _ A V E S U F P Y Q n d h f c q l u z r t s B p b m hex hb hp hq hy
  obtain ⟨X, D, hx, hsize, hsq, hdeg, hz, hnorm, hvol⟩ := p.ready b m hex hk he he'
  rw [b.ceil] at hnorm hvol
  have hK : 22 * K ≤ V.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [mul_le_mul_of_nonneg_right he p.pos.le,
      mul_le_mul_of_nonneg_right p.large (Nat.cast_nonneg (α := ℝ) K), p.rough, p.pos,
      Nat.cast_nonneg (α := ℝ) K]
  exact score H A Y Q V E F P X D r t s p.pos p.nonempty m.uniform p.prime
    (by rwa [signedBall_eq_ballOn,
      signedBall_eq_ballOn]) hp m.zero hq hy
    (p.cover.trans (add_subset_add_right (add_subset_add_right p.first))) hK
    hx hsize hsq hdeg hz hnorm hvol

end TripleSums
