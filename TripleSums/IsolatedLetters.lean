/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.WitnessPacking
public import TripleSums.Entropy

/-!
We normalize the tests on isolated letters and prove positivity of the associated digit counts.
(Section 7 of the paper.)
-/

@[expose] public section
namespace TripleSums
open Filter Finset Real
open scoped Pointwise
variable {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]
variable {V E F P Q Y : Finset H} {r t k n c d q h : ℕ}

variable {A W S U R I : Finset H} {s : ℝ}

/-- The common hypotheses of the local tests, at the final packing scale. -/
structure Tests (A V E S : Finset H) (n d h : ℕ) (B : MatchingBalls V E 1 d) : Prop where
  pos : 1 ≤ n
  depth : 1 ≤ h
  prime : 9 ^ h < (Nat.card H).minFac
  uniform : Uniform A 3 2
  zero : 0 ∈ V
  iso : S ⊆ V
  nonzero : 0 ∉ S
  stable : ballOn E 1 = E
  dom : 2 * Real.log ((ballOn E (20 * n * 1)).card : ℝ) <
    ((20 * n : ℕ) : ℝ) * Real.log (3 / 2 : ℝ)
  logp : Real.log ((ballOn E (3 * (20 * n) * 1)).card : ℝ) <
    Real.log ((Nat.card H).minFac : ℝ)
  far : ∀ x ∈ S, ∀ y ∈ V, y ≠ x →
    x - y ∉ ballOn (divMarks B.P₃ prime) (2 * (10000 * 90 ^ h * B.r₃))

variable {B : MatchingBalls V E 1 d}

omit [Finite H] in
lemma base_zero (P : Finset H) (r : ℕ) :
    cost2Ball ({0} : Finset H) P r = ballOn P r := by
  simp only [cost2Ball, nsmul_singleton, nsmul_zero, signedBall_eq_ballOn]
  exact zero_add _

omit [Finite H] in
lemma matchingBalls_subset (B : MatchingBalls V E 1 d) :
    E ⊆ B.P₃ ∧ B.P₁₃ ⊆ B.P₃ ∧ B.r₁₁ ≤ B.r₁₃ ∧ 1 ≤ B.r₁₃ ∧
      10 * B.r₁₃ ≤ B.r₃ ∧ B.r₃ = 200 * (20 * (200 * (4 * (4 *
        27 + 6) + 5) + 4) + 3) + 2 := by
  have hi := B.sub_13.trans (B.sub_2a.trans B.sub_2b)
  refine ⟨B.sub_E.trans (B.sub_11.trans (B.sub_12.trans hi)), hi, ?_⟩
  rw [B.eq_r3, B.eq_r2b, B.eq_r2a, B.eq_r13, B.eq_r12, B.eq_r11]
  decide

/-- A pair is occupied precisely when its sum differs from a point by a radius-one error. -/
lemma Tests.occupied_iff (m : Tests A V E S n d h B) {x y : H} :
    (A ∩ ({x + y} + E)).Nonempty ↔ ∃ z ∈ A, x + y - z ∈ ballOn E 1 := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hz, ht⟩ := mem_inter.mp hz
    obtain ⟨w, hw, e, he, rfl⟩ := mem_add.mp ht
    obtain rfl := mem_singleton.mp hw
    exact ⟨_, hz, ballOn_sub_symm (by rw [m.stable, add_sub_cancel_left]; exact he)⟩
  rintro ⟨z, hz, ht⟩
  have he := ballOn_sub_symm ht
  rw [m.stable] at he
  exact ⟨_, mem_inter.mpr ⟨hz, mem_add.mpr ⟨_, mem_singleton_self _, _, he, by abel⟩⟩⟩

lemma Tests.orient (m : Tests A V E S n d h B) (hc : A ⊆ W + V + E) :
    ∀ z ∈ A, ∃ a ∈ W, ∃ b ∈ V, z - (a + b) ∈ ballOn E 1 := by
  intro z hz
  obtain ⟨w, hw, e, he, rfl⟩ := mem_add.mp (hc hz)
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hw
  exact ⟨x, hx, y, hy, by rwa [m.stable, add_sub_cancel_left]⟩

lemma Tests.separate (m : Tests A V E S n d h B) {x y : H} (hx : x ∈ S)
    (hy : y ∈ V) (hne : x ≠ y) {j : ℕ} (hj : 1 ≤ j) (hk : j ≤ 9 ^ h) :
    j • (x - y) ∉ ballOn B.P₃ (2 * (9 ^ h * (9 + 1) ^ h * (10 * B.r₁₃))) := by
  intro he
  apply m.far x hx y hy (Ne.symm hne)
  apply mem_signedBall_divMarks m.prime hj hk
  apply ballOn_mono Subset.rfl _ he
  rw [← mul_pow, show 9 * (9 + 1) = 90 by rfl]
  have hr := (matchingBalls_subset B).2.2.2.2.1
  gcongr
  nlinarith [Nat.zero_le (90 ^ h)]

lemma Tests.rules (m : Tests A V E S n d h B) (hc : A ⊆ V + V + E) (hu : U ⊆ S)
    (hd : ∀ x ∈ U, 7 * (14 * d ^ 7 + 1) ^ 6 < (occupied A E S x).card) :
    ∃ X ⊆ U, (∀ x ∈ X, x ∈ occupied A E V x) ∧ ∃ k : H → ℕ,
      (∀ x, 1 ≤ k x) ∧ (∀ x, k x ≤ 5) ∧
      (∀ x ∈ U, ∃ y, y ≠ x ∧ DigitLinks k V B.P₁₃ (10 * B.r₁₃) x y) ∧
      ∑ x ∈ U, Real.log (k x : ℝ) ≤
        X.card * Real.log 5 + ((V.card : ℝ) - X.card) * Real.log 3 := by
  let X := U.filter fun x => (A ∩ ({x + x} + E)).Nonempty
  let k (a : H) := if a ∈ X then 5 else 3
  have hx : X ⊆ U := filter_subset _ _
  have hsv := hu.trans m.iso
  refine ⟨X, hx, fun x hx' => mem_filter.mpr ⟨hsv (hx hx'), (mem_filter.mp hx').2⟩,
    k, fun x => by unfold k; split <;> decide, fun x => by unfold k; split <;> decide, ?_, ?_⟩
  · have hi : ∀ x ∈ S, ∀ y ∈ V, y ≠ x → x - y ∉ ballOn B.P₃
        (2 * (10000 * 90 ^ h * B.r₃)) := by
      intro x hx y hy hne he
      apply m.far x hx y hy hne
      exact ballOn_mono (subset_divMarks _ (Nat.one_le_pow _ 9 (by decide)) m.prime) le_rfl he
    have hr : B.r₁₃ ≤ 10000 * 90 ^ h * B.r₃ := by
      have := (matchingBalls_subset B).2.2.2.2.1
      exact le_trans (by omega : B.r₁₃ ≤ B.r₃) (Nat.le_mul_of_pos_left _ (by positivity))
    intro x hxu
    have hg := hd x hxu
    simp only [occupied, m.occupied_iff] at hg
    by_cases hxl : x ∈ X
    · obtain ⟨y, hy, hn, z, hz, he⟩ := five_rule_of_looped m.pos m.uniform m.zero m.iso
        m.nonzero (m.orient hc) m.dom m.logp B hi ((matchingBalls_subset B).2.2.1.trans hr) (hu hxu)
        (m.occupied_iff.mp (mem_filter.mp hxl).2) (by omega)
      refine ⟨y, hn, hy, ?_⟩
      rw [show k x = 5 by simp [k, hxl]]
      exact ⟨z, hz, ballOn_mono (B.sub_11.trans B.sub_12)
        ((matchingBalls_subset B).2.2.1.trans (by omega)) he⟩
    have hno : ¬ ∃ z ∈ A, x + x - z ∈ ballOn E 1 :=
      fun e => hxl (mem_filter.mpr ⟨hxu, m.occupied_iff.mpr e⟩)
    obtain ⟨y, hy, hn, z, hz, he⟩ := three_of_no_loop m.pos m.uniform m.zero m.iso m.nonzero
      (m.orient hc) m.dom m.logp B hi hr (hu hxu) hno hg
    refine ⟨y, hn, hy, ?_⟩
    rw [show k x = 3 by simp [k, hxl]]
    exact ⟨z, hz, ballOn_mono Subset.rfl (by omega) he⟩
  have e₁ : ∑ x ∈ X, Real.log (k x : ℝ) = X.card * Real.log 5 := by
    rw [sum_congr rfl (g := fun _ => Real.log 5) (by intro x h; simp [k, h])]
    simp
  have e₂ : ∑ x ∈ U \ X, Real.log (k x : ℝ) = (U \ X).card * Real.log 3 := by
    rw [sum_congr rfl (g := fun _ => Real.log 3) (by
      intro x h; simp [k, (mem_sdiff.mp h).2])]
    simp
  rw [← sum_sdiff hx, e₁, e₂, add_comm]
  have hcard : ((U \ X).card : ℝ) + X.card ≤ V.card := by
    exact_mod_cast (card_sdiff_add_card_eq_card hx).le.trans (card_le_card hsv)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hcard)
    (Real.log_nonneg (by norm_num))) _

lemma Tests.normalize (m : Tests A V E S n d h B)
    (hv : W ⊆ V) (hr : R ⊆ W) (hz : (0 : H) ∈ R) (hi : W \ R ⊆ S)
    {k : H → ℕ} (lo : ∀ x, 1 ≤ k x) (up : ∀ x, k x ≤ 9)
    (links : ∀ x ∈ W \ R, ∃ y, y ≠ x ∧
      DigitLinks k W B.P₁₃ (10 * B.r₁₃) x y) (L : ℕ) :
    ∃ T ⊆ W, h * T.card ≤ 2 * W.card + h * (R.card + 1) ∧
      Real.log ((ballOn W L).card : ℝ) ≤
        (∑ x ∈ W \ R, Real.log (k x : ℝ)) +
        Real.log ((ballOn T (2 * L + 9 * W.card)).card : ℝ) +
        Real.log ((ballOn B.P₃ ((2 * L + 9 * W.card) * 10 ^ h * (10 *
          B.r₁₃))).card : ℝ) := by
  apply log_signedBall_of_normalized (R_max := 9) (L := 10 * B.r₁₃)
    (by decide) m.depth hr hz lo up
  · intro x hx
    obtain ⟨y, hn, hy, z, hz, he⟩ := links x hx
    exact ⟨y, hn, hy, z, hz, ballOn_mono (matchingBalls_subset B).2.1 le_rfl he⟩
  exact fun x hx y hy hne j hj hk => m.separate (hi hx) (hv hy) hne hj hk

lemma Tests.positive (m : Tests A V E S n d h B) (hz : (0 : H) ∈ R) (hi : V \ R ⊆ S)
    {k : H → ℕ} (lo : ∀ x, 1 ≤ k x) (up : ∀ x, k x ≤ 5)
    (links : ∀ x ∈ V \ R, ∃ y, y ≠ x ∧ DigitLinks k V B.P₁₃ (10 * B.r₁₃) x y) :
    ∃ T : Finset H, h * T.card ≤ 2 * V.card + h * (R.card + 2) ∧
      ∀ L : ℕ, L • V ⊆ digitBox V (fun _ => 5) +
        (ballOn T L + ballOn B.P₃ (L * 7 ^ h * (10 * B.r₁₃))) := by
  have hl : ∀ x ∈ V \ R, ∃ y, y ≠ x ∧
      Links k V {0} B.P₃ (10 * B.r₁₃) x y := by
    intro x hx
    obtain ⟨y, hn, hy, z, hz, he⟩ := links x hx
    refine ⟨y, hn, hy, z, hz, mem_cost2Ball_iff.mp ?_⟩
    rw [base_zero]
    exact ballOn_mono (matchingBalls_subset B).2.1 le_rfl he
  obtain ⟨T, ht, hw⟩ := positive_rule_cover (mem_singleton_self (0 : H))
    (by simp) m.zero hz k lo up m.depth hl (by
      intro x hx y hy hne j hj hk he
      have ha := mem_cost2Ball_iff.mpr he
      rw [base_zero] at ha
      apply m.separate (hi hx) hy hne hj (hk.trans (Nat.pow_le_pow_left (by decide) _))
      exact ballOn_mono Subset.rfl (by gcongr <;> decide) ha)
  exact ⟨T, ht, fun L => by simpa only [base_zero] using (hw L)⟩

end TripleSums
