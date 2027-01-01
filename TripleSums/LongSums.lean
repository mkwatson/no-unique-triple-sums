/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.IsolatedLetters

/-!
We lift the tests from letters to longer sums and prove the volume bounds used for the second
wing. (Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums
open Filter Finset Real
open scoped Pointwise
variable {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]
variable {V E F P Q Y : Finset H} {r t k n c d q h : ℕ}

variable {A W S U R I : Finset H} {s : ℝ}

variable {B : MatchingBalls V E 1 d} {f : ℕ} {ε : ℝ}

/-- The rule length bound after `f` steps. -/
def ruleLength (f : ℕ) := 300 * 1000 ^ f

/-- The root length bound for rules obtained after `f` steps. -/
def rootLength (f : ℕ) := 2 * ruleLength f + 10 ^ 10

/-- The length bound for marks after `h` further steps. -/
def markLength (f h : ℕ) := rootLength f * 10 ^ h * 1000000

/-- The residue bound as a function of the degree parameter `d`. -/
def residueLimit (d : ℕ) :=
  4 * (7 * (2 * (7 * d ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d ^ 6) + 1) ^ 5 + 1)

/-- Uniform volume bounds needed for the two normalization arguments. -/
structure Volumes (V P : Finset H) (n d h f c q : ℕ) (s ε : ℝ) : Prop where
  ceil : n = ⌈s⌉₊
  width : V.card ≤ 10 ^ 9 * n
  hh : h ≤ n
  hc : 0 < c
  hd : 0 < d
  blocks : V.card ≤ c * d
  choices : V.card ^ 11 * d ^ 7 < 4 ^ q
  roots : ∀ T : Finset H, h * T.card ≤ 3 * 10 ^ 9 * n →
    Real.log ((ballOn T (rootLength f * n)).card : ℝ) ≤ ε * s
  marks : Real.log ((ballOn P (markLength f h * n)).card : ℝ) ≤ ε * s
  added : ∀ T : Finset H, T.card ≤ f * (26 * q * c) →
    Real.log ((ballOn T (ruleLength f * n)).card : ℝ) ≤ ε * s
  last : ∀ T : Finset H, T.card ≤ residueLimit d ∨ 8 ^ f * T.card ≤ 7 ^ f * V.card →
    Real.log ((ballOn T (150 * n)).card : ℝ) ≤ ε * s

omit [Finite H] [AddCommGroup H] [DecidableEq H] in
lemma log_sub (ha : A.Nonempty) (hs : A ⊆ U) :
    Real.log (A.card : ℝ) ≤ Real.log (U.card : ℝ) :=
  Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ha)) (Nat.cast_le.mpr (card_le_card hs))

omit [Finite H] in
lemma log_pair (ha : A.Nonempty) (hs : A ⊆ U + W) :
    Real.log (A.card : ℝ) ≤ Real.log (U.card : ℝ) + Real.log (W.card : ℝ) := by
  have hs' : A ⊆ U + W + (0 : Finset H) := by rwa [add_zero]
  simpa using log_cover_three ha hs'

omit [Finite H] in
lemma log_ball (hw : W ⊆ P) (h : r ≤ t) :
    Real.log ((ballOn W r).card : ℝ) ≤ Real.log ((ballOn P t).card : ℝ) :=
  log_sub ⟨0, zero_mem_ballOn _ _⟩ (ballOn_mono hw h)

lemma rule_length (f : ℕ) : 300 ≤ ruleLength f ∧ ruleLength f ≤ rootLength f ∧
    rootLength f ≤ markLength f h ∧ 10 ^ 14 ≤ markLength f h := by
  have := Nat.one_le_pow f 1000 (by decide)
  have ht := Nat.le_mul_of_pos_right (rootLength f) (Nat.one_le_pow h 10 (by decide))
  have hu : 10 ^ 10 ≤ rootLength f := Nat.le_add_left _ _
  unfold markLength
  refine ⟨by unfold ruleLength; omega, by unfold rootLength; omega, by omega, by omega⟩

lemma Volumes.normalize (b : Volumes V B.P₃ n d h f c q s ε) (m : Tests A V E S n d h B)
    (hv : W ⊆ V) (hr : R ⊆ W) (hz : (0 : H) ∈ R) (hi : W \ R ⊆ S)
    (hs : h * R.card ≤ 10 * n)
    {k : H → ℕ} (lo : ∀ x, 1 ≤ k x) (up : ∀ x, k x ≤ 9)
    (links : ∀ x ∈ W \ R, ∃ y, y ≠ x ∧ DigitLinks k W B.P₁₃ (10 * B.r₁₃) x y) :
    Real.log ((ballOn W (ruleLength f * n)).card : ℝ) ≤
      (∑ x ∈ W \ R, Real.log (k x : ℝ)) + 2 * (ε * s) := by
  obtain ⟨T, _, ht, hw⟩ := m.normalize hv hr hz hi lo up links (ruleLength f * n)
  have hW := (card_le_card hv).trans b.width
  have ht' : h * T.card ≤ 3 * 10 ^ 9 * n := by
    rw [Nat.mul_add, mul_one] at ht
    have := b.hh
    norm_num at hW ⊢
    omega
  have hr' : 2 * (ruleLength f * n) + 9 * W.card ≤ rootLength f * n := by
    unfold rootLength
    rw [add_mul, mul_assoc]
    norm_num at hW ⊢
    omega
  have hl : 10 * B.r₁₃ ≤ 1000000 := by
    rw [B.eq_r13, B.eq_r12, B.eq_r11]
    decide
  have hb : (2 * (ruleLength f * n) + 9 * W.card) * 10 ^ h * (10 * B.r₁₃) ≤
      markLength f h * n := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ hr') hl).trans
    unfold markLength
    exact le_of_eq (by ring)
  have hlog := (log_ball (Subset.rfl : T ⊆ T) hr').trans (b.roots T ht')
  have hlog' := (log_ball (Subset.rfl : B.P₃ ⊆ B.P₃) hb).trans b.marks
  linarith only [hw, hlog, hlog']

omit [Finite H] in
lemma Volumes.price (b : Volumes V Q n d h f c q s ε)
    (ht : P.card ≤ f * (26 * q * c)) (hr : r ≤ 1000 ^ f) (W : Finset H) :
    Real.log (((150 * n) • cost2Ball (ballOn W 1 + ballOn Q 1) P r).card : ℝ) ≤
      Real.log ((ballOn W (ruleLength f * n)).card : ℝ) + 2 * (ε * s) := by
  unfold cost2Ball
  rw [signedBall_eq_ballOn, nsmul_add, nsmul_ballOn,
    ← mul_smul, nsmul_add, nsmul_ballOn,
    nsmul_ballOn, mul_one]
  have hz : 150 * n * r ≤ ruleLength f * n := by
    unfold ruleLength
    rw [mul_right_comm]
    gcongr
    norm_num
  have hh := rule_length (h := h) f
  apply (log_cover_three ⟨_, add_mem_add (add_mem_add (zero_mem_ballOn _ _)
    (zero_mem_ballOn _ _)) (zero_mem_ballOn _ _)⟩
      (add_subset_add (add_subset_add (ballOn_mono Subset.rfl hz)
        (ballOn_mono Subset.rfl (hz.trans (Nat.mul_le_mul_right n
          (hh.2.1.trans hh.2.2.1))))) (ballOn_mono Subset.rfl hz))).trans
  linarith only [b.marks, b.added P ht]

lemma no_box_of_price (hs : 0 < s) (hn : n = ⌈s⌉₊)
    (hp : Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card H).minFac : ℝ))
    (hE_mem : (0 : H) ∈ E)
    (h : Real.log (((150 * n) • E).card : ℝ) < Real.sqrt 2 * Real.log 5 * s) :
    ∀ (U : Fin 3 → Finset H) (x : Fin 3 → H),
      (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + E) → ¬ ClosedBox U := by
  subst n
  let k := 50 * ⌈s⌉₊
  have hk : 1 ≤ k := Nat.mul_pos (by decide) (Nat.ceil_pos.mpr hs)
  rw [show 150 * ⌈s⌉₊ = 3 * k by unfold k; ring] at h
  have hl : Real.log ((k • E).card : ℝ) < Real.sqrt 2 * Real.log 5 * s := by
    apply lt_of_le_of_lt _ h
    have hpos : (0 : ℝ) < (k • E).card := by
      exact_mod_cast card_pos.mpr ⟨0, zero_mem_nsmul hE_mem⟩
    exact Real.log_le_log hpos (Nat.cast_le.mpr
      (card_le_card (nsmul_subset_nsmul_of_zero hE_mem (by omega : k ≤ 3 * k))))
  have hdom : 2 * Real.log ((k • E).card : ℝ) < k * Real.log (3 / 2 : ℝ) := by
    have hl₅ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    have hmax : Real.sqrt 2 * Real.log 5 ≤ 8 := by
      have hrt : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
      nlinarith only [hl₅, hrt, Real.sqrt_nonneg 2]
    have hks : 50 * s ≤ (k : ℝ) := by
      dsimp [k]
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil s) (by norm_num)
    linarith only [hl, mul_le_mul_of_nonneg_right hmax hs.le, hks, hs,
      mul_le_mul_of_nonneg_left log_three_halves_gt'.le (Nat.cast_nonneg (α := ℝ) k)]
  exact no_closed_box_of_ball E k hk hE_mem hdom (h.trans hp)

/-- If one summand always lies in W, absorb the remaining single letters with W in the base.
Its long sums must then pay almost the entire cost. -/
lemma Volumes.lower {H : Type} [AddCommGroup H] [Finite H] [DecidableEq H]
    {V Q W A : Finset H} (b : Volumes V Q n d h f c q s ε) (hs : 0 < s) (hε : 0 < ε)
    (hA : A.Nonempty) (hu : Uniform A 3 2)
    (hp : Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card H).minFac : ℝ))
    (hv : (0 : H) ∈ V) (hc : A ⊆ W + V + ballOn Q 1) :
    Real.sqrt 2 * Real.log 5 * s ≤
      Real.log ((ballOn W (ruleLength f * n)).card : ℝ) + 3 * (ε * s) := by
  by_contra! h
  let D := ballOn W 1 + ballOn Q 1
  have hz : (0 : H) ∈ D := by
    simpa [D] using add_mem_add (zero_mem_ballOn W 1) (zero_mem_ballOn Q 1)
  have hsD : ∀ x ∈ D, -x ∈ D := by
    have he : -D = D := by simp [D, neg_ballOn, add_comm]
    exact fun x hx => he ▸ (Finset.neg_mem_neg hx)
  have hn : ∀ (P : Finset H) (r : ℕ), (∅ : Finset H) ⊆ P →
      P.card ≤ (∅ : Finset H).card + f * (26 * q * c) → r ≤ 1000 ^ f * 1 →
      ∀ (U : Fin 3 → Finset H) (x : Fin 3 → H),
        (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + cost2Ball D P r) →
          ¬ ClosedBox U := by
    intro P r _ ht hr
    rw [card_empty, zero_add] at ht
    rw [mul_one] at hr
    refine no_box_of_price hs b.ceil hp (zero_mem_cost2Ball hz P r) ?_
    apply (b.price ht hr W).trans_lt
    linarith only [h, mul_pos hε hs]
  have hcore : coreSumset ({0} : Finset H) (fun _ _ => True) = {0} := by
    ext x
    simp [coreSumset]
  have he : ({0} : Finset H) ∪ V = V := union_eq_right.mpr (singleton_subset_iff.mpr hv)
  have hcov : A ⊆ (coreSumset ({0} : Finset H) (fun _ _ => True) ∪ V) + cost2Ball D ∅ 1 := by
    rw [hcore, he, cost2Ball, one_smul, signedBall_eq_ballOn]
    intro z ha
    obtain ⟨u, hu, e, he, rfl⟩ := mem_add.mp (hc ha)
    obtain ⟨w, hw, v, hv, rfl⟩ := mem_add.mp hu
    exact mem_add.mpr ⟨v, hv, _, add_mem_add (add_mem_add (mem_ballOn_one hw) he)
      (zero_mem_ballOn _ _), by abel⟩
  obtain ⟨T, P, r, _, _, _, ht, hr, hc', ht'⟩ :=
    twoPool_split_core_single_letter_absorb (H := H) (q := q) (fuel := f) (E₀ := D)
      (corePairProp_fullSquare (mem_singleton_self (0 : H)))
      hu hz hsD b.hc b.hd (M_end := residueLimit d) le_rfl V ∅ 1 le_rfl
      (by rw [he]; exact b.blocks) (by rw [he]; exact b.choices) hcov hn
  rw [card_empty, zero_add] at ht
  rw [mul_one] at hr
  rw [hcore] at hc'
  have hm : insert 0 A ⊆ ballOn T 1 + cost2Ball D P r := by
    refine insert_subset ?_ (hc'.trans (add_subset_add_right ?_))
    · simpa using add_mem_add (zero_mem_ballOn T 1) (zero_mem_cost2Ball hz P r)
    exact union_subset (singleton_subset_iff.mpr (zero_mem_ballOn _ _))
      (fun _ hx => mem_ballOn_one hx)
  have hsum := nsmul_subset_nsmul_left (n := 150 * n) hm
  rw [nsmul_add, nsmul_ballOn, mul_one] at hsum
  have he' := log_pair ⟨0, zero_mem_nsmul (mem_insert_self _ _)⟩ hsum
  have hl := long_sum_lower hs hA hu hp
  rw [← b.ceil] at hl
  have hvol := b.price ht hr W
  unfold D at he'
  linarith only [hvol, he', b.last T ht', h, hl]

lemma mark_radius (hw : k ≤ 10 ^ 9 * n) (hr : r ≤ 1000000) :
    k * 10000 + (2 * (150 * n) * 7 ^ h * r + 150 * n) ≤ markLength f h * n := by
  have he := Nat.mul_le_mul_right n (Nat.one_le_pow h 10 (by decide))
  have hpow_le : 10 ^ 10 ≤ rootLength f := Nat.le_add_left _ _
  calc
    _ ≤ 10 ^ 9 * n * 10000 + (2 * (150 * n) * 10 ^ h * 1000000 + 150 * n) := by
      gcongr
      decide
    _ ≤ 10 ^ 10 * 10 ^ h * 1000000 * n := by linarith only [he, Nat.zero_le n]
    _ ≤ _ := by unfold markLength; gcongr

lemma Tests.lift (m : Tests A V E S n d h B) (hc : A ⊆ W + V + E) :
    A ⊆ W + V + ballOn B.P₃ 1 := by
  apply hc.trans (add_subset_add_left ?_)
  exact m.stable.ge.trans (ballOn_mono (matchingBalls_subset B).1 le_rfl)

lemma Volumes.positive (b : Volumes V B.P₃ n d h f c q s ε) (m : Tests A V E S n d h B)
    (hz : (0 : H) ∈ R) (hi : V \ R ⊆ S) (hs : h * R.card ≤ 10 * n)
    {k : H → ℕ} (lo : ∀ x, 1 ≤ k x) (up : ∀ x, k x ≤ 5)
    (links : ∀ x ∈ V \ R, ∃ y, y ≠ x ∧ DigitLinks k V B.P₁₃ (10 * B.r₁₃) x y) :
    ∃ D : Finset H, (0 : H) ∈ D ∧
      (2 * (150 * n)) • V ⊆ digitBox V (fun _ => 5) + D ∧
      Real.log ((V.card • ((10000 : ℕ) • E) + (D + (150 * n) • E)).card :
        ℝ) ≤ 2 * (ε * s) := by
  obtain ⟨T, ht, hn⟩ := m.positive hz hi lo up links
  let L := 2 * (150 * n)
  let J := L * 7 ^ h * (10 * B.r₁₃)
  let D := ballOn T L + ballOn B.P₃ J
  have hT : h * T.card ≤ 3 * 10 ^ 9 * n := by
    rw [Nat.mul_add, mul_comm h 2] at ht
    have := b.hh
    have := b.width
    norm_num at this ⊢
    omega
  have hl : L ≤ rootLength f * n := by
    have hh := rule_length (h := h) f
    unfold L
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hm := mark_radius (f := f) (h := h) (r := 10 * B.r₁₃) b.width (by
    rw [B.eq_r13, B.eq_r12, B.eq_r11]
    decide)
  have hz' : (0 : H) ∈ D := by
    simpa [D] using add_mem_add (zero_mem_ballOn T L) (zero_mem_ballOn B.P₃ J)
  refine ⟨D, hz', hn L, ?_⟩
  have hb : (0 : H) ∈ E := m.stable ▸ zero_mem_ballOn E 1
  have hb' : ∀ a : ℕ, a • E ⊆ ballOn B.P₃ a := by
    intro a
    have he : E ⊆ ballOn B.P₃ 1 := fun _ hx => mem_ballOn_one ((matchingBalls_subset B).1 hx)
    simpa only [nsmul_ballOn, mul_one] using nsmul_subset_nsmul_left (n := a) he
  have ha : V.card • ((10000 : ℕ) • E) + (D + (150 * n) • E) ⊆
      ballOn T (rootLength f * n) + ballOn B.P₃ (markLength f h * n) := by
    rw [← mul_smul]
    apply (add_subset_add (hb' _) (add_subset_add_left (hb' _))).trans
    unfold D
    rw [add_assoc (ballOn T L), add_left_comm, ballOn_add_ballOn,
      ballOn_add_ballOn]
    exact add_subset_add (ballOn_mono Subset.rfl hl) (ballOn_mono Subset.rfl hm)
  apply (log_pair ⟨_, add_mem_add (zero_mem_nsmul (zero_mem_nsmul hb))
    (add_mem_add hz' (zero_mem_nsmul hb))⟩ ha).trans
  linarith only [b.roots T hT, b.marks]

end TripleSums
