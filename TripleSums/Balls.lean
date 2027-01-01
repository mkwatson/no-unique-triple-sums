/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Boxes

/-!
We bound the volume of a signed ball and show how to enlarge the set of marks to allow division
by small integers. (Section 4 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise

/-! ### Basic `ballOn` API -/

section SignedBallAPI

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The generator set `{0} ∪ F ∪ -F` is symmetric. -/
lemma neg_symmGen (F : Finset G) : -({0} ∪ F ∪ -F) = {0} ∪ F ∪ -F := by
  ext x
  simp only [Finset.mem_neg, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨y, (rfl | hy) | ⟨z, hz, rfl⟩, rfl⟩
    · exact Or.inl (Or.inl (neg_zero))
    · exact Or.inr ⟨y, hy, rfl⟩
    · exact Or.inl (Or.inr (by simpa using hz))
  · rintro ((rfl | hx) | ⟨y, hy, rfl⟩)
    · exact ⟨0, Or.inl (Or.inl rfl), neg_zero⟩
    · exact ⟨-x, Or.inr ⟨x, hx, rfl⟩, neg_neg x⟩
    · exact ⟨y, Or.inl (Or.inr hy), rfl⟩

/-- `0` belongs to `{0} ∪ F ∪ -F`. -/
lemma zero_mem_symmGen (F : Finset G) : (0 : G) ∈ {0} ∪ F ∪ -F := by
  simp

/-- `0` belongs to every `ballOn F r`. -/
lemma zero_mem_ballOn (F : Finset G) (r : ℕ) : (0 : G) ∈ ballOn F r := by
  induction r with
  | zero => simp [ballOn_eq_nsmul, Finset.mem_zero]
  | succ r ih =>
    rw [ballOn_eq_nsmul, succ_nsmul]
    simpa [ballOn_eq_nsmul] using Finset.add_mem_add ih (zero_mem_symmGen F)

/-- Every element of `F` belongs to `ballOn F 1`. -/
lemma mem_ballOn_one {F : Finset G} {x : G} (hx : x ∈ F) : x ∈ ballOn F 1 := by
  rw [ballOn_eq_nsmul, one_nsmul]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)

/-- `ballOn F r` is symmetric under negation. -/
lemma neg_ballOn (F : Finset G) (r : ℕ) : -(ballOn F r) = ballOn F r := by
  rw [ballOn_eq_nsmul, ← neg_nsmul, neg_symmGen]

/-- Negating an element preserves membership in `ballOn F r`. -/
lemma neg_mem_ballOn {F : Finset G} {r : ℕ} {x : G} (hx : x ∈ ballOn F r) :
    -x ∈ ballOn F r := by
  rw [← neg_ballOn]
  exact Finset.neg_mem_neg hx

/-- Monotonicity of `ballOn` in both generator set and radius. -/
lemma ballOn_mono {F Q : Finset G} {r s : ℕ} (hFQ : F ⊆ Q) (hrs : r ≤ s) :
    ballOn F r ⊆ ballOn Q s := by
  have hgen : ({0} ∪ F ∪ -F) ⊆ ({0} ∪ Q ∪ -Q) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_neg] at hx ⊢
    rcases hx with (rfl | hx) | ⟨y, hy, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (hFQ hx))
    · exact Or.inr ⟨y, hFQ hy, rfl⟩
  have hballOn_sub : ballOn F r ⊆ ballOn Q r := by
    rw [ballOn_eq_nsmul, ballOn_eq_nsmul]
    exact Finset.nsmul_subset_nsmul_left hgen
  have hballOn_sub' : ballOn Q r ⊆ ballOn Q s := by
    have heq : s = (s - r) + r := (Nat.sub_add_cancel hrs).symm
    rw [ballOn_eq_nsmul, ballOn_eq_nsmul, heq, add_nsmul]
    intro x hx
    have hs_mem : (0 : G) ∈ (s - r) • ({0} ∪ Q ∪ -Q) := by
      rw [← ballOn_eq_nsmul]
      exact zero_mem_ballOn Q (s - r)
    simpa using Finset.add_mem_add hs_mem hx
  exact hballOn_sub.trans hballOn_sub'

/-- Additivity of `ballOn` in the radius. -/
lemma ballOn_add_ballOn (F : Finset G) (r s : ℕ) :
    ballOn F r + ballOn F s = ballOn F (r + s) := by
  rw [ballOn_eq_nsmul, ballOn_eq_nsmul, ballOn_eq_nsmul, add_nsmul]

/-- Sums of elements in `ballOn` add radii. -/
lemma add_mem_ballOn {F : Finset G} {r s : ℕ} {x y : G}
    (hx : x ∈ ballOn F r) (hy : y ∈ ballOn F s) :
    x + y ∈ ballOn F (r + s) := by
  rw [← ballOn_add_ballOn]
  exact Finset.add_mem_add hx hy

/-- Differences of elements in `ballOn` add radii. -/
lemma sub_mem_ballOn {F : Finset G} {r s : ℕ} {x y : G}
    (hx : x ∈ ballOn F r) (hy : y ∈ ballOn F s) :
    x - y ∈ ballOn F (r + s) := by
  rw [sub_eq_add_neg]
  exact add_mem_ballOn hx (neg_mem_ballOn hy)

/-- Symmetry of difference membership in `ballOn`. -/
lemma ballOn_sub_symm {F : Finset G} {r : ℕ} {x y : G}
    (h : x - y ∈ ballOn F r) : y - x ∈ ballOn F r := by
  simpa [neg_sub] using neg_mem_ballOn h

/-- Iterated Minkowski sum of a `ballOn`. -/
lemma nsmul_ballOn (F : Finset G) (a b : ℕ) :
    a • ballOn F b = ballOn F (a * b) := by
  rw [ballOn_eq_nsmul, ballOn_eq_nsmul, ← mul_nsmul']

/-- Nested `ballOn` collapses radii multiplicatively. -/
lemma ballOn_ballOn_subset (F : Finset G) (a b : ℕ) :
    ballOn (ballOn F b) a ⊆ ballOn F (a * b) := by
  have hgen : ({0} ∪ ballOn F b ∪ -ballOn F b) ⊆ ballOn F b := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, neg_ballOn] at hx
    rcases hx with (rfl | hx) | hx
    · exact zero_mem_ballOn F b
    · exact hx
    · exact hx
  calc ballOn (ballOn F b) a
      ⊆ a • ballOn F b := by
        rw [ballOn_eq_nsmul]
        exact Finset.nsmul_subset_nsmul_left hgen
    _ = ballOn F (a * b) := nsmul_ballOn F a b

/-- Sum of `s.card` elements of `ballOn F r` lies in `ballOn F (s.card * r)`. -/
lemma sum_mem_signedBall {ι : Type*} (s : Finset ι) (f : ι → G) (F : Finset G) (r : ℕ)
    (hf : ∀ i ∈ s, f i ∈ ballOn F r) :
    ∑ i ∈ s, f i ∈ ballOn F (s.card * r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_ballOn F 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact add_mem_ballOn (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end SignedBallAPI

/-! ### Exact binomial volume bound -/

section Volume

/-- The number of functions `c : Fin m → ℕ` with `∑ i, c i ≤ N` is `Nat.choose (N +
  m) m`. -/
private lemma card_weakCompositions (m N : ℕ) :
    ((Fintype.piFinset fun _ : Fin m => Finset.range (N + 1)).filter
      fun c => ∑ i : Fin m, c i ≤ N).card = Nat.choose (N + m) m := by
  induction m generalizing N with
  | zero =>
    simp
  | succ m ih =>
    let S (M : ℕ) := (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (M + 1)).filter
      fun c => ∑ i : Fin (m + 1), c i ≤ M
    change (S N).card = Nat.choose (N + (m + 1)) (m + 1)
    have hpart : (S N).card = ∑ k ∈ Finset.range (N + 1),
        ((S N).filter fun c => c 0 = k).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hc
          have hc_lt : c 0 < N + 1 := Finset.mem_range.mp
            (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1 0)
          exact ⟨c 0, hc_lt, hc, rfl⟩
        · rintro ⟨_, _, hc, _⟩; exact hc
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro c hca hcb
        exact hab ((Finset.mem_filter.mp hca).2.symm.trans (Finset.mem_filter.mp hcb).2)
    rw [hpart]
    have hfiber : ∀ k ∈ Finset.range (N + 1),
        ((S N).filter fun c => c 0 = k).card = Nat.choose ((N - k) + m) m := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← ih (N - k)]
      refine Finset.card_bij (fun c _ => fun i : Fin m => c i.succ) ?_ ?_ ?_
      · intro c hc
        obtain ⟨hcS, hc0⟩ := Finset.mem_filter.mp hc
        obtain ⟨_, hc_sum⟩ := Finset.mem_filter.mp hcS
        rw [Fin.sum_univ_succ, hc0] at hc_sum
        have hsum_succ : ∑ j : Fin m, c j.succ ≤ N - k := by omega
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hsum_succ⟩
        rw [Finset.mem_range]
        have hle : c i.succ ≤ ∑ j : Fin m, c j.succ :=
          Finset.single_le_sum (f := fun j : Fin m => c j.succ) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        omega
      · intro c₁ hc₁ c₂ hc₂ heq
        funext i
        refine Fin.cases ?_ (fun j => congrFun heq j) i
        exact (Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm
      · intro d hd
        obtain ⟨_, hd_sum⟩ := Finset.mem_filter.mp hd
        refine ⟨Fin.cons k d, ?_, by funext i; simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩,
          by simp⟩
        · intro i
          refine Fin.cases (by rw [Finset.mem_range]; simp only [Fin.cons_zero]; omega)
            (fun j => ?_) i
          rw [Finset.mem_range]
          simp only [Fin.cons_succ]
          have hle : d j ≤ ∑ l : Fin m, d l :=
            Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    rw [Finset.sum_congr rfl hfiber]
    have hrev : ∑ k ∈ Finset.range (N + 1), Nat.choose ((N - k) + m) m =
        ∑ r ∈ Finset.range (N + 1), Nat.choose (r + m) m := by
      refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨N - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hrev]
    have hsum := Nat.sum_range_add_choose N m
    rw [show N + m + 1 = N + (m + 1) by omega] at hsum
    exact hsum

/-- Exact stars-and-bars cardinality bound for `ballOn Q N`. -/
theorem card_signedBall_le_choose {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Q : Finset G) (N : ℕ) :
    (ballOn Q N).card ≤ Nat.choose (N + 2 * Q.card) (2 * Q.card) := by
  classical
  let S : Finset G := (Q ∪ -Q).erase 0
  have hS_card : S.card ≤ 2 * Q.card := by
    calc S.card ≤ (Q ∪ -Q).card := Finset.card_erase_le
      _ ≤ Q.card + (-Q).card := Finset.card_union_le _ _
      _ = 2 * Q.card := by simp [two_mul]
  let m := S.card
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let comps := (Fintype.piFinset fun _ : Fin m => Finset.range (N + 1)).filter
    fun c => ∑ i : Fin m, c i ≤ N
  let eval : (Fin m → ℕ) → G := fun c => ∑ i : Fin m, c i • (e i).val
  have hsub : ballOn Q N ⊆ comps.image eval := by
    intro t ht
    rw [ballOn_eq_nsmul] at ht
    obtain ⟨u, hu, rfl⟩ := exists_tuple_of_mem_nsmul ht
    let c : Fin m → ℕ := fun i => (Finset.univ.filter fun j : Fin N => u j = (e i).val).card
    have hc_sum : ∑ i : Fin m, c i ≤ N := by
      have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
          (fun i => Finset.univ.filter fun j : Fin N => u j = (e i).val) := by
        intro i₁ _ i₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro j hj₁ hj₂
        exact hne (e.injective (Subtype.ext
          ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)))
      calc ∑ i : Fin m, c i
          = (Finset.univ.biUnion fun i : Fin m =>
              Finset.univ.filter fun j : Fin N => u j = (e i).val).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := by simp
    refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hc_sum⟩, ?_⟩
    · have hle : c i ≤ ∑ l : Fin m, c l :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · have hu_mem : ∀ j : Fin N, u j = 0 ∨ u j ∈ S := by
        intro j
        have hj := hu j
        simp only [Finset.mem_union, Finset.mem_singleton] at hj
        by_cases hzeroBound : u j = 0
        · exact Or.inl hzeroBound
        · refine Or.inr (Finset.mem_erase.mpr ⟨hzeroBound, ?_⟩)
          rcases hj with (hleft | hleft) | hleft
          · exact (hzeroBound hleft).elim
          · exact Finset.mem_union_left _ hleft
          · exact Finset.mem_union_right _ hleft
      calc eval c
          = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin N =>
            u j = (e i).val), u j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2, Finset.sum_const]
        _ = ∑ x ∈ S, ∑ j ∈ Finset.univ.filter (fun j : Fin N => u j = x), u j := by
            rw [← Finset.sum_coe_sort S
              (fun x => ∑ j ∈ Finset.univ.filter (fun j : Fin N => u j = x), u j)]
            exact Equiv.sum_comp e
              (fun x : S => ∑ j ∈ Finset.univ.filter (fun j : Fin N => u j = x.val), u j)
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin N => u j ∈ S), u j := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (s := Finset.univ.filter fun j : Fin N => u j ∈ S) (t := S) (g := u)
              (fun j hj => (Finset.mem_filter.mp hj).2) u]
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr ?_ fun _ _ => rfl
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨h.symm ▸ hx, h⟩, fun h => h.2⟩
        _ = ∑ j : Fin N, u j := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => u j ∈ S) u]
            have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N => u j ∉ S), u j = 0 :=
              Finset.sum_eq_zero fun j hj =>
                (hu_mem j).resolve_right (Finset.mem_filter.mp hj).2
            rw [hzero, add_zero]
  have hchoose_mono : ∀ a b : ℕ, a ≤ b → Nat.choose (N + a) a ≤ Nat.choose (N + b) b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step b _ ih =>
      exact ih.trans (by
        rw [Nat.add_succ, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _)
  calc (ballOn Q N).card
      ≤ (comps.image eval).card := Finset.card_le_card hsub
    _ ≤ comps.card := Finset.card_image_le
    _ = Nat.choose (N + m) m := card_weakCompositions m N
    _ ≤ Nat.choose (N + 2 * Q.card) (2 * Q.card) := hchoose_mono m (2 * Q.card) hS_card

/-- Elementary entropy upper bound on binomial coefficients: `Nat.choose (N + b) b ≤ (e * (1 +
N / b)) ^ b` for `1 ≤ b` and `1 ≤ N`. -/
theorem choose_le_exp_pow {N b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) :
    (Nat.choose (N + b) b : ℝ) ≤ (Real.exp 1 * (1 + (N : ℝ) / b)) ^ b := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  let t : ℝ := (b : ℝ) / N
  have htpos : 0 < t := div_pos hbpos hNpos
  have hterm : (Nat.choose (N + b) b : ℝ) * t ^ b ≤ (1 + t) ^ (N + b) := by
    have hpow := add_pow t (1 : ℝ) (N + b)
    rw [add_comm t 1] at hpow
    rw [hpow]
    have hmem : b ∈ Finset.range (N + b + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun m => t ^ m * (1 : ℝ) ^ (N + b - m) *
      (Nat.choose (N + b) m : ℝ)) (fun m _ => by positivity) hmem
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle
  have hexp : (1 + t) ^ N ≤ (Real.exp 1) ^ b := by
    have ht_le : (1 + t) ^ N ≤ (Real.exp t) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp t]) N
    rw [← Real.exp_nat_mul] at ht_le
    rw [← Real.exp_nat_mul, mul_one]
    have hNt : (N : ℝ) * t = b := by unfold t; field_simp
    rwa [hNt] at ht_le
  have hdiv : (1 + t) / t = 1 + (N : ℝ) / b := by
    unfold t
    field_simp
    ring
  have htb_pos : 0 < t ^ b := pow_pos htpos b
  rw [← le_div_iff₀ htb_pos] at hterm
  calc (Nat.choose (N + b) b : ℝ)
      ≤ (1 + t) ^ (N + b) / t ^ b := hterm
    _ = (1 + t) ^ N * ((1 + t) / t) ^ b := by rw [pow_add, mul_div_assoc, ← div_pow]
    _ ≤ (Real.exp 1) ^ b * (1 + (N : ℝ) / b) ^ b := by
        rw [hdiv]
        exact mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (Real.exp 1 * (1 + (N : ℝ) / b)) ^ b := (mul_pow _ _ _).symm

/-- Logarithmic volume bound for `ballOn Q N` when `1 ≤ Q.card` and `1 ≤ N`. -/
theorem log_card_signedBall_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Q : Finset G) (N : ℕ) (hQ : 1 ≤ Q.card) (hN : 1 ≤ N) :
    Real.log (ballOn Q N).card ≤
      (2 * Q.card : ℝ) * (1 + Real.log (1 + (N : ℝ) / (2 * Q.card))) := by
  have hpos : (0 : ℝ) < (ballOn Q N).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_ballOn Q N⟩)
  have hleft : ((ballOn Q N).card : ℝ) ≤
      (Real.exp 1 * (1 + (N : ℝ) / ((2 * Q.card : ℕ) : ℝ))) ^ (2 * Q.card) :=
    (Nat.cast_le.mpr (card_signedBall_le_choose Q N)).trans
      (choose_le_exp_pow hN (by omega))
  have hlog := Real.log_le_log hpos hleft
  rw [Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at hlog
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hlog

/-- Uniform logarithmic volume bound for `ballOn Q N` that also handles `Q = ∅` or `N = 0`: if
`Q.card ≤ B` (`1 ≤ B`) and `N ≤ M` (`1 ≤ M`), then `Real.log (ballOn Q N).card ≤
  2 * B * (1 +
Real.log (1 + M / (2 * B)))`. -/
theorem log_card_signedBall_le_of_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Q : Finset G} {N : ℕ} {B M : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hQB : (Q.card : ℝ) ≤ B) (hNM : (N : ℝ) ≤ M) :
    Real.log (ballOn Q N).card ≤ 2 * B * (1 + Real.log (1 + M / (2 * B))) := by
  by_cases hQ0 : Q.card = 0
  · have hQemp : Q = ∅ := Finset.card_eq_zero.mp hQ0
    have hcard : (ballOn Q N).card = 1 := by
      have hsub : ballOn Q N ⊆ {0} := by
        have hgen : ({0} ∪ Q ∪ -Q) = {0} := by simp [hQemp]
        have hns : ∀ n : ℕ, n • ({0} : Finset G) = {0} := by
          intro n
          induction n with
          | zero => ext y; simp [Finset.mem_zero]
          | succ n ih => rw [succ_nsmul, ih, Finset.singleton_add_singleton, add_zero]
        rw [ballOn_eq_nsmul, hgen, hns N]
      exact le_antisymm ((Finset.card_le_card hsub).trans (by simp))
        (Finset.card_pos.mpr ⟨0, zero_mem_ballOn Q N⟩)
    rw [hcard, Nat.cast_one, Real.log_one]
    have hlog_nn : 0 ≤ Real.log (1 + M / (2 * B)) :=
      Real.log_nonneg (by linarith [div_pos hM (by positivity : (0 : ℝ) < 2 * B)])
    nlinarith
  by_cases hN0 : N = 0
  · subst hN0
    have hcard : (ballOn Q 0).card = 1 := by
      have : ballOn Q 0 = {0} := by ext y; simp [ballOn_eq_nsmul, Finset.mem_zero]
      rw [this]; simp
    rw [hcard, Nat.cast_one, Real.log_one]
    have hlog_nn : 0 ≤ Real.log (1 + M / (2 * B)) :=
      Real.log_nonneg (by linarith [div_pos hM (by positivity : (0 : ℝ) < 2 * B)])
    nlinarith
  have hQ1 : 1 ≤ Q.card := Nat.pos_of_ne_zero hQ0
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  have hstep := log_card_signedBall_le Q N hQ1 hN1
  have hqpos : (0 : ℝ) < 2 * Q.card := by positivity
  have hB2pos : (0 : ℝ) < 2 * B := by positivity
  -- Use concavity / monotonicity of `x ↦ x * (1 + log (1 + M / x))` on `0 < x`:
  -- its derivative is `log (1 + M / x) + 1 / (1 + M / x) ≥ log (1 + M / x) > 0`.
  -- Even simpler: `log(1 + M / x) ≤ log(1 + M / y) + log(y / x)` when `0 < x ≤ y`,
  -- `x * (1 + log (1 + M / x)) ≤ y * (1 + log (1 + M / y))` holds for `0 < x ≤ y`
  -- because `1 + M / x ≤ (y / x) * (1 + M / y)` and `x * log(y / x) ≤ y - x`.
  have hmono : ∀ {x y : ℝ}, 0 < x → x ≤ y →
      x * (1 + Real.log (1 + M / x)) ≤ y * (1 + Real.log (1 + M / y)) := by
    intro x y hx hxy
    have hy : 0 < y := hx.trans_le hxy
    have hrat : 1 + M / x ≤ (y / x) * (1 + M / y) := by
      have : (y / x) * (1 + M / y) = y / x + M / x := by field_simp
      rw [this]
      have : 1 ≤ y / x := (one_le_div hx).mpr hxy
      linarith
    have hlog1 : Real.log (1 + M / x) ≤ Real.log (y / x) + Real.log (1 + M / y) := by
      have hlogM_le : Real.log (1 + M / x) ≤ Real.log ((y / x) * (1 + M / y)) :=
        Real.log_le_log (by positivity) hrat
      rwa [Real.log_mul (div_pos hy hx).ne' (by positivity)] at hlogM_le
    have hlog_yx : x * Real.log (y / x) ≤ y - x := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hy hx)
      have hmul := mul_le_mul_of_nonneg_left hle hx.le
      have : x * (y / x - 1) = y - x := by field_simp
      linarith
    have hlog_y_nn : 0 ≤ Real.log (1 + M / y) := Real.log_nonneg (by linarith [div_pos hM hy])
    nlinarith [mul_le_mul_of_nonneg_left hlog1 hx.le]
  calc Real.log (ballOn Q N).card
      ≤ (2 * Q.card : ℝ) * (1 + Real.log (1 + (N : ℝ) / (2 * Q.card))) := hstep
    _ ≤ (2 * Q.card : ℝ) * (1 + Real.log (1 + M / (2 * Q.card))) := by
        gcongr
    _ ≤ (2 * B) * (1 + Real.log (1 + M / (2 * B))) := hmono hqpos (by linarith)

end Volume

/-! ### Maximal `2 • D`-separated net with exact `2x` shrink inequality -/

section SeparatedNet

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Given a symmetric neighborhood `D` containing `0`, a finite set `S`, and any `2 • D`-separated
seed `U₀ ⊆ S` (for example `∅` or `{0}`), there exists a maximal `2 • D`-separated subset
`U ⊆ S` extending `U₀` such that:
1. every `x ∈ S` lies within `2 • D` of some `u ∈ U`, and
2. the set `P` of elements of `S` having a distinct partner in `S` within `D` satisfies
   `P.card ≤ 2 * (S \ U).card`. -/
theorem exists_separated_net_shrink
    (S D U₀ : Finset G) (hD0 : 0 ∈ D) (hDsym : -D = D)
    (hU₀_sub : U₀ ⊆ S)
    (hU₀_sep : ∀ a ∈ U₀, ∀ b ∈ U₀, a - b ∈ 2 • D → a = b) :
    ∃ U ⊆ S,
      U₀ ⊆ U ∧
      (∀ a ∈ U, ∀ b ∈ U, a - b ∈ 2 • D → a = b) ∧
      (∀ x ∈ S, ∃ u ∈ U, x - u ∈ 2 • D) ∧
      (S.filter fun x => ∃ y ∈ S, y ≠ x ∧ x - y ∈ D).card ≤ 2 * (S \ U).card := by
  classical
  let families := S.powerset.filter fun U =>
    U₀ ⊆ U ∧ ∀ a ∈ U, ∀ b ∈ U, a - b ∈ 2 • D → a = b
  have hU₀_mem : U₀ ∈ families := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hU₀_sub, Subset.rfl, hU₀_sep⟩
  obtain ⟨U, hU_mem, hU_max⟩ := families.exists_max_image Finset.card ⟨U₀, hU₀_mem⟩
  obtain ⟨hU_pow, hU₀_le, hU_sep⟩ := Finset.mem_filter.mp hU_mem
  have hU_sub : U ⊆ S := Finset.mem_powerset.mp hU_pow
  have h2D_sym : -((2 : ℕ) • D) = (2 : ℕ) • D := by
    ext z
    simp only [two_nsmul, Finset.mem_neg, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      have ha' : -a ∈ D := by rw [← hDsym]; exact Finset.neg_mem_neg ha
      have hb' : -b ∈ D := by rw [← hDsym]; exact Finset.neg_mem_neg hb
      exact ⟨-a, ha', -b, hb', by abel⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      have ha' : -a ∈ D := by rw [← hDsym]; exact Finset.neg_mem_neg ha
      have hb' : -b ∈ D := by rw [← hDsym]; exact Finset.neg_mem_neg hb
      exact ⟨-a + -b, ⟨-a, ha', -b, hb', rfl⟩, by abel⟩
  have h2D_0 : (0 : G) ∈ 2 • D := by
    rw [two_nsmul]; simpa using Finset.add_mem_add hD0 hD0
  have hcover : ∀ x ∈ S, ∃ u ∈ U, x - u ∈ 2 • D := by
    intro x hx
    by_contra hno
    push Not at hno
    have hxU : x ∉ U := fun h => hno x h (by simpa using h2D_0)
    have hins : insert x U ∈ families := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hU_sub),
        hU₀_le.trans (Finset.subset_insert x U), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · exact (hno b hb' hab).elim
      · have hneg : b - a ∈ 2 • D := by
          rw [← h2D_sym]
          simpa [neg_sub] using Finset.neg_mem_neg hab
        exact (hno a ha' hneg).elim
      · exact hU_sep a ha' b hb' hab
    have hle := hU_max (insert x U) hins
    rw [Finset.card_insert_of_notMem hxU] at hle
    omega
  let P := S.filter fun x => ∃ y ∈ S, y ≠ x ∧ x - y ∈ D
  have hP_sub : P ⊆ S := Finset.filter_subset _ _
  have hD_sub_2D : D ⊆ 2 • D := by
    intro z hz
    rw [two_nsmul]
    simpa using Finset.add_mem_add hz hD0
  have hPU_le : (P ∩ U).card ≤ (S \ U).card := by
    have hex : ∀ x : ↥(P ∩ U), ∃ y ∈ S \ U, x.val - y ∈ D := by
      intro x
      obtain ⟨hxP, hxU⟩ := Finset.mem_inter.mp x.prop
      obtain ⟨y, hyS, hyx, hxy⟩ := (Finset.mem_filter.mp hxP).2
      have hyU : y ∉ U := fun hyU => hyx (hU_sep x.val hxU y hyU (hD_sub_2D hxy)).symm
      exact ⟨y, Finset.mem_sdiff.mpr ⟨hyS, hyU⟩, hxy⟩
    choose g hg_mem hg_diff using hex
    have hginj : Function.Injective g := by
      intro x₁ x₂ heq
      have hdiff : x₁.val - x₂.val ∈ 2 • D := by
        have hleft := hg_diff x₁
        have hD_mem : g x₁ - x₂.val ∈ D := by
          rw [heq, ← hDsym]
          simpa [neg_sub] using Finset.neg_mem_neg (hg_diff x₂)
        rw [two_nsmul, show x₁.val - x₂.val = (x₁.val - g x₁) + (g x₁ - x₂.val) by abel]
        exact Finset.add_mem_add hleft hD_mem
      exact Subtype.ext (hU_sep x₁.val (Finset.mem_inter.mp x₁.prop).2
        x₂.val (Finset.mem_inter.mp x₂.prop).2 hdiff)
    have himg : Finset.univ.image g ⊆ S \ U := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact hg_mem x
    calc (P ∩ U).card = Fintype.card ↥(P ∩ U) := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj]; simp
      _ ≤ (S \ U).card := Finset.card_le_card himg
  have hPsU_le : (P \ U).card ≤ (S \ U).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hP_sub Subset.rfl)
  have hP_card : P.card ≤ 2 * (S \ U).card := by
    have hsplit := Finset.card_sdiff_add_card_inter P U
    omega
  exact ⟨U, hU_sub, hU₀_le, hU_sep, hcover, hP_card⟩

end SeparatedNet

/-! ### Division by small scalars below `(Nat.card G).minFac` -/

section DividedMarks

variable {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]

omit [DecidableEq G] in
/-- Multiplication by `j` with `1 ≤ j < (Nat.card G).minFac` is injective on `G`. -/
lemma nsmul_injective_of_lt_minFac {j : ℕ} (hj1 : 1 ≤ j) (hjp : j < (Nat.card G).minFac) :
    Function.Injective (fun x : G => j • x) := by
  intro x y hxy
  have hdiff : j • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hxy
  by_contra hne
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hfin : IsOfFinAddOrder (x - y) := isOfFinAddOrder_of_finite (x - y)
  have hord_pos : 0 < addOrderOf (x - y) := addOrderOf_pos_iff.mpr hfin
  have hord_ne1 : addOrderOf (x - y) ≠ 1 := by
    intro hleft
    apply hsub_ne
    rw [← one_nsmul (x - y), ← hleft]
    exact addOrderOf_nsmul_eq_zero (x - y)
  have hdvd_j : addOrderOf (x - y) ∣ j := addOrderOf_dvd_of_nsmul_eq_zero hdiff
  have hle_j : addOrderOf (x - y) ≤ j := Nat.le_of_dvd (by omega) hdvd_j
  have hmin : (Nat.card G).minFac ≤ addOrderOf (x - y) :=
    Nat.minFac_le_of_dvd (by omega) (addOrderOf_dvd_natCard (x - y))
  omega

/-- For `1 ≤ j < (Nat.card G).minFac`, multiplication by `j` is an additive automorphism of
`G`. -/
noncomputable def nsmulAddEquiv {j : ℕ} (hj1 : 1 ≤ j) (hjp : j < (Nat.card G).minFac) :
    G ≃+ G :=
  AddEquiv.ofBijective (nsmulAddMonoidHom j)
    (Finite.injective_iff_bijective.mp (nsmul_injective_of_lt_minFac hj1 hjp))

/-- The set of divided marks `⋃_{1 ≤ j ≤ k} j⁻¹ P` for `k < (Nat.card G).minFac`. -/
noncomputable def divMarks (P : Finset G) {k : ℕ} (hk : k < (Nat.card G).minFac) : Finset G :=
  (Finset.Icc 1 k).attach.biUnion fun j =>
    P.image (nsmulAddEquiv (Finset.mem_Icc.mp j.prop).1
      ((Finset.mem_Icc.mp j.prop).2.trans_lt hk)).symm

lemma card_divMarks_le (P : Finset G) {k : ℕ} (hk : k < (Nat.card G).minFac) :
    (divMarks P hk).card ≤ k * P.card := by
  unfold divMarks
  calc ((Finset.Icc 1 k).attach.biUnion _).card
      ≤ (Finset.Icc 1 k).attach.card * P.card :=
        Finset.card_biUnion_le_card_mul _ _ P.card fun _ _ => Finset.card_image_le
    _ = k * P.card := by simp

lemma subset_divMarks (P : Finset G) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < (Nat.card G).minFac) :
    P ⊆ divMarks P hk := by
  intro x hx
  unfold divMarks
  refine Finset.mem_biUnion.mpr ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl,
    hk1⟩⟩, Finset.mem_attach _ _, ?_⟩
  refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
  apply (nsmulAddEquiv le_rfl (hk1.trans_lt hk)).injective
  simp [nsmulAddEquiv]

/-- If `1 ≤ j ≤ k < (Nat.card G).minFac` and `j • x ∈ ballOn P r`, then `x ∈
  ballOn (divMarks P
hk) r`. -/
lemma mem_signedBall_divMarks {P : Finset G} {k j r : ℕ} (hk : k < (Nat.card G).minFac)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) {x : G} (hx : j • x ∈ ballOn P r) :
    x ∈ ballOn (divMarks P hk) r := by
  let e := (nsmulAddEquiv hj1 (hjk.trans_lt hk)).symm
  have hex : e (j • x) = x := (nsmulAddEquiv hj1 (hjk.trans_lt hk)).symm_apply_apply x
  have hmap_gen : ∀ a ∈ ({0} ∪ P ∪ -P),
    e a ∈ ({0} ∪ divMarks P hk ∪ -divMarks P hk) := by
    intro a ha
    have hmem_div : ∀ b ∈ P, e b ∈ divMarks P hk := by
      intro b hb
      unfold divMarks
      exact Finset.mem_biUnion.mpr ⟨⟨j, Finset.mem_Icc.mpr ⟨hj1,
        hjk⟩⟩, Finset.mem_attach _ _,
        Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_neg] at ha ⊢
    rcases ha with (rfl | ha) | ha
    · exact Or.inl (Or.inl (map_zero e))
    · exact Or.inl (Or.inr (hmem_div a ha))
    · right
      obtain ⟨y, hy, rfl⟩ := ha
      exact ⟨e y, hmem_div y hy, (map_neg e y).symm⟩
  rw [ballOn_eq_nsmul] at hx ⊢
  obtain ⟨u, hu, hsum⟩ := exists_tuple_of_mem_nsmul hx
  have hx_eq : x = ∑ i : Fin r, e (u i) := by
    rw [← map_sum, hsum, hex]
  rw [hx_eq]
  exact sum_mem_nsmul_of_mem fun i => hmap_gen (u i) (hu i)

end DividedMarks

end TripleSums
