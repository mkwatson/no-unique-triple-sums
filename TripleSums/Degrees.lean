/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Absorption
public import TripleSums.TableContraction
public import TripleSums.Orbit
public import TripleSums.MixedDigits
public import TripleSums.Exit

/-!
We bound the volume of the error set and estimate the degree sum of the graph of unique pairs.
(Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section

/-! ### Unconditional `s → ∞` growth for `Uniform A 3 2` -/

/-- Elementary stars-and-bars bound: `(k • A).card ≤ 2 ^ (A.card +
  k)` for every finite `A ⊆ G`
and every `k : ℕ`. -/
theorem card_nsmul_le_two_pow {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (k : ℕ) : (k • A).card ≤ 2 ^ (A.card + k) := by
  induction hn : A.card + k using Nat.strong_induction_on generalizing A k with
  | h n ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · cases k with
      | zero =>
        simp only [zero_nsmul]
        exact Nat.one_le_pow _ 2 (by decide)
      | succ k => simp [succ_nsmul]
    · cases k with
      | zero =>
        simp only [zero_nsmul]
        exact Nat.one_le_pow _ 2 (by decide)
      | succ k =>
        let A' := A.erase a
        have hA'c : A'.card + 1 = A.card := card_erase_add_one ha
        have hsub : (k + 1) • A ⊆ (k + 1) • A' ∪ (k • A).image (fun u => a + u) := by
          intro x hx
          obtain ⟨v, hvc, hvm, hvsum⟩ := exists_multiset_of_mem_nsmul hx
          by_cases hav : a ∈ v
          · refine mem_union_right _ (mem_image.mpr ⟨(v.erase a).sum, ?_, ?_⟩)
            · apply multiset_sum_mem_nsmul
              · rw [Multiset.card_erase_of_mem hav, hvc, Nat.pred_eq_sub_one]; omega
              · intro z hz; exact hvm z (Multiset.mem_of_mem_erase hz)
            · rw [← Multiset.sum_cons, Multiset.cons_erase hav, hvsum]
          · refine mem_union_left _ (hvsum ▸ multiset_sum_mem_nsmul hvc fun z hz => ?_)
            exact mem_erase.mpr ⟨fun hza => hav (hza ▸ hz), hvm z hz⟩
        have hcardk_le : ((k + 1) • A').card ≤ 2 ^ (A'.card + (k + 1)) :=
          ih (A'.card + (k + 1)) (by omega) A' (k + 1) rfl
        have hcardk_le' : (k • A).card ≤ 2 ^ (A.card + k) :=
          ih (A.card + k) (by omega) A k rfl
        calc
          ((k + 1) • A).card
              ≤ ((k + 1) • A').card + ((k • A).image fun u => a + u).card :=
            (card_le_card hsub).trans (card_union_le _ _)
          _ ≤ ((k + 1) • A').card + (k • A).card := Nat.add_le_add_left card_image_le _
          _ ≤ 2 ^ (A'.card + (k + 1)) + 2 ^ (A.card + k) := Nat.add_le_add hcardk_le hcardk_le'
          _ = 2 ^ (A.card + k) + 2 ^ (A.card + k) := by
            rw [show A'.card + (k + 1) = A.card + k by omega]
          _ = 2 ^ (A.card + (k + 1)) := by
            rw [show A.card + (k + 1) = (A.card + k) + 1 by omega, pow_succ']; ring
          _ = 2 ^ n := by rw [hn]

/-- Elementary bound `4 * n + 21 < 2 ^ (n + 10)` for every `n : ℕ`. -/
private lemma linear_lt_two_pow_add_ten (n : ℕ) : 4 * n + 21 < 2 ^ (n + 10) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 10 = (n + 10) + 1 by omega, pow_succ']
    omega

/-- Unconditional cardinality growth for `Uniform A 3 2`: For every nonempty `A ⊆ G` satisfying
`Uniform A 3 2` in a finite abelian group `G`, `(Nat.card G).minFac ≤ 2 ^ (7 * A.card + 30)`
(so `A.card → ∞` as `(Nat.card G).minFac → ∞`). -/
theorem minFac_le_two_pow_of_uniform_three {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    {A : Finset G} (hA : A.Nonempty) (hU : Uniform A 3 2) :
    (Nat.card G).minFac ≤ 2 ^ (7 * A.card + 30) := by
  let k := 2 * A.card + 10
  have hk : 0 < k := by dsimp [k]; omega
  have hsmall : (2 * k + 1) * (k • A).card < 4 ^ k := by
    have hleft := card_nsmul_le_two_pow A k
    have hk_lt : 2 * k + 1 < 2 ^ (A.card + 10) := by
      dsimp [k]; simpa [show 2 * (2 * A.card + 10) + 1 = 4 * A.card + 21 by ring] using
        linear_lt_two_pow_add_ten A.card
    have hcardk_lt : (2 * k + 1) * (k • A).card < 2 ^ (A.card + 10) * 2 ^ (A.card + k) := by
      calc
        (2 * k + 1) * (k • A).card
            ≤ (2 * k + 1) * 2 ^ (A.card + k) := Nat.mul_le_mul_left _ hleft
        _ < 2 ^ (A.card + 10) * 2 ^ (A.card + k) :=
          Nat.mul_lt_mul_of_pos_right hk_lt (pow_pos (by decide) _)
    have hcardA_eq : 2 ^ (A.card + 10) * 2 ^ (A.card + k) = 4 ^ k := by
      rw [← pow_add, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
      congr 1; dsimp [k]; omega
    rwa [hcardA_eq] at hcardk_lt
  have hord := minFac_le_three_nsmul_of_uniform_three hA hU hk hsmall
  have h3k := card_nsmul_le_two_pow A (3 * k)
  exact hord.trans (h3k.trans_eq (by congr 1; dsimp [k]; ring))

/-! ### Maximal `2 D_*`-separated packing step -/

/-- `2 D_*`-separated packing step. Given `V ⊆ G` and a symmetric `D_star ⊆ G` (`0 ∈ D_star`),
let `paired` be the elements of `V` having a distinct partner in `V` within `D_star`. Then
there exists `V_next ⊆ insert 0 V` with `0 ∈ V_next`, `V ⊆ V_next + (2 :
  ℕ) • D_star`, `V + V ⊆
(V_next + V_next) + (4 : ℕ) • D_star`, and `2 * V_next.card + paired.card ≤
  2 * V.card + 2` (so
`|V|` drops by at least `(|paired| - 2)/2`). -/
theorem extend_two_pool_packing {G : Type*} [AddCommGroup G] [DecidableEq G]
    (V D_star : Finset G) (h0D : (0 : G) ∈ D_star) (hsymD : ∀ x ∈ D_star, -x ∈ D_star) :
    let paired := V.filter fun v => ∃ w ∈ V, w ≠ v ∧ v - w ∈ D_star
    ∃ V_next : Finset G,
      0 ∈ V_next ∧
      V_next ⊆ insert 0 V ∧
      V ⊆ V_next + (2 : ℕ) • D_star ∧
      V + V ⊆ (V_next + V_next) + (4 : ℕ) • D_star ∧
      2 * V_next.card + paired.card ≤ 2 * V.card + 2 := by
  intro paired
  let sep (S : Finset G) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    a - b ∉ (2 : ℕ) • D_star
  let valid : Finset (Finset G) := V.powerset.filter sep
  have hne : valid.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset V, by simp [sep]⟩⟩
  obtain ⟨V_pack, hVp_mem, hVp_max⟩ := exists_max_image valid Finset.card hne
  obtain ⟨hVp_pow, hVp_sep⟩ := mem_filter.mp hVp_mem
  have hVp_sub : V_pack ⊆ V := mem_powerset.mp hVp_pow
  -- Symmetry of `2 • D_star` and containment `D_star ⊆ 2 • D_star`.
  have hD_sub2 : D_star ⊆ (2 : ℕ) • D_star := by
    intro x hx; rw [two_nsmul]; simpa using add_mem_add hx h0D
  have hsym2 : ∀ x ∈ (2 : ℕ) • D_star, -x ∈ (2 : ℕ) • D_star := by
    intro x hx; rw [two_nsmul] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    rw [neg_add]; exact add_mem_add (hsymD a ha) (hsymD b hb)
  -- Maximality: every `x ∈ V` lies in `V_pack + 2 • D_star`.
  have hcov : V ⊆ V_pack + (2 : ℕ) • D_star := by
    intro x hxV
    by_cases hxP : x ∈ V_pack
    · exact mem_add.mpr ⟨x, hxP, 0, by rw [two_nsmul]; simpa using add_mem_add h0D h0D,
        add_zero x⟩
    · have hex : ∃ a ∈ V_pack, x - a ∈ (2 : ℕ) • D_star := by
        by_contra hno
        push Not at hno
        let S' := insert x V_pack
        have hS'_sep : sep S' := by
          intro a ha b hb hab
          rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
          · exact (hab rfl).elim
          · exact hno b hb'
          · intro hba; exact hno a ha' (by simpa [neg_sub] using hsym2 _ hba)
          · exact hVp_sep a ha' b hb' hab
        have hS'_mem : S' ∈ valid :=
          mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxV hVp_sub), hS'_sep⟩
        have hle := hVp_max S' hS'_mem
        rw [card_insert_of_notMem hxP] at hle
        omega
      obtain ⟨a, haP, hxa⟩ := hex
      exact mem_add.mpr ⟨a, haP, x - a, hxa, by abel⟩
  -- Key injection: `v ↦ partner(v)` injects `V_pack ∩ paired` into `V \ V_pack`.
  have hpart_ex (v : G) : ∃ w : G, v ∈ V_pack ∩ paired →
    w ∈ V \ V_pack ∧ v - w ∈ D_star := by
    by_cases hv : v ∈ V_pack ∩ paired
    · obtain ⟨hvP, hvPair⟩ := mem_inter.mp hv
      obtain ⟨_, w, hwV, hwne, hvw⟩ := mem_filter.mp hvPair
      have hwNotP : w ∉ V_pack := fun hwP => hVp_sep v hvP w hwP hwne.symm (hD_sub2 hvw)
      exact ⟨w, fun _ => ⟨mem_sdiff.mpr ⟨hwV, hwNotP⟩, hvw⟩⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose partner hpartner using hpart_ex
  have hinj : Set.InjOn partner (↑(V_pack ∩ paired) : Set G) := by
    intro v₁ hv₁ v₂ hv₂ heq
    rw [mem_coe] at hv₁ hv₂
    by_contra hne12
    have hpartnerSpec := (hpartner v₁ hv₁).2
    have hpartnerSpec' := (hpartner v₂ hv₂).2
    rw [← heq] at hpartnerSpec'
    have hdiff : v₁ - v₂ ∈ (2 : ℕ) • D_star := by
      rw [two_nsmul, show v₁ - v₂ = (v₁ - partner v₁) + -(v₂ - partner v₁) by abel]
      exact add_mem_add hpartnerSpec (hsymD _ hpartnerSpec')
    exact hVp_sep v₁ (mem_inter.mp hv₁).1 v₂ (mem_inter.mp hv₂).1 hne12 hdiff
  have hinj_card : (V_pack ∩ paired).card ≤ (V \ V_pack).card := by
    calc
      (V_pack ∩ paired).card = ((V_pack ∩ paired).image partner).card :=
        (card_image_of_injOn hinj).symm
      _ ≤ (V \ V_pack).card :=
        card_le_card (image_subset_iff.mpr fun v hv => (hpartner v hv).1)
  have hpair_le : paired.card ≤ 2 * (V \ V_pack).card := by
    have hsplit : (paired \ V_pack).card + (paired ∩ V_pack).card = paired.card :=
      card_sdiff_add_card_inter paired V_pack
    have hcard_le : (paired \ V_pack).card ≤ (V \ V_pack).card :=
      card_le_card (sdiff_subset_sdiff (filter_subset _ V) Subset.rfl)
    rw [inter_comm] at hsplit
    omega
  have hVp_diff : (V \ V_pack).card + V_pack.card = V.card := card_sdiff_add_card_eq_card hVp_sub
  let V_next := insert 0 V_pack
  have hVn_card : V_next.card ≤ V_pack.card + 1 := card_insert_le 0 V_pack
  have hcov_next : V ⊆ V_next + (2 : ℕ) • D_star :=
    hcov.trans (add_subset_add_right (subset_insert 0 V_pack))
  refine ⟨V_next, mem_insert_self 0 V_pack, insert_subset_insert 0 hVp_sub,
    hcov_next, ?_, by omega⟩
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  obtain ⟨x', hx', dx, hdx, rfl⟩ := mem_add.mp (hcov_next hx)
  obtain ⟨y', hy', dy, hdy, rfl⟩ := mem_add.mp (hcov_next hy)
  refine mem_add.mpr ⟨x' + y', add_mem_add hx' hy', dx + dy, ?_, by abel⟩
  have hadd := add_mem_add hdx hdy
  rwa [← add_nsmul] at hadd

/-! ### Stars-and-bars root-ball log bound and logarithmic mixed-radix engine -/

/-- Elementary stars-and-bars cardinality bound: `(t • insert 0 S).card ≤ (t + S.card).choose
S.card`. -/
theorem card_nsmul_insert_zero_le_choose {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (t : ℕ) : (t • insert (0 : G) S).card ≤ (t + S.card).choose S.card := by
  induction hn : t + S.card using Nat.strong_induction_on generalizing S t with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · have hk_eq : ∀ k : ℕ, k • ({0} : Finset G) = {0} := fun k => by
        induction k with
        | zero => rfl
        | succ k ihk => rw [succ_nsmul, ihk]; simp
      simp [hk_eq]
    · cases t with
      | zero => rw [← hn]; simp
      | succ t' =>
        let S' := S.erase a
        have hS'c : S'.card + 1 = S.card := card_erase_add_one ha
        have hsub : (t' + 1) • insert (0 : G) S ⊆
            (t' + 1) • insert (0 : G) S' ∪ (t' • insert (0 : G) S).image (fun u =>
              a + u) := by
          intro x hx
          obtain ⟨v, hvc, hvm, hvsum⟩ := exists_multiset_of_mem_nsmul hx
          by_cases hav : a ∈ v
          · refine mem_union_right _ (mem_image.mpr ⟨(v.erase a).sum, ?_, ?_⟩)
            · apply multiset_sum_mem_nsmul
              · rw [Multiset.card_erase_of_mem hav, hvc, Nat.pred_eq_sub_one]; omega
              · intro z hz; exact hvm z (Multiset.mem_of_mem_erase hz)
            · rw [← Multiset.sum_cons, Multiset.cons_erase hav, hvsum]
          · refine mem_union_left _ (hvsum ▸ multiset_sum_mem_nsmul hvc fun z hz => ?_)
            rcases mem_insert.mp (hvm z hz) with rfl | hzS
            · exact mem_insert_self 0 S'
            · exact mem_insert_of_mem (mem_erase.mpr ⟨fun hza => hav (hza ▸ hz), hzS⟩)
        have hcardt_le : ((t' + 1) • insert (0 : G) S').card ≤ (t' + 1 +
          S'.card).choose S'.card :=
          ih (t' + 1 + S'.card) (by omega) S' (t' + 1) rfl
        have hcardt_le' : (t' • insert (0 : G) S).card ≤ (t' + S.card).choose S.card :=
          ih (t' + S.card) (by omega) S t' rfl
        calc
          ((t' + 1) • insert (0 : G) S).card
              ≤ ((t' + 1) • insert (0 : G) S').card + ((t' • insert (0 :
                G) S).image (a + ·)).card :=
            (card_le_card hsub).trans (card_union_le _ _)
          _ ≤ ((t' + 1) • insert (0 : G) S').card + (t' • insert (0 : G) S).card :=
            Nat.add_le_add_left card_image_le _
          _ ≤ (t' + 1 + S'.card).choose S'.card + (t' + S.card).choose S.card :=
            Nat.add_le_add hcardt_le hcardt_le'
          _ = (t' + S.card).choose S'.card + (t' + S.card).choose (S'.card + 1) := by
            rw [show t' + 1 + S'.card = t' + S.card by omega, hS'c]
          _ = (t' + 1 + S.card).choose S.card := by
            rw [show t' + 1 + S.card = (t' + S.card) + 1 by omega, ← hS'c, Nat.choose_succ_succ]
          _ = n.choose S.card := by rw [← hn]

lemma choose_add_mono_right (t : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (t + k₁).choose k₁ ≤ (t + k₂).choose k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [show t + (m + 1) = (t + m) + 1 by omega, Nat.choose_succ_succ]
    omega

/-- Stars-and-bars cardinality bound for symmetric signed balls: `(signedBall t B).card ≤ (t +
2 * B.card).choose (2 * B.card)`. -/
theorem signedBall_card_le_choose {G : Type*} [AddCommGroup G] [DecidableEq G]
    (t : ℕ) (B : Finset G) : (signedBall t B).card ≤ (t + 2 * B.card).choose (2 * B.card) := by
  have hcard : (B ∪ -B).card ≤ 2 * B.card := by
    calc (B ∪ -B).card ≤ B.card + (-B).card := card_union_le B (-B)
      _ = 2 * B.card := by rw [card_neg]; ring
  exact (card_nsmul_insert_zero_le_choose (B ∪ -B) t).trans (choose_add_mono_right t hcard)

/-- Elementary entropy bound without Stirling: for `1 ≤ k`, `Real.log ((t + k).choose k) ≤ k *
(1 + Real.log (1 + t / k))`. -/
theorem log_choose_add_le (t k : ℕ) (hk : 1 ≤ k) :
    Real.log (((t + k).choose k : ℕ) : ℝ) ≤
      (k : ℝ) * (1 + Real.log (1 + (t : ℝ) / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [zero_add, Nat.choose_self, Nat.cast_one, Real.log_one, Nat.cast_zero, zero_div,
      add_zero, mul_one]
    positivity
  have ht_pos_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hbinom : ((t : ℝ) ^ t * (k : ℝ) ^ k) * ((t + k).choose k : ℝ) ≤
      ((t : ℝ) + (k : ℝ)) ^ (t + k) := by
    have hpow := add_pow (t : ℝ) (k : ℝ) (t + k)
    have hterm := single_le_sum (s := range (t + k + 1))
      (f := fun i => (t : ℝ) ^ i * (k : ℝ) ^ (t + k - i) * ((t + k).choose i : ℝ))
      (fun i _ => by positivity) (mem_range.mpr (by omega : t < t + k + 1))
    rw [show t + k - t = k by omega, Nat.choose_symm_add] at hterm
    linarith [hpow]
  have hdiv : ((t + k).choose k : ℝ) ≤
      (1 + (k : ℝ) / (t : ℝ)) ^ t * (1 + (t : ℝ) / (k : ℝ)) ^ k := by
    have hden_pos : 0 < (t : ℝ) ^ t * (k : ℝ) ^ k := by positivity
    rw [← mul_le_mul_iff_right₀ hden_pos]
    have hleft : (1 + (k : ℝ) / (t : ℝ)) ^ t * (1 + (t : ℝ) / (k : ℝ)) ^ k *
        ((t : ℝ) ^ t * (k : ℝ) ^ k) = ((t : ℝ) + (k : ℝ)) ^ (t + k) := by
      have ha : (1 + (k : ℝ) / (t : ℝ)) * (t : ℝ) = (t : ℝ) + (k : ℝ) := by
        field_simp [ht_pos_r.ne']
      have hb : (1 + (t : ℝ) / (k : ℝ)) * (k : ℝ) = (t : ℝ) + (k : ℝ) := by
        field_simp [hk_pos.ne']; ring
      calc
        (1 + (k : ℝ) / (t : ℝ)) ^ t * (1 + (t : ℝ) / (k : ℝ)) ^ k *
            ((t : ℝ) ^ t * (k : ℝ) ^ k)
            = ((1 + (k : ℝ) / (t : ℝ)) * (t : ℝ)) ^ t *
                ((1 + (t : ℝ) / (k : ℝ)) * (k : ℝ)) ^ k := by
              rw [mul_pow, mul_pow]; ring
        _ = ((t : ℝ) + (k : ℝ)) ^ t * ((t : ℝ) + (k : ℝ)) ^ k := by rw [ha, hb]
        _ = ((t : ℝ) + (k : ℝ)) ^ (t + k) := (pow_add _ t k).symm
    linarith [hbinom, hleft]
  have hexp : (1 + (k : ℝ) / (t : ℝ)) ^ t ≤ Real.exp (k : ℝ) := by
    calc
      (1 + (k : ℝ) / (t : ℝ)) ^ t ≤ (Real.exp ((k : ℝ) / (t : ℝ))) ^ t := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Real.add_one_le_exp ((k : ℝ) / (t : ℝ))]
      _ = Real.exp ((t : ℝ) * ((k : ℝ) / (t : ℝ))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (k : ℝ) := by congr 1; field_simp [ht_pos_r.ne']
  have hcomb : ((t + k).choose k : ℝ) ≤ Real.exp (k : ℝ) * (1 + (t : ℝ) / (k : ℝ)) ^ k :=
    hdiv.trans (mul_le_mul_of_nonneg_right hexp (by positivity))
  have hpos_ch : (0 : ℝ) < ((t + k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ t + k)
  calc
    Real.log (((t + k).choose k : ℕ) : ℝ)
        ≤ Real.log (Real.exp (k : ℝ) * (1 + (t : ℝ) / (k : ℝ)) ^ k) :=
      Real.log_le_log hpos_ch hcomb
    _ = (k : ℝ) + (k : ℝ) * Real.log (1 + (t : ℝ) / (k : ℝ)) := by
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
    _ = (k : ℝ) * (1 + Real.log (1 + (t : ℝ) / (k : ℝ))) := by ring

/-- Monotonicity of `x ↦ x * (1 + log (1 + t / x))` on `(0, ∞)` for `t ≥ 0` (elementary proof
via `Real.log_le_sub_one_of_pos`, no calculus). -/
lemma entropy_mul_mono {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hab : a ≤ b) :
    a * (1 + Real.log (1 + t / a)) ≤ b * (1 + Real.log (1 + t / b)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1a : 0 < 1 + t / a := by positivity
  have h1b : 0 < 1 + t / b := by positivity
  have hlog_b_nn : 0 ≤ Real.log (1 + t / b) := Real.log_nonneg (by linarith [div_nonneg ht hb.le])
  have hratio : (1 + t / a) / (1 + t / b) = ((a + t) * b) / (a * (b + t)) := by
    field_simp [ha.ne', hb.ne']
  have hdiff_log : a * (Real.log (1 + t / a) - Real.log (1 + t / b)) ≤ b - a := by
    rw [← Real.log_div h1a.ne' h1b.ne', hratio]
    have hlog_le := Real.log_le_sub_one_of_pos (show 0 < ((a + t) * b) /
      (a * (b + t)) by positivity)
    have hsub : ((a + t) * b) / (a * (b + t)) - 1 = t * (b - a) / (a * (b + t)) := by
      have hden : a * (b + t) ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hsub] at hlog_le
    have hlog := mul_le_mul_of_nonneg_left hlog_le ha.le
    have ha_eq : a * (t * (b - a) / (a * (b + t))) = (t / (b + t)) * (b - a) := by
      have hbt : b + t ≠ 0 := by positivity
      field_simp [ha.ne', hbt]
    have hfrac_le : t / (b + t) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have ht_le : (t / (b + t)) * (b - a) ≤ 1 * (b - a) :=
      mul_le_mul_of_nonneg_right hfrac_le (by linarith)
    linarith
  have ha_le : a * Real.log (1 + t / b) ≤ b * Real.log (1 + t / b) :=
    mul_le_mul_of_nonneg_right hab hlog_b_nn
  linarith

/-- Stars-and-bars logarithmic bound for `signedBall t B` under any upper bound `2 * |B| ≤
b_hi`. -/
theorem signedBall_log_card_le_stars_bars {G : Type*} [AddCommGroup G] [DecidableEq G]
    (t : ℕ) (B : Finset G) {b_hi : ℝ} (hb_pos : 0 < b_hi) (hb_le : (2 *
      B.card : ℝ) ≤ b_hi) :
    Real.log ((signedBall t B).card : ℝ) ≤ b_hi * (1 + Real.log (1 + (t : ℝ) / b_hi)) := by
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · have hcard_eq : (signedBall t (∅ : Finset G)).card = 1 := by
      have hsub : signedBall t (∅ : Finset G) = {0} := by
        unfold signedBall
        simp only [neg_empty, union_empty]
        induction t with
        | zero => rfl
        | succ t iht => rw [succ_nsmul, iht]; simp
      rw [hsub, card_singleton]
    rw [hcard_eq, Nat.cast_one, Real.log_one]
    have hlog_nn : 0 ≤ Real.log (1 + (t : ℝ) / b_hi) :=
      Real.log_nonneg (by linarith [div_nonneg (Nat.cast_nonneg t) hb_pos.le])
    nlinarith
  · have hk1 : 1 ≤ 2 * B.card := by have := card_pos.mpr hBne; omega
    have hpos_sb : (0 : ℝ) < ((signedBall t B).card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨0, zero_mem_signedBall t B⟩
    have hleft : Real.log ((signedBall t B).card : ℝ) ≤
        Real.log (((t + 2 * B.card).choose (2 * B.card) : ℕ) : ℝ) :=
      Real.log_le_log hpos_sb (by exact_mod_cast signedBall_card_le_choose t B)
    have hlog := log_choose_add_le t (2 * B.card) hk1
    have h2B_pos : (0 : ℝ) < ((2 * B.card : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * B.card)
    have hmul := entropy_mul_mono (Nat.cast_nonneg t) h2B_pos
      (by push_cast at hb_le ⊢; exact hb_le)
    exact hleft.trans (hlog.trans (by push_cast at hlog hmul ⊢; linarith))

/-! ### Occupied-pair graph `G₁` and `Unique pairs` degree-sum bound -/

/-- Occupied-pair simple graph `G₁` on a subset `Y ⊆ V`: two distinct vertices `u, v ∈ Y` are
adjacent iff `A ∩ (u + v + E)` is nonempty. -/
def occupiedGraph {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A E Y : Finset G) : SimpleGraph ↥Y where
  Adj u v := u ≠ v ∧ (A ∩ (E.image fun e => u.1 + v.1 + e)).Nonempty
  symm := ⟨fun u v ⟨hne, a, ha⟩ => by
    refine ⟨hne.symm, a, ?_⟩
    obtain ⟨haA, haE⟩ := mem_inter.mp ha
    obtain ⟨e, heE, rfl⟩ := mem_image.mp haE
    exact mem_inter.mpr ⟨haA, mem_image.mpr ⟨e, heE, by abel⟩⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

open scoped Classical in
/-- `Unique pairs` degree-sum bound. If `Y ⊆ V` is `D_*`-isolated (`0 ∈ V`, `Y` avoids `0` and
all pairs in `Y` are separated at `2 * (2 * r + 3)` in `Cost2 E₀ Q`), and every `u ∈ Y`
satisfies `Matches 2 V E₀ P Q r m 2 u` for `E :=
  r_E • E₀ + signedBall r_E P` (`2 * r_E ≤ r`),
then `∑ u : ↥Y, (occupiedGraph A E Y).degree u ≤ 2 * A.card + Y.card * (2 * m + 1) ^ 2`. -/
theorem unique_pairs_degree_sum_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A V Y E₀ P Q : Finset G} {qMax r_E r m : ℕ}
    (h0E : (0 : G) ∈ E₀) (hsymE : ∀ x ∈ E₀, -x ∈ E₀)
    (hYV : Y ⊆ V) (hP_sub : P ⊆ Q) (h2rE : 2 * r_E ≤ r)
    (hno0 : ∀ u ∈ Y, ¬ Cost2 E₀ Q (2 * r + qMax + 1) u)
    (hsep : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ¬ Cost2 E₀ Q (2 * (2 * r + qMax + 1)) (u - v))
    (hmatch : ∀ u ∈ Y, Matches qMax V E₀ P Q r m 2 u) :
    let E := r_E • E₀ + signedBall r_E P
    ∑ u : ↥Y, (occupiedGraph A E Y).degree u ≤ 2 * A.card + Y.card * (2 * m + 1) ^ 2 := by
  intro E
  let G₁ := occupiedGraph A E Y
  choose X hXcard hXuse using hmatch
  let Bad (u : ↥Y) : Finset ↥Y :=
    univ.filter fun v : ↥Y => ∃ x ∈ X u.1 u.2, Cost2 E₀ Q (2 * r + qMax + 1) (v.1 - x)
  have hBad_le (u : ↥Y) : (Bad u).card ≤ (2 * m + 1) ^ 2 := by
    have hex_x (v : ↥Y) :
        ∃ x : G, v ∈ Bad u → x ∈ X u.1 u.2 ∧
          Cost2 E₀ Q (2 * r + qMax + 1) (v.1 - x) := by
      by_cases hv : v ∈ Bad u
      · obtain ⟨x, hxX, hcost⟩ := (mem_filter.mp hv).2
        exact ⟨x, fun _ => ⟨hxX, hcost⟩⟩
      · exact ⟨0, fun h => (hv h).elim⟩
    choose catchX hcatch using hex_x
    have hinj : Set.InjOn catchX (Bad u : Set ↥Y) := by
      intro v₁ hv₁ v₂ hv₂ he
      by_contra hne
      have hcatchSpec := (hcatch v₁ hv₁).2
      have hcatchSpec' := (hcatch v₂ hv₂).2
      rw [← he] at hcatchSpec'
      have hdiff : Cost2 E₀ Q (2 * (2 * r + qMax + 1)) (v₁.1 - v₂.1) := by
        have h := hcatchSpec.minus hsymE hcatchSpec'
        rw [show (2 * r + qMax + 1) + (2 * r + qMax + 1) = 2 * (2 * r + qMax + 1) by omega,
          show (v₁.1 - catchX v₁) - (v₂.1 - catchX v₁) = v₁.1 - v₂.1 by abel] at h
        exact h
      exact hsep v₁.1 v₁.2 v₂.1 v₂.2 (fun h => hne (Subtype.ext h)) hdiff
    calc
      (Bad u).card = ((Bad u).image catchX).card := (card_image_of_injOn hinj).symm
      _ ≤ (X u.1 u.2).card := card_le_card (image_subset_iff.mpr fun v hv => (hcatch v hv).1)
      _ ≤ (2 * m + 1) ^ 2 := hXcard u.1 u.2
  let DirGood : Finset (↥Y × ↥Y) := univ.filter fun p => G₁.Adj p.1 p.2 ∧ p.2 ∉ Bad p.1
  have hdeg_split : ∑ u : ↥Y, G₁.degree u ≤ DirGood.card + Y.card * (2 * m + 1) ^ 2 := by
    have hu_le (u : ↥Y) : G₁.degree u ≤
        (DirGood.filter fun p => p.1 = u).card + (Bad u).card := by
      rw [← G₁.card_neighborFinset_eq_degree]
      have hsub : G₁.neighborFinset u ⊆
          (DirGood.filter fun p => p.1 = u).image Prod.snd ∪ Bad u := by
        intro v hv
        by_cases hvB : v ∈ Bad u
        · exact mem_union_right _ hvB
        · refine mem_union_left _ (mem_image.mpr ⟨(u, v), mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_univ _, (G₁.mem_neighborFinset u v).mp hv,
              hvB⟩, rfl⟩, rfl⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right card_image_le _))
    have hsum := sum_le_sum (s := (univ : Finset ↥Y)) fun u _ => hu_le u
    rw [sum_add_distrib] at hsum
    have hfib : ∑ u : ↥Y, (DirGood.filter fun p => p.1 = u).card = DirGood.card :=
      (card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)).symm
    have hbad_sum : ∑ u : ↥Y, (Bad u).card ≤ Y.card * (2 * m + 1) ^ 2 := by
      calc ∑ u : ↥Y, (Bad u).card ≤ ∑ _u : ↥Y, (2 * m + 1) ^ 2 :=
        sum_le_sum fun u _ => hBad_le u
        _ = Y.card * (2 * m + 1) ^ 2 := by rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
    omega
  have hwit_ex (p : ↥Y × ↥Y) : ∃ a : G, p ∈ DirGood → a ∈ A ∧
    a - (p.1.1 + p.2.1) ∈ E := by
    by_cases hp : p ∈ DirGood
    · obtain ⟨a, ha⟩ := (mem_filter.mp hp).2.1.2
      obtain ⟨haA, haE⟩ := mem_inter.mp ha
      obtain ⟨e, heE, haeq⟩ := mem_image.mp haE
      exact ⟨a, fun _ => ⟨haA, by rw [← haeq,
        show p.1.1 + p.2.1 + e - (p.1.1 + p.2.1) = e by abel]; exact heE⟩⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose wit hwit using hwit_ex
  have hsame_pair {p₁ p₂ : ↥Y × ↥Y} (hp₁ : p₁ ∈ DirGood) (hp₂ : p₂ ∈ DirGood)
      (heq : wit p₁ = wit p₂) : p₂ = p₁ ∨ p₂ = (p₁.2, p₁.1) := by
    have hcatchSpec := (hwit p₁ hp₁).2
    have hcatchSpec' := (hwit p₂ hp₂).2
    rw [← heq] at hcatchSpec'
    have hcost : Cost2 E₀ P r (p₁.1.1 + p₁.2.1 - (p₂.1.1 ::ₘ p₂.2.1 ::ₘ 0 :
      Multiset G).sum) := by
      have hdiff : Cost2 E₀ P (r_E + r_E) ((wit p₁ - (p₂.1.1 +
        p₂.2.1)) - (wit p₁ - (p₁.1.1 + p₁.2.1))) :=
        Cost2.minus hsymE hcatchSpec' hcatchSpec
      have hup := hdiff.up h0E Subset.rfl (by omega : r_E + r_E ≤ r)
      simpa [show (wit p₁ - (p₂.1.1 + p₂.2.1)) - (wit p₁ - (p₁.1.1 + p₁.2.1)) =
          p₁.1.1 + p₁.2.1 - (p₂.1.1 + p₂.2.1) by abel] using hup
    have hm := hXuse p₁.1.1 p₁.1.2 p₁.2.1 (hYV p₁.2.2) (p₂.1.1 ::ₘ p₂.2.1 ::ₘ 0) rfl
      (fun a ha => by
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
        rcases ha with rfl | rfl
        · exact hYV p₂.1.2
        · exact hYV p₂.2.2)
      hcost
    rcases hm with ⟨x, hxX, hxc⟩ | ⟨a, ha, hac⟩ | ⟨w, hw, hwc, hwc_cost⟩
    · exfalso
      exact (mem_filter.mp hp₁).2.2 (mem_filter.mpr ⟨mem_univ _, x, hxX, hxc⟩)
    · have hstep_eq {u v : ↥Y} (hc : Cost2 E₀ Q (2 * r + qMax + 1) (u.1 - v.1)) : u = v := by
        by_contra hne
        exact hsep u.1 u.2 v.1 v.2 (fun h => hne (Subtype.ext h))
          (hc.up h0E Subset.rfl (by omega))
      have hcost_Q : Cost2 E₀ Q r (p₁.1.1 + p₁.2.1 - (p₂.1.1 + p₂.2.1)) := by
        simpa using hcost.up h0E hP_sub le_rfl
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
      rcases ha with rfl | rfl
      · have hSndEqFst : p₁.2 = p₂.1 := hstep_eq hac
        have h12_cost : Cost2 E₀ Q (2 * r + qMax + 1) (p₁.1.1 - p₂.2.1) := by
          rw [hSndEqFst] at hcost_Q
          simpa [show p₁.1.1 + p₂.1.1 - (p₂.1.1 + p₂.2.1) = p₁.1.1 -
            p₂.2.1 by abel] using
            hcost_Q.up h0E Subset.rfl (by omega : r ≤ 2 * r + qMax + 1)
        have hFstEqSnd : p₁.1 = p₂.2 := hstep_eq h12_cost
        right; exact Prod.ext hSndEqFst.symm hFstEqSnd.symm
      · have hSndEqSnd : p₁.2 = p₂.2 := hstep_eq hac
        have h11_cost : Cost2 E₀ Q (2 * r + qMax + 1) (p₁.1.1 - p₂.1.1) := by
          rw [hSndEqSnd] at hcost_Q
          simpa [show p₁.1.1 + p₂.2.1 - (p₂.1.1 + p₂.2.1) = p₁.1.1 -
            p₂.1.1 by abel] using
            hcost_Q.up h0E Subset.rfl (by omega : r ≤ 2 * r + qMax + 1)
        have hFstEqFst : p₁.1 = p₂.1 := hstep_eq h11_cost
        left; exact Prod.ext hFstEqFst.symm hSndEqSnd.symm
    · exfalso
      have hw0 : w = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [hw0, Multiset.sum_zero, sub_zero] at hwc_cost
      exact hno0 p₁.1.1 p₁.1.2 hwc_cost
  have hDirGood_le : DirGood.card ≤ 2 * A.card := by
    have hfib : DirGood.card = ∑ a ∈ A, (DirGood.filter fun p => wit p = a).card :=
      card_eq_sum_card_fiberwise fun p hp => (hwit p hp).1
    have hfib_le (a : G) : (DirGood.filter fun p => wit p = a).card ≤ 2 := by
      rcases (DirGood.filter fun p => wit p = a).eq_empty_or_nonempty with he | ⟨p₁, hp₁⟩
      · simp [he]
      have hsub : (DirGood.filter fun p => wit p = a) ⊆ {p₁, (p₁.2, p₁.1)} := by
        intro p₂ hp₂
        rcases hsame_pair (mem_filter.mp hp₁).1 (mem_filter.mp hp₂).1
          ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) with rfl | rfl
        · simp
        · simp
      exact (card_le_card hsub).trans (card_le_two)
    calc
      DirGood.card = ∑ a ∈ A, (DirGood.filter fun p => wit p = a).card := hfib
      _ ≤ ∑ _a ∈ A, 2 := sum_le_sum fun a _ => hfib_le a
      _ = 2 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]
  dsimp only [G₁] at hdeg_split
  omega

end

end TripleSums
