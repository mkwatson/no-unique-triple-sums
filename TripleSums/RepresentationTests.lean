/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Rules

/-!
We test for a change of representation and bound the number of inputs near a fixed multiple.
(Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Filter Finset Real
open scoped Pointwise

/-! ### global `4 D_*`-packing loop -/

section

variable {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]

/-- Radius multiplier for one packing round at depth `h` and `R_max = 9`. -/
def packingRadiusFactor (h : ℕ) : ℕ := 1 + 80000 * 90 ^ h * 2 ^ 29

end

/-! ### Rules for `I` and the `B_*` test on `Y ⊆ I` -/

section RulesAndTrichotomy

variable {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]

omit [AddCommGroup H] [Finite H] [DecidableEq H] in
/-- If `s₁ + s₂ = t₁ + t₂` as multisets, `s₁.card = 3`, `s₂.card = 3`,
  `t₁.card = 3`, `t₂.card
= 3`, and every element of `s₁` lies in `W` while no element of `t₂` lies in `W`, then `s₂ =
t₂` and `s₁ = t₁`. -/
lemma multiset_split_eq {W : Finset H} {s₁ s₂ t₁ t₂ : Multiset H}
    (heq : s₁ + s₂ = t₁ + t₂) (hs₂ : s₂.card = 3) (ht₂ : t₂.card = 3)
    (hs₁W : ∀ x ∈ s₁, x ∈ W) (ht₂nW : ∀ x ∈ t₂, x ∉ W) :
    s₂ = t₂ ∧ s₁ = t₁ := by
  classical
  have hle : t₂ ≤ s₂ := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ t₂
    · have hs₁_eq : (s₁ + s₂).count x = (t₁ + t₂).count x :=
        congrArg (Multiset.count x) heq
      rw [Multiset.count_add, Multiset.count_add] at hs₁_eq
      have hs₁_eq' : s₁.count x = 0 :=
        Multiset.count_eq_zero.mpr fun h => ht₂nW x hx (hs₁W x h)
      omega
    · rw [Multiset.count_eq_zero.mpr hx]
      exact Nat.zero_le _
  have hs₂_eq : s₂ = t₂ := (Multiset.eq_of_le_of_card_le hle (by omega)).symm
  rw [hs₂_eq] at heq
  exact ⟨hs₂_eq, add_right_cancel heq⟩

/-- Under the cover `A ⊆ W + V + ballOn E rE` with `I ∩ W = ∅`, `B_* ⊆
  W ∩ V_iso`, and every
`(y, l) ∈ B_* × I` occupied, every vertex `l ∈ I` (looped or unlooped) admits a
length-preserving changed `3 l`-rule in `V` with error in `ballOn B.P₁₃ B.r₁₃`. -/
private lemma ternary_rule_of_occupied_rectangle
    {A W V E V_iso B_star I : Finset H} {rE d₂ R_star s : ℕ}
    (hs : 1 ≤ s) (hunif : Uniform A 3 2)
    (h0V : 0 ∈ V) (hWV : W ⊆ V) (hV_iso : V_iso ⊆ V) (h0_not_iso : 0 ∉ V_iso)
    (hBW : B_star ⊆ W) (hB_iso : B_star ⊆ V_iso) (hI_iso : I ⊆ V_iso) (hdisj : Disjoint I W)
    (hcov : ∀ x ∈ A, ∃ w ∈ W, ∃ v ∈ V, x - (w + v) ∈ ballOn E rE)
    (hBI : ∀ y ∈ B_star, ∀ l ∈ I, ∃ x ∈ A, (y + l) - x ∈ ballOn E rE)
    (hEdom : 2 * Real.log ((ballOn E (20 * s * rE)).card : ℝ) <
      ((20 * s : ℕ) : ℝ) * Real.log (3 / 2 : ℝ))
    (hEP : Real.log ((ballOn E (3 * (20 * s) * rE)).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ))
    (B : MatchingBalls V E rE d₂)
    (hiso : ∀ x ∈ V_iso, ∀ y ∈ V, y ≠ x → x - y ∉ ballOn B.P₃ (2 * R_star))
    (hR : B.r₁₃ ≤ R_star)
    (hBbig : 7 * (14 * d₂ ^ 7 + 1) ^ 6 < B_star.card)
    {l : H} (hl : l ∈ I) :
    ∃ m : Multiset H, m.card = 3 ∧ (∀ z ∈ m, z ∈ V) ∧ m ≠ Multiset.replicate 3 l ∧
      3 • l - m.sum ∈ ballOn B.P₁₃ B.r₁₃ := by
  have hd₂_lt : 5 * (10 * d₂ ^ 5 + 1) ^ 4 < B_star.card := by
    have ha : 10 * d₂ ^ 5 + 1 ≤ 14 * d₂ ^ 7 + 1 := by
      have : d₂ ^ 5 ≤ d₂ ^ 7 := by
        cases d₂
        · simp
        · exact Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hb : (10 * d₂ ^ 5 + 1) ^ 4 ≤ (14 * d₂ ^ 7 + 1) ^ 6 :=
      (Nat.pow_le_pow_left ha 4).trans (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  have hd₂_lt' : 0 + 6 * (12 * d₂ ^ 6 + 1) ^ 5 < B_star.card := by
    have ha : 12 * d₂ ^ 6 + 1 ≤ 14 * d₂ ^ 7 + 1 := by
      have : d₂ ^ 6 ≤ d₂ ^ 7 := by
        cases d₂
        · simp
        · exact Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hb : (12 * d₂ ^ 6 + 1) ^ 5 ≤ (14 * d₂ ^ 7 + 1) ^ 6 :=
      (Nat.pow_le_pow_left ha 5).trans (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  have hd₂_lt'' : 2 * 0 + (14 * d₂ ^ 7 + 1) ^ 6 < B_star.card := by omega
  have h3l : 3 • l ∈ 3 • V := Finset.nsmul_mem_nsmul (hV_iso (hI_iso hl))
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, _, _, _, hpeel⟩ :=
    exists_good_triple B h0V hV_iso hB_iso hB_iso hB_iso hiso hR
      (fun _ _ => False) (fun _ _ => by simp) hd₂_lt hd₂_lt' hd₂_lt'' (3 • l) h3l
  let t : Fin 3 → H := ![y₁ + l, y₂ + l, y₃ + l]
  have htWV : ∀ i : Fin 3, t i ∈ W + V := by
    intro i; fin_cases i
    · exact Finset.add_mem_add (hBW hy₁) (hV_iso (hI_iso hl))
    · exact Finset.add_mem_add (hBW hy₂) (hV_iso (hI_iso hl))
    · exact Finset.add_mem_add (hBW hy₃) (hV_iso (hI_iso hl))
  have htocc : ∀ i : Fin 3, ∃ x ∈ A, x - t i ∈ ballOn E rE := by
    intro i; fin_cases i
    · obtain ⟨x, hxA, hxE⟩ := hBI y₁ hy₁ l hl; exact ⟨x, hxA, ballOn_sub_symm hxE⟩
    · obtain ⟨x, hxA, hxE⟩ := hBI y₂ hy₂ l hl; exact ⟨x, hxA, ballOn_sub_symm hxE⟩
    · obtain ⟨x, hxA, hxE⟩ := hBI y₃ hy₃ l hl; exact ⟨x, hxA, ballOn_sub_symm hxE⟩
  obtain ⟨a, b, hab, hbag_ne, herr⟩ :=
    triple_pair_exchange hs hunif hcov hEdom hEP t htWV htocc
  let sA : Multiset H := a 0 ::ₘ a 1 ::ₘ a 2 ::ₘ 0
  let sB : Multiset H := b 0 ::ₘ b 1 ::ₘ b 2 ::ₘ 0
  let s_out : Multiset H := sA + sB
  have hs_card : s_out.card = 6 := by simp [s_out, sA, sB]
  have hs_sub : ∀ z ∈ s_out, z ∈ V := by
    intro z hz
    simp only [s_out, sA, sB, Multiset.mem_add, Multiset.mem_cons, Multiset.notMem_zero,
      or_false] at hz
    rcases hz with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact hWV (hab 0).1
    · exact hWV (hab 1).1
    · exact hWV (hab 2).1
    · exact (hab 0).2
    · exact (hab 1).2
    · exact (hab 2).2
  have hs_err : 3 • l + y₁ + y₂ + y₃ - s_out.sum ∈ ballOn E (10 * rE) := by
    have hsum_t : ∑ i : Fin 3, t i = 3 • l + y₁ + y₂ + y₃ := by
      rw [Fin.sum_univ_three]; dsimp only [t]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have : (3 : ℕ) • l = l + l + l := by
        simp only [show (3 : ℕ) = 1 + 1 + 1 by rfl, add_nsmul, one_nsmul]
      rw [this]; abel
    have hsum_ab : ∑ i : Fin 3, (a i + b i) = s_out.sum := by
      rw [Fin.sum_univ_three]
      simp only [s_out, sA, sB, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero, add_zero]
      abel
    rw [hsum_t, hsum_ab] at herr
    exact ballOn_mono Subset.rfl (by omega) herr
  obtain ⟨s₃, d₁, d₂', d₃, m₁, m₂, m₃, hs_eq, hs₃_err, hd₁, hd₂', hd₃⟩ :=
    hpeel s_out hs_card hs_sub hs_err
  have hs₃_sub : ∀ z ∈ s₃, z ∈ V := fun z hz =>
    hs_sub z (by rw [hs_eq]; simp [hz])
  by_cases hle2 : s₃.card ≤ 2
  · let m : Multiset H := s₃ + Multiset.replicate (3 - s₃.card) 0
    refine ⟨m, by simp [m]; omega, ?_, ?_, by simpa [m] using hs₃_err⟩
    · intro z hz
      rcases Multiset.mem_add.mp hz with h | h
      · exact hs₃_sub z h
      · rw [(Multiset.mem_replicate.mp h).2]; exact h0V
    · intro heq
      have h0m : (0 : H) ∈ m :=
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      rw [heq] at h0m
      exact h0_not_iso ((Multiset.mem_replicate.mp h0m).2 ▸ hI_iso hl)
  · -- `s₃.card ≥ 3`, forcing `m₁ = m₂ = m₃ = true` and `s₃.card = 3`.
    have hm1 : m₁ = true := by
      cases m₁
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd₁
        have hc := congrArg Multiset.card hs_eq
        simp only [Multiset.card_add, hs_card] at hc
        have h2c : 1 ≤ d₂'.card := by
          cases m₂
          · simp only [Bool.false_eq_true, ↓reduceIte] at hd₂'; omega
          · simp only [↓reduceIte] at hd₂'; rw [hd₂']; simp
        have h3c : 1 ≤ d₃.card := by
          cases m₃
          · simp only [Bool.false_eq_true, ↓reduceIte] at hd₃; omega
          · simp only [↓reduceIte] at hd₃; rw [hd₃]; simp
        omega
      · rfl
    have hm2 : m₂ = true := by
      cases m₂
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd₂'
        have hc := congrArg Multiset.card hs_eq
        simp only [Multiset.card_add, hs_card] at hc
        have h1c : 1 ≤ d₁.card := by
          cases m₁
          · simp only [Bool.false_eq_true, ↓reduceIte] at hd₁; omega
          · simp only [↓reduceIte] at hd₁; rw [hd₁]; simp
        have h3c : 1 ≤ d₃.card := by
          cases m₃
          · simp only [Bool.false_eq_true, ↓reduceIte] at hd₃; omega
          · simp only [↓reduceIte] at hd₃; rw [hd₃]; simp
        omega
      · rfl
    have hm3 : m₃ = true := by
      cases m₃
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd₃
        have hc := congrArg Multiset.card hs_eq
        simp only [Multiset.card_add, hs_card] at hc
        have h1c : 1 ≤ d₁.card := by
          cases m₁
          · simp only [Bool.false_eq_true, ↓reduceIte] at hd₁; omega
          · simp only [↓reduceIte] at hd₁; rw [hd₁]; simp
        have h2c : 1 ≤ d₂'.card := by
          cases m₂
          · simp only [Bool.false_eq_true, ↓reduceIte] at hd₂'; omega
          · simp only [↓reduceIte] at hd₂'; rw [hd₂']; simp
        omega
      · rfl
    subst hm1 hm2 hm3
    simp only [↓reduceIte] at hd₁ hd₂' hd₃
    subst hd₁ hd₂' hd₃
    have hs₃_card : s₃.card = 3 := by
      have hc := congrArg Multiset.card hs_eq
      simp only [Multiset.card_add, Multiset.card_singleton, hs_card] at hc
      omega
    refine ⟨s₃, hs₃_card, hs₃_sub, ?_, hs₃_err⟩
    intro hrep
    rw [hrep] at hs_eq
    have hs_eq' : sA + sB = (y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0) + Multiset.replicate 3 l := by
      change s_out = _
      rw [hs_eq, add_assoc, add_assoc, add_comm (Multiset.replicate 3 l)]
      congr 1
    have hsplit := multiset_split_eq hs_eq' (by simp [sB]) (by simp)
      (fun x hx => by
        simp only [sA, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact (hab 0).1
        · exact (hab 1).1
        · exact (hab 2).1)
      (fun x hx => by
        rw [(Multiset.mem_replicate.mp hx).2]
        exact Finset.disjoint_left.mp hdisj hl)
    have hb_eq : b 0 = l ∧ b 1 = l ∧ b 2 = l := by
      have hsub : ∀ z ∈ sB, z = l := fun z hz => by
        rw [hsplit.1] at hz; exact (Multiset.mem_replicate.mp hz).2
      exact ⟨hsub (b 0) (by simp [sB]), hsub (b 1) (by simp [sB]), hsub (b 2) (by simp [sB])⟩
    have hmap := congrArg (Multiset.map (· + l)) hsplit.2
    apply hbag_ne
    have hlhs : (↑(List.ofFn fun i : Fin 3 => a i + b i) : Multiset H) =
        sA.map (· + l) := by
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        hb_eq.1, hb_eq.2.1, hb_eq.2.2, sA, Multiset.map_cons, Multiset.map_zero]
      rfl
    have hrhs : (↑(List.ofFn t) : Multiset H) =
      (y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0).map (· + l) := by
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Multiset.map_cons, Multiset.map_zero]
      rfl
    rw [hlhs, hrhs]
    exact hmap

/-- Injecting `S ⊆ B_*` into `I` via `q • w - l_w ∈ ballOn B.P₁₃ B.r₁₃` (`q ∈
  {2, 3}`) using
divided-mark separation (`2 * R_star`-isolation in `divMarks B.P₃ h9P`). -/
private lemma card_le_of_near_multiples
    {V E V_iso B_star I S : Finset H} {rE d₂ h R_star q_mul : ℕ}
    (B : MatchingBalls V E rE d₂)
    (h9P : 9 ^ h < (Nat.card H).minFac) (hh : 1 ≤ h)
    (hq1 : 1 ≤ q_mul) (hq9 : q_mul ≤ 9)
    (hSB : S ⊆ B_star) (hB_iso : B_star ⊆ V_iso) (hV_iso : V_iso ⊆ V)
    (hiso : ∀ x ∈ V_iso, ∀ y ∈ V, y ≠ x →
      x - y ∉ ballOn (divMarks B.P₃ h9P) (2 * R_star))
    (hR : B.r₁₃ ≤ R_star)
    (hnear : ∀ w ∈ S, ∃ l ∈ I, q_mul • w - l ∈ ballOn B.P₁₃ B.r₁₃) :
    S.card ≤ I.card := by
  have hP13_3 : B.P₁₃ ⊆ B.P₃ := B.sub_13.trans (B.sub_2a.trans B.sub_2b)
  have hq9h : q_mul ≤ 9 ^ h := hq9.trans (Nat.le_self_pow (by omega) 9)
  choose! f hfI hfE using hnear
  have hinj : Set.InjOn f S := by
    intro w₁ hw₁ w₂ hw₂ heq
    by_contra hne
    have hfESpec := hfE w₁ hw₁
    have hfESpec' := hfE w₂ hw₂
    rw [heq] at hfESpec
    have hsub := sub_mem_ballOn hfESpec hfESpec'
    rw [show q_mul • w₁ - f w₂ - (q_mul • w₂ - f w₂) = q_mul • (w₁ - w₂) by
      rw [smul_sub]; abel, ← two_mul] at hsub
    have hsub3 : q_mul • (w₁ - w₂) ∈ ballOn B.P₃ (2 * R_star) :=
      ballOn_mono hP13_3 (by omega) hsub
    have hdiv := mem_signedBall_divMarks h9P hq1 hq9h hsub3
    exact hiso w₁ (hB_iso (hSB hw₁)) w₂ (hV_iso (hB_iso (hSB hw₂))) (Ne.symm hne) hdiv
  have himg : S.image f ⊆ I := by
    intro l hl
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
    exact hfI w hw
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ I.card := Finset.card_le_card himg

end RulesAndTrichotomy

end TripleSums
