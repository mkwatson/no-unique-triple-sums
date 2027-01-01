/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.RepresentationTests
import all TripleSums.RepresentationTests

/-!
We test the neighbours of a letter and derive the alternatives that remain when some cross
edges are missing. (Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums
open Filter Finset Real
open scoped Pointwise
variable {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]

/-- With no occupied diagonal at a, every pair can be oriented with its first endpoint in V
minus a. This puts a alone on the second side. -/
lemma three_of_no_loop
    {A V E S : Finset H} {d R n : ℕ} (hs : 1 ≤ n) (hunif : Uniform A 3 2)
    (hV_mem : 0 ∈ V) (hS : S ⊆ V) (hn : 0 ∉ S)
    (hc : ∀ x ∈ A, ∃ u ∈ V, ∃ v ∈ V, x - (u + v) ∈ ballOn E 1)
    (he : 2 * Real.log ((ballOn E (20 * n * 1)).card : ℝ) <
      ((20 * n : ℕ) : ℝ) * Real.log (3 / 2 : ℝ))
    (hp : Real.log ((ballOn E (3 * (20 * n) * 1)).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ))
    (B : MatchingBalls V E 1 d)
    (hi : ∀ x ∈ S, ∀ y ∈ V, y ≠ x → x - y ∉ ballOn B.P₃ (2 * R))
    (hr : B.r₁₃ ≤ R) {a : H} (ha : a ∈ S)
    (hl : ¬ ∃ z ∈ A, a + a - z ∈ ballOn E 1)
    (hd : 7 * (14 * d ^ 7 + 1) ^ 6 <
      (S.filter fun y => ∃ z ∈ A, (a + y) - z ∈ ballOn E 1).card) :
    ∃ y ∈ V, y ≠ a ∧ DigitArrow V B.P₁₃ 3 B.r₁₃ a y := by
  let T := S.filter fun y => ∃ z ∈ A, (a + y) - z ∈ ballOn E 1
  have ht : T ⊆ S := filter_subset _ _
  have hw : T ⊆ V.erase a := by
    intro y hy
    refine mem_erase.mpr ⟨?_, hS (ht hy)⟩
    rintro rfl
    exact hl (mem_filter.mp hy).2
  have hcov : ∀ x ∈ A, ∃ u ∈ V.erase a, ∃ v ∈ V, x - (u + v) ∈ ballOn E 1 := by
    intro z hz
    obtain ⟨x, hx, y, hy, hz'⟩ := hc z hz
    by_cases h : x = a
    · subst x
      have hne : y ≠ a := by
        rintro rfl
        exact hl ⟨z, hz, ballOn_sub_symm hz'⟩
      exact ⟨y, mem_erase.mpr ⟨hne, hy⟩, a, hx, by rwa [add_comm y]⟩
    exact ⟨x, mem_erase.mpr ⟨h, hx⟩, y, hy, hz'⟩
  obtain ⟨m, hm, hmV, hne, herr⟩ :=
    ternary_rule_of_occupied_rectangle hs hunif hV_mem (erase_subset a V) hS hn hw ht
      (singleton_subset_iff.mpr ha)
      (disjoint_singleton_left.mpr (notMem_erase _ _)) hcov
      (fun y hy l hl => by
        rw [mem_singleton.mp hl, add_comm y]
        exact (mem_filter.mp hy).2) he hp B hi hr hd (mem_singleton_self a)
  exact arrow_of_changed_multiset hm hmV hne herr

private lemma test_on_neighbours
    {A W V E V_iso B_star I Y : Finset H} {rE d₂ R_star s : ℕ}
    (hs : 1 ≤ s) (hunif : Uniform A 3 2)
    (h0W : 0 ∈ W) (hWV : W ⊆ V) (hV_iso : V_iso ⊆ V) (h0_not_iso : 0 ∉ V_iso)
    (hBW : B_star ⊆ W) (hB_iso : B_star ⊆ V_iso) (hI_iso : I ⊆ V_iso)
    (hV_eq : V = W ∪ I) (hdisj : Disjoint I W)
    (hYI : Y ⊆ I)
    (hcov : ∀ x ∈ A, ∃ w ∈ W, ∃ v ∈ V, x - (w + v) ∈ ballOn E rE)
    (hEdom : 2 * Real.log ((ballOn E (20 * s * rE)).card : ℝ) <
      ((20 * s : ℕ) : ℝ) * Real.log (3 / 2 : ℝ))
    (hEP : Real.log ((ballOn E (3 * (20 * s) * rE)).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ))
    (B : MatchingBalls V E rE d₂)
    (hiso : ∀ x ∈ V_iso, ∀ y ∈ V, y ≠ x → x - y ∉ ballOn B.P₃ (2 * R_star))
    (hR : B.r₁₃ ≤ R_star)
    (hYbig : 7 * (14 * d₂ ^ 7 + 1) ^ 6 < Y.card)
    {w : H} (hw : w ∈ B_star)
    (hBI : ∀ l ∈ Y, ∃ x ∈ A, (w + l) - x ∈ ballOn E rE) :
    (∃ m : Multiset H, m.card = 3 ∧ (∀ z ∈ m, z ∈ W) ∧ m ≠ Multiset.replicate 3 w ∧
      3 • w - m.sum ∈ ballOn B.P₁₃ B.r₁₃) ∨
    (∃ a ∈ W, ∃ b ∈ I, 3 • w - (a + b) ∈ ballOn B.P₁₃ B.r₁₃ ∧
      ∃ y ∈ Y, y ∈ W + W + ballOn B.P₁₃ (2 * B.r₁₃)) ∨
    (∃ b ∈ I, 3 • w - b ∈ ballOn B.P₁₃ B.r₁₃ ∧
      ∃ y ∈ Y, y ∈ W + W + W + ballOn B.P₁₃ (2 * B.r₁₃)) := by
  have h0V : 0 ∈ V := hWV h0W
  have hY_iso : Y ⊆ V_iso := hYI.trans hI_iso
  have hd₂_lt : 5 * (10 * d₂ ^ 5 + 1) ^ 4 < Y.card := by
    have ha : 10 * d₂ ^ 5 + 1 ≤ 14 * d₂ ^ 7 + 1 := by
      have : d₂ ^ 5 ≤ d₂ ^ 7 := by
        cases d₂
        · simp
        · exact Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hb : (10 * d₂ ^ 5 + 1) ^ 4 ≤ (14 * d₂ ^ 7 + 1) ^ 6 :=
      (Nat.pow_le_pow_left ha 4).trans (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  have hd₂_lt' : 0 + 6 * (12 * d₂ ^ 6 + 1) ^ 5 < Y.card := by
    have ha : 12 * d₂ ^ 6 + 1 ≤ 14 * d₂ ^ 7 + 1 := by
      have : d₂ ^ 6 ≤ d₂ ^ 7 := by
        cases d₂
        · simp
        · exact Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hb : (12 * d₂ ^ 6 + 1) ^ 5 ≤ (14 * d₂ ^ 7 + 1) ^ 6 :=
      (Nat.pow_le_pow_left ha 5).trans (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  have hd₂_lt'' : 2 * 0 + (14 * d₂ ^ 7 + 1) ^ 6 < Y.card := by omega
  have h3w : 3 • w ∈ 3 • V := Finset.nsmul_mem_nsmul (hWV (hBW hw))
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, _, _, _, hpeel⟩ :=
    exists_good_triple B h0V hV_iso hY_iso hY_iso hY_iso hiso hR
      (fun _ _ => False) (fun _ _ => by simp) hd₂_lt hd₂_lt' hd₂_lt'' (3 • w) h3w
  let t : Fin 3 → H := ![w + y₁, w + y₂, w + y₃]
  have htWV : ∀ i : Fin 3, t i ∈ W + V := by
    intro i; fin_cases i
    · exact Finset.add_mem_add (hBW hw) (hV_iso (hY_iso hy₁))
    · exact Finset.add_mem_add (hBW hw) (hV_iso (hY_iso hy₂))
    · exact Finset.add_mem_add (hBW hw) (hV_iso (hY_iso hy₃))
  have htocc : ∀ i : Fin 3, ∃ x ∈ A, x - t i ∈ ballOn E rE := by
    intro i; fin_cases i
    · obtain ⟨x, hxA, hxE⟩ := hBI y₁ hy₁; exact ⟨x, hxA, ballOn_sub_symm hxE⟩
    · obtain ⟨x, hxA, hxE⟩ := hBI y₂ hy₂; exact ⟨x, hxA, ballOn_sub_symm hxE⟩
    · obtain ⟨x, hxA, hxE⟩ := hBI y₃ hy₃; exact ⟨x, hxA, ballOn_sub_symm hxE⟩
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
  have hs_err : 3 • w + y₁ + y₂ + y₃ - s_out.sum ∈ ballOn E (10 * rE) := by
    have hsum_t : ∑ i : Fin 3, t i = 3 • w + y₁ + y₂ + y₃ := by
      rw [Fin.sum_univ_three]; dsimp only [t]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have : (3 : ℕ) • w = w + w + w := by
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
  have hs₃_subV : ∀ z ∈ s₃, z ∈ V := fun z hz => hs_sub z (by rw [hs_eq]; simp [hz])
  have hc_sum : s₃.card + d₁.card + d₂'.card + d₃.card = 6 := by
    have := congrArg Multiset.card hs_eq
    simp only [Multiset.card_add, hs_card] at this
    omega
  have hd1_ge : (if m₁ then 1 else 2) ≤ d₁.card := by
    cases m₁
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ ⊢; omega
    · simp only [↓reduceIte] at hd₁ ⊢; rw [hd₁]; simp
  have hd2_ge : (if m₂ then 1 else 2) ≤ d₂'.card := by
    cases m₂
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd₂' ⊢; omega
    · simp only [↓reduceIte] at hd₂' ⊢; rw [hd₂']; simp
  have hd3_ge : (if m₃ then 1 else 2) ≤ d₃.card := by
    cases m₃
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd₃ ⊢; omega
    · simp only [↓reduceIte] at hd₃ ⊢; rw [hd₃]; simp
  let alternatives : Prop :=
    (∃ m : Multiset H, m.card = 3 ∧ (∀ z ∈ m, z ∈ W) ∧ m ≠ Multiset.replicate 3 w ∧
      3 • w - m.sum ∈ ballOn B.P₁₃ B.r₁₃) ∨
    (∃ a ∈ W, ∃ b ∈ I, 3 • w - (a + b) ∈ ballOn B.P₁₃ B.r₁₃ ∧
      ∃ y ∈ Y, y ∈ W + W + ballOn B.P₁₃ (2 * B.r₁₃)) ∨
    (∃ b ∈ I, 3 • w - b ∈ ballOn B.P₁₃ B.r₁₃ ∧
      ∃ y ∈ Y, y ∈ W + W + W + ballOn B.P₁₃ (2 * B.r₁₃))
  have internal (hs₃W : ∀ z ∈ s₃, z ∈ W) : alternatives := by
    left
    by_cases hle2 : s₃.card ≤ 2
    · let m : Multiset H := s₃ + Multiset.replicate (3 - s₃.card) 0
      refine ⟨m, by simp [m]; omega, ?_, ?_, by simpa [m] using hs₃_err⟩
      · intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · exact hs₃W z h
        · rw [(Multiset.mem_replicate.mp h).2]; exact h0W
      · intro heq
        have h0m : (0 : H) ∈ m :=
          Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
        rw [heq] at h0m
        exact h0_not_iso ((Multiset.mem_replicate.mp h0m).2 ▸ hB_iso hw)
    · have hd1_1 : 1 ≤ d₁.card := by cases m₁ <;> simp at hd1_ge <;> omega
      have hd2_1 : 1 ≤ d₂'.card := by cases m₂ <;> simp at hd2_ge <;> omega
      have hd3_1 : 1 ≤ d₃.card := by cases m₃ <;> simp at hd3_ge <;> omega
      have hm1 : m₁ = true := by
        cases m₁
        · simp at hd1_ge; omega
        · rfl
      have hm2 : m₂ = true := by
        cases m₂
        · simp at hd2_ge; omega
        · rfl
      have hm3 : m₃ = true := by
        cases m₃
        · simp at hd3_ge; omega
        · rfl
      subst hm1 hm2 hm3
      simp only [↓reduceIte] at hd₁ hd₂' hd₃
      subst hd₁ hd₂' hd₃
      have hs₃_card : s₃.card = 3 := by simp at hc_sum; omega
      refine ⟨s₃, hs₃_card, hs₃W, ?_, hs₃_err⟩
      intro hrep
      rw [hrep] at hs_eq
      have hs_eq' : sA + sB = Multiset.replicate 3 w + (y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0) := by
        change s_out = _
        rw [hs_eq, add_assoc, add_assoc]
        congr 1
      have hsplit := multiset_split_eq hs_eq' (by simp [sB]) (by simp)
        (fun x hx => by
          simp only [sA, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact (hab 0).1
          · exact (hab 1).1
          · exact (hab 2).1)
        (fun x hx => by
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hdisj (hYI hy₁)
          · exact Finset.disjoint_left.mp hdisj (hYI hy₂)
          · exact Finset.disjoint_left.mp hdisj (hYI hy₃))
      have ha_eq : a 0 = w ∧ a 1 = w ∧ a 2 = w := by
        have hsub : ∀ z ∈ sA, z = w := fun z hz => by
          rw [hsplit.2] at hz; exact (Multiset.mem_replicate.mp hz).2
        exact ⟨hsub (a 0) (by simp [sA]), hsub (a 1) (by simp [sA]), hsub (a 2) (by simp [sA])⟩
      have hmap := congrArg (Multiset.map (w + ·)) hsplit.1
      apply hbag_ne
      have hlhs : (↑(List.ofFn fun i : Fin 3 => a i + b i) : Multiset H) =
          sB.map (w + ·) := by
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          ha_eq.1, ha_eq.2.1, ha_eq.2.2, sB, Multiset.map_cons, Multiset.map_zero]
        rfl
      have hrhs : (↑(List.ofFn t) : Multiset H) =
        (y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0).map (w + ·) := by
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Multiset.map_cons, Multiset.map_zero]
        rfl
      rw [hlhs, hrhs]
      exact hmap
  have externalRule (hs₃W : ¬ ∀ z ∈ s₃, z ∈ W) : alternatives := by
    right
    push Not at hs₃W
    obtain ⟨b₀, hb₀_s₃, hb₀_nW⟩ := hs₃W
    have hb₀_I : b₀ ∈ I := by
      have hmemV := hs₃_subV b₀ hb₀_s₃
      rw [hV_eq, Finset.mem_union] at hmemV
      exact hmemV.resolve_left hb₀_nW
    -- Count slots outside `W` across `s_out = s₃ + d₁ + d₂' + d₃`.
    let cntI (m : Multiset H) : ℕ := (m.filter fun z => z ∉ W).card
    have hcnt_add : ∀ m₁' m₂' : Multiset H,
      cntI (m₁' + m₂') = cntI m₁' + cntI m₂' := fun _ _ => by
      simp [cntI, Multiset.filter_add]
    have hcnt_sA : cntI sA = 0 := by
      simp only [cntI, Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro z hz
      simp only [sA, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact not_not.mpr (hab 0).1
      · exact not_not.mpr (hab 1).1
      · exact not_not.mpr (hab 2).1
    have hcnt_tot : cntI s₃ + cntI d₁ + cntI d₂' + cntI d₃ ≤ 3 := by
      have heq := congrArg cntI hs_eq
      simp only [hcnt_add, s_out, hcnt_sA, zero_add] at heq
      have hsB_le : cntI sB ≤ 3 :=
        (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [sB])
      omega
    have hcnt_s₃_pos : 1 ≤ cntI s₃ := by
      have hmem : b₀ ∈ s₃.filter (fun z => z ∉ W) :=
        Multiset.mem_filter.mpr ⟨hb₀_s₃, hb₀_nW⟩
      exact Multiset.card_pos_iff_exists_mem.mpr ⟨b₀, hmem⟩
    have hcnt_m1 : (if m₁ then 1 else 0) ≤ cntI d₁ := by
      cases m₁
      · simp
      · simp only [↓reduceIte] at hd₁ ⊢
        rw [hd₁]
        have hmem : y₁ ∈ ({y₁} : Multiset H).filter (fun z => z ∉ W) :=
          Multiset.mem_filter.mpr
            ⟨Multiset.mem_singleton_self _, Finset.disjoint_left.mp hdisj (hYI hy₁)⟩
        exact Multiset.card_pos_iff_exists_mem.mpr ⟨y₁, hmem⟩
    have hcnt_m2 : (if m₂ then 1 else 0) ≤ cntI d₂' := by
      cases m₂
      · simp
      · simp only [↓reduceIte] at hd₂' ⊢
        rw [hd₂']
        have hmem : y₂ ∈ ({y₂} : Multiset H).filter (fun z => z ∉ W) :=
          Multiset.mem_filter.mpr
            ⟨Multiset.mem_singleton_self _, Finset.disjoint_left.mp hdisj (hYI hy₂)⟩
        exact Multiset.card_pos_iff_exists_mem.mpr ⟨y₂, hmem⟩
    have hcnt_m3 : (if m₃ then 1 else 0) ≤ cntI d₃ := by
      cases m₃
      · simp
      · simp only [↓reduceIte] at hd₃ ⊢
        rw [hd₃]
        have hmem : y₃ ∈ ({y₃} : Multiset H).filter (fun z => z ∉ W) :=
          Multiset.mem_filter.mpr
            ⟨Multiset.mem_singleton_self _, Finset.disjoint_left.mp hdisj (hYI hy₃)⟩
        exact Multiset.card_pos_iff_exists_mem.mpr ⟨y₃, hmem⟩
    -- a multiset `d` with `cntI d = 0` has all entries in `W`.
    have hallW_of_cnt0 : ∀ d : Multiset H, cntI d = 0 → ∀ z ∈ d, z ∈ W := by
      intro d hzero z hz
      by_contra hnot
      have hmem : z ∈ d.filter (fun z => z ∉ W) := Multiset.mem_filter.mpr ⟨hz, hnot⟩
      have := Multiset.card_pos_iff_exists_mem.mpr ⟨z, hmem⟩
      dsimp only [cntI] at hzero
      omega
    have hsum_mem_WW : ∀ (d : Multiset H) (y : H), cntI d = 0 → d.card = 2 →
        y - d.sum ∈ ballOn B.P₁₃ (2 * B.r₁₃) →
        y ∈ W + W + ballOn B.P₁₃ (2 * B.r₁₃) := by
      intro d y hzero hcard hyerr
      obtain ⟨u₁, u₂, rfl⟩ := Multiset.card_eq_two.mp hcard
      have hu₁ : u₁ ∈ W := hallW_of_cnt0 _ hzero u₁ (by simp)
      have hu₂ : u₂ ∈ W := hallW_of_cnt0 _ hzero u₂ (by simp)
      have hsum : ({u₁, u₂} : Multiset H).sum = u₁ + u₂ := by simp
      rw [hsum] at hyerr
      exact Finset.mem_add.mpr ⟨u₁ + u₂, Finset.add_mem_add hu₁ hu₂,
        y - (u₁ + u₂), hyerr, by abel⟩
    have hsum_mem_WWW : ∀ (d : Multiset H) (y : H), cntI d = 0 → (d.card = 2 ∨ d.card = 3) →
        y - d.sum ∈ ballOn B.P₁₃ (2 * B.r₁₃) →
        y ∈ W + W + W + ballOn B.P₁₃ (2 * B.r₁₃) := by
      intro d y hzero hcard hyerr
      rcases hcard with h2c | h3c
      · obtain ⟨u₁, u₂, rfl⟩ := Multiset.card_eq_two.mp h2c
        have hu₁ : u₁ ∈ W := hallW_of_cnt0 _ hzero u₁ (by simp)
        have hu₂ : u₂ ∈ W := hallW_of_cnt0 _ hzero u₂ (by simp)
        have hsum : ({u₁, u₂} : Multiset H).sum = u₁ + u₂ := by simp
        rw [hsum] at hyerr
        refine Finset.mem_add.mpr ⟨u₁ + u₂ + 0,
          Finset.add_mem_add (Finset.add_mem_add hu₁ hu₂) h0W,
            y - (u₁ + u₂), hyerr, by abel⟩
      · obtain ⟨u₁, u₂, u₃, rfl⟩ := Multiset.card_eq_three.mp h3c
        have hu₁ : u₁ ∈ W := hallW_of_cnt0 _ hzero u₁ (by simp)
        have hu₂ : u₂ ∈ W := hallW_of_cnt0 _ hzero u₂ (by simp)
        have hu₃ : u₃ ∈ W := hallW_of_cnt0 _ hzero u₃ (by simp)
        have hsum : ({u₁, u₂, u₃} : Multiset H).sum = u₁ + u₂ +
          u₃ := by simp [add_assoc]
        rw [hsum] at hyerr
        refine Finset.mem_add.mpr ⟨u₁ + u₂ + u₃,
          Finset.add_mem_add (Finset.add_mem_add hu₁ hu₂) hu₃,
            y - (u₁ + u₂ + u₃), hyerr, by abel⟩
    have hs₃_pos : 1 ≤ s₃.card := Multiset.card_pos_iff_exists_mem.mpr ⟨b₀, hb₀_s₃⟩
    have hs₃_le2 : s₃.card ≤ 2 := by
      cases m₁ <;> cases m₂ <;> cases m₃ <;>
        simp at hd1_ge hd2_ge hd3_ge hcnt_m1 hcnt_m2 hcnt_m3 <;> omega
    by_cases hs₃_eq2 : s₃.card = 2
    · -- Outcome 2: `s₃ = {a₀, b₀}` with `a₀ ∈ W, b₀ ∈ I`, and missed `y_k ∈ W
      -- + W + 2 F₁₃`.
      left
      obtain ⟨r, hr_eq⟩ := Multiset.exists_cons_of_mem hb₀_s₃
      have hr_card : r.card = 1 := by
        have := congrArg Multiset.card hr_eq; rw [Multiset.card_cons] at this; omega
      obtain ⟨a₀, rfl⟩ := Multiset.card_eq_one.mp hr_card
      have hcnt_s₃_eq1 : cntI s₃ = 1 := by
        cases m₁ <;> cases m₂ <;> cases m₃ <;>
          simp at hd1_ge hd2_ge hd3_ge hcnt_m1 hcnt_m2 hcnt_m3 <;> omega
      have ha₀W : a₀ ∈ W := by
        by_contra hnot
        have hcntI_eq : cntI s₃ = 2 := by
          dsimp only [cntI]
          rw [hr_eq, show ({a₀} : Multiset H) = a₀ ::ₘ 0 by rfl,
            Multiset.filter_cons_of_pos (p := fun z => z ∉ W) _ hb₀_nW,
            Multiset.filter_cons_of_pos (p := fun z => z ∉ W) _ hnot,
            Multiset.filter_zero]
          simp
        omega
      have hs₃_sum : s₃.sum = a₀ + b₀ := by rw [hr_eq]; simp [add_comm]
      rw [hs₃_sum] at hs₃_err
      refine ⟨a₀, ha₀W, b₀, hb₀_I, hs₃_err, ?_⟩
      cases m₁ <;> cases m₂ <;> cases m₃
      · simp at hd1_ge hd2_ge hd3_ge; omega
      · simp at hd1_ge hd2_ge hd3_ge; omega
      · simp at hd1_ge hd2_ge hd3_ge; omega
      · -- m₁ = false, m₂ = true, m₃ = true
        simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂' hd₃ hcnt_m2 hcnt_m3
        have hc0 : cntI d₁ = 0 := by omega
        have hd1c : d₁.card = 2 := by rw [hd₂', hd₃] at hc_sum; simp at hc_sum; omega
        exact ⟨y₁, hy₁, hsum_mem_WW d₁ y₁ hc0 hd1c hd₁.2⟩
      · simp at hd1_ge hd2_ge hd3_ge; omega
      · -- m₁ = true, m₂ = false, m₃ = true
        simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂' hd₃ hcnt_m1 hcnt_m3
        have hc0 : cntI d₂' = 0 := by omega
        have hd2c : d₂'.card = 2 := by rw [hd₁, hd₃] at hc_sum; simp at hc_sum; omega
        exact ⟨y₂, hy₂, hsum_mem_WW d₂' y₂ hc0 hd2c hd₂'.2⟩
      · -- m₁ = true, m₂ = true, m₃ = false
        simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂' hd₃ hcnt_m1 hcnt_m2
        have hc0 : cntI d₃ = 0 := by omega
        have hd3c : d₃.card = 2 := by rw [hd₁, hd₂'] at hc_sum; simp at hc_sum; omega
        exact ⟨y₃, hy₃, hsum_mem_WW d₃ y₃ hc0 hd3c hd₃.2⟩
      · simp at hcnt_m1 hcnt_m2 hcnt_m3; omega
    · -- Outcome 3: `s₃ = {b₀}` with `b₀ ∈ I`, and some missed `y_k ∈ W + W + W + 2
      -- F₁₃`.
      right
      have hs₃_eq1 : s₃.card = 1 := by omega
      obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hs₃_eq1
      have hzb : z₀ = b₀ := by
        rw [hz₀, Multiset.mem_singleton] at hb₀_s₃; exact hb₀_s₃.symm
      subst hzb
      have hs₃_sum : s₃.sum = z₀ := by rw [hz₀]; simp
      rw [hs₃_sum] at hs₃_err
      refine ⟨z₀, hb₀_I, hs₃_err, ?_⟩
      cases m₁ <;> cases m₂ <;> cases m₃
      · simp at hd1_ge hd2_ge hd3_ge; omega
      · -- m₁ = false, m₂ = false, m₃ = true
        simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂' hd₃ hcnt_m3
        have hd_sum : d₁.card + d₂'.card = 4 := by rw [hd₃] at hc_sum; simp at hc_sum; omega
        have hFirstSecond : cntI d₁ = 0 ∨ cntI d₂' = 0 := by omega
        rcases hFirstSecond with hc0 | hc0
        · exact ⟨y₁, hy₁, hsum_mem_WWW d₁ y₁ hc0 (Or.inl (by omega)) hd₁.2⟩
        · exact ⟨y₂, hy₂, hsum_mem_WWW d₂' y₂ hc0 (Or.inl (by omega)) hd₂'.2⟩
      · -- m₁ = false, m₂ = true, m₃ = false
        simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂' hd₃ hcnt_m2
        have hd_sum : d₁.card + d₃.card = 4 := by rw [hd₂'] at hc_sum; simp at hc_sum; omega
        have hFirstThird : cntI d₁ = 0 ∨ cntI d₃ = 0 := by omega
        rcases hFirstThird with hc0 | hc0
        · exact ⟨y₁, hy₁, hsum_mem_WWW d₁ y₁ hc0 (Or.inl (by omega)) hd₁.2⟩
        · exact ⟨y₃, hy₃, hsum_mem_WWW d₃ y₃ hc0 (Or.inl (by omega)) hd₃.2⟩
      · -- m₁ = false, m₂ = true, m₃ = true
        simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂' hd₃ hcnt_m2 hcnt_m3
        have hc0 : cntI d₁ = 0 := by omega
        have hd1c : d₁.card = 3 := by rw [hd₂', hd₃] at hc_sum; simp at hc_sum; omega
        exact ⟨y₁, hy₁, hsum_mem_WWW d₁ y₁ hc0 (Or.inr hd1c) hd₁.2⟩
      · -- m₁ = true, m₂ = false, m₃ = false
        simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂' hd₃ hcnt_m1
        have hd_sum : d₂'.card + d₃.card = 4 := by rw [hd₁] at hc_sum; simp at hc_sum; omega
        have hSecondThird : cntI d₂' = 0 ∨ cntI d₃ = 0 := by omega
        rcases hSecondThird with hc0 | hc0
        · exact ⟨y₂, hy₂, hsum_mem_WWW d₂' y₂ hc0 (Or.inl (by omega)) hd₂'.2⟩
        · exact ⟨y₃, hy₃, hsum_mem_WWW d₃ y₃ hc0 (Or.inl (by omega)) hd₃.2⟩
      · -- m₁ = true, m₂ = false, m₃ = true
        simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂' hd₃ hcnt_m1 hcnt_m3
        have hc0 : cntI d₂' = 0 := by omega
        have hd2c : d₂'.card = 3 := by rw [hd₁, hd₃] at hc_sum; simp at hc_sum; omega
        exact ⟨y₂, hy₂, hsum_mem_WWW d₂' y₂ hc0 (Or.inr hd2c) hd₂'.2⟩
      · -- m₁ = true, m₂ = true, m₃ = false
        simp only [Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂' hd₃ hcnt_m1 hcnt_m2
        have hc0 : cntI d₃ = 0 := by omega
        have hd3c : d₃.card = 3 := by rw [hd₁, hd₂'] at hc_sum; simp at hc_sum; omega
        exact ⟨y₃, hy₃, hsum_mem_WWW d₃ y₃ hc0 (Or.inr hd3c) hd₃.2⟩
      · simp at hcnt_m1 hcnt_m2 hcnt_m3; omega
  exact Classical.byCases internal externalRule

/-- The radix trichotomy with a separate set of neighbours for each letter. A test set on the
opposite side may first lose its missing edges. -/
lemma trichotomy_with_missing_edges
    {A W V E V_iso B_star D I : Finset H} {rE d₂ h R_star s : ℕ}
    (hs : 1 ≤ s) (hh : 1 ≤ h) (hunif : Uniform A 3 2)
    (h9P : 9 ^ h < (Nat.card H).minFac)
    (h0D : 0 ∈ D) (hW_eq : W = B_star ∪ D) (hV_eq : V = W ∪ I)
    (hV_iso : V_iso ⊆ V) (h0_not_iso : 0 ∉ V_iso)
    (hB_iso : B_star ⊆ V_iso) (hI_iso : I ⊆ V_iso)
    (hdisj_BD : Disjoint B_star D) (hdisj_IW : Disjoint I W)
    (hcov : ∀ x ∈ A, ∃ w ∈ W, ∃ v ∈ V, x - (w + v) ∈ ballOn E rE)
    (hleft : ∀ w ∈ B_star, ∀ Y ⊆ I, s / h ≤ Y.card →
      ∃ T ⊆ Y, 7 * (14 * d₂ ^ 7 + 1) ^ 6 < T.card ∧
        ∀ l ∈ T, ∃ x ∈ A, (w + l) - x ∈ ballOn E rE)
    (hright : ∀ l ∈ I, ∃ T ⊆ B_star, 7 * (14 * d₂ ^ 7 + 1) ^ 6 < T.card ∧
      ∀ w ∈ T, ∃ x ∈ A, (w + l) - x ∈ ballOn E rE)
    (hEdom : 2 * Real.log ((ballOn E (20 * s * rE)).card : ℝ) <
      ((20 * s : ℕ) : ℝ) * Real.log (3 / 2 : ℝ))
    (hEP : Real.log ((ballOn E (3 * (20 * s) * rE)).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ))
    (B : MatchingBalls V E rE d₂)
    (hiso : ∀ x ∈ V_iso, ∀ y ∈ V, y ≠ x →
      x - y ∉ ballOn (divMarks B.P₃ h9P) (2 * R_star))
    (hR : 10 * B.r₁₃ ≤ R_star)
    (hIbig : 3 * (s / h) ≤ I.card) :
    ∃ (W' R₀ : Finset H) (k : H → ℕ),
      W ⊆ W' ∧ W' ⊆ V ∧ R₀ ⊆ W' ∧ 0 ∈ R₀ ∧ W' \ R₀ = B_star ∧
      R₀.card ≤ D.card + 2 * (s / h) ∧
      (∀ x, 1 ≤ k x) ∧ (∀ x, k x ≤ 9) ∧
      (∀ w ∈ B_star, ∃ y, y ≠ w ∧ DigitLinks k W' B.P₁₃ (10 * B.r₁₃) w y) ∧
      ∑ w ∈ B_star, Real.log (k w : ℝ) ≤
        ((B_star.card + min B_star.card I.card : ℕ) : ℝ) * Real.log 3 := by
  have h0W : 0 ∈ W := by rw [hW_eq]; exact Finset.mem_union_right _ h0D
  have hBW : B_star ⊆ W := by rw [hW_eq]; exact Finset.subset_union_left
  have hDW : D ⊆ W := by rw [hW_eq]; exact Finset.subset_union_right
  have hWV : W ⊆ V := by rw [hV_eq]; exact Finset.subset_union_left
  have h0V : 0 ∈ V := hWV h0W
  have hP3_div : B.P₃ ⊆ divMarks B.P₃ h9P :=
    subset_divMarks B.P₃ (Nat.one_le_pow _ 9 (by decide)) h9P
  have hiso3 : ∀ x ∈ V_iso, ∀ y ∈ V, y ≠ x → x - y ∉ ballOn B.P₃ (2 * R_star) :=
    fun x hx y hy hne h => hiso x hx y hy hne (ballOn_mono hP3_div le_rfl h)
  have hP13_3 : B.P₁₃ ⊆ B.P₃ := B.sub_13.trans (B.sub_2a.trans B.sub_2b)
  have hR13 : B.r₁₃ ≤ R_star := by omega
  let J₂ := I.filter fun l => l ∉ W + W + ballOn B.P₁₃ (2 * B.r₁₃)
  let J₃ := I.filter fun l => l ∉ W + W + W + ballOn B.P₁₃ (2 * B.r₁₃)
  have hJ₃J₂ : J₃ ⊆ J₂ := by
    intro l hl
    obtain ⟨hlI, hnot3⟩ := Finset.mem_filter.mp hl
    refine Finset.mem_filter.mpr ⟨hlI, fun hrightBound => hnot3 ?_⟩
    obtain ⟨u, hu, e, he, rfl⟩ := Finset.mem_add.mp hrightBound
    refine Finset.mem_add.mpr ⟨u + 0, Finset.add_mem_add hu h0W, e, he, by abel⟩
  -- expand a changed `3 l`-rule in `V` into `W'` when every `x ∈ V \ W'` expands into
  -- `m` letters of `W` (`m ∈ {2, 3}`) and `m • w - l ∈ ballOn B.P₁₃ B.r₁₃`.
  have hexpand_rule : ∀ (W' : Finset H) (q_m : ℕ), W ⊆ W' → W' ⊆ V →
      (q_m = 2 ∨ q_m = 3) →
      (∀ x ∈ V \ W', ∃ u : Multiset H, u.card = q_m ∧ (∀ z ∈ u, z ∈ W) ∧
        x - u.sum ∈ ballOn B.P₁₃ (2 * B.r₁₃)) →
      ∀ w ∈ B_star, ∀ l ∈ I, q_m • w - l ∈ ballOn B.P₁₃ B.r₁₃ →
        ∃ y ∈ W', y ≠ w ∧ DigitArrow W' B.P₁₃ (3 * q_m) (10 * B.r₁₃) w y := by
    intro W' q_m hWW' hW'V hqm hexp w hw l hl hwl
    obtain ⟨T, hT, hsize, ht⟩ := hright l hl
    have hsingle : ({l} : Finset H) ⊆ I := singleton_subset_iff.mpr hl
    have ht' : ∀ y ∈ T, ∀ z ∈ ({l} : Finset H), ∃ x ∈ A,
      (y + z) - x ∈ ballOn E rE :=
      fun y hy z hz => (mem_singleton.mp hz).symm ▸ ht y hy
    obtain ⟨m, hm_card, hm_V, hm_ne, hm_err⟩ :=
      ternary_rule_of_occupied_rectangle hs hunif h0V hWV hV_iso h0_not_iso
      (hT.trans hBW) (hT.trans hB_iso) (hsingle.trans hI_iso) (hdisj_IW.mono_left hsingle)
      hcov ht' hEdom hEP B hiso3 hR13 hsize (mem_singleton_self l)
    obtain ⟨x₁, x₂, x₃, rfl⟩ := Multiset.card_eq_three.mp hm_card
    have hxV : ∀ x ∈ ({x₁, x₂, x₃} : Multiset H), x ∈ V := hm_V
    have hexp1 : ∀ x ∈ V, ∃ u : Multiset H, u.card = q_m ∧ (∀ z ∈ u, z ∈ W') ∧
        x - u.sum ∈ ballOn B.P₁₃ (2 * B.r₁₃) ∧
          (u = Multiset.replicate q_m w → x ∉ W') := by
      intro x hx
      by_cases hxW' : x ∈ W'
      · refine ⟨x ::ₘ Multiset.replicate (q_m - 1) 0, by simp; omega, ?_, ?_, ?_⟩
        · intro z hz
          rcases Multiset.mem_cons.mp hz with rfl | h
          · exact hxW'
          · rw [(Multiset.mem_replicate.mp h).2]; exact hWW' h0W
        · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_zero, add_zero, sub_self]
          exact zero_mem_ballOn _ _
        · intro hrep _
          have h0m : (0 : H) ∈ (x ::ₘ Multiset.replicate (q_m - 1) 0) :=
            Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
          rw [hrep] at h0m
          exact h0_not_iso ((Multiset.mem_replicate.mp h0m).2 ▸ hB_iso hw)
      · obtain ⟨u, hu_c, hu_W, hu_err⟩ := hexp x (Finset.mem_sdiff.mpr ⟨hx, hxW'⟩)
        exact ⟨u, hu_c, fun z hz => hWW' (hu_W z hz), hu_err, fun _ => hxW'⟩
    obtain ⟨u₁, hu₁c, hu₁W, hu₁e, hu₁n⟩ := hexp1 x₁ (hxV x₁ (by simp))
    obtain ⟨u₂, hu₂c, hu₂W, hu₂e, hu₂n⟩ := hexp1 x₂ (hxV x₂ (by simp))
    obtain ⟨u₃, hu₃c, hu₃W, hu₃e, hu₃n⟩ := hexp1 x₃ (hxV x₃ (by simp))
    let U : Multiset H := u₁ + u₂ + u₃
    have hUc : U.card = 3 * q_m := by simp [U, hu₁c, hu₂c, hu₃c]; omega
    have hUW : ∀ z ∈ U, z ∈ W' := fun z hz => by
      simp only [U, Multiset.mem_add] at hz
      rcases hz with (h | h) | h
      · exact hu₁W z h
      · exact hu₂W z h
      · exact hu₃W z h
    have hUerr : (3 * q_m) • w - U.sum ∈ ballOn B.P₁₃ (10 * B.r₁₃) := by
      have h3wl : 3 • (q_m • w - l) ∈ ballOn B.P₁₃ (3 * B.r₁₃) := by
        have := Finset.nsmul_mem_nsmul (n := 3) hwl
        rwa [nsmul_ballOn] at this
      have hsum_m : ({x₁, x₂, x₃} : Multiset H).sum = x₁ + x₂ +
        x₃ := by simp [add_assoc]
      rw [hsum_m] at hm_err
      have h3x : (x₁ + x₂ + x₃) - U.sum ∈ ballOn B.P₁₃ (6 * B.r₁₃) := by
        have hPairError := add_mem_ballOn hu₁e hu₂e
        have hTotalError := add_mem_ballOn hPairError hu₃e
        simp only [U, Multiset.sum_add]
        have heq : (x₁ - u₁.sum) + (x₂ - u₂.sum) + (x₃ - u₃.sum) =
            (x₁ + x₂ + x₃) - (u₁.sum + u₂.sum + u₃.sum) := by abel
        rw [heq, show 2 * B.r₁₃ + 2 * B.r₁₃ + 2 * B.r₁₃ = 6 *
          B.r₁₃ by ring] at hTotalError
        exact hTotalError
      have htot := add_mem_ballOn (add_mem_ballOn h3wl hm_err) h3x
      have heq : 3 • (q_m • w - l) + (3 • l - (x₁ + x₂ + x₃)) +
        ((x₁ + x₂ + x₃) - U.sum) =
          (3 * q_m) • w - U.sum := by
        rw [smul_sub, mul_nsmul']; abel
      rw [heq, show 3 * B.r₁₃ + B.r₁₃ + 6 * B.r₁₃ = 10 * B.r₁₃ by ring] at htot
      exact htot
    have hUne : U ≠ Multiset.replicate (3 * q_m) w := by
      intro hrep
      have hall_w : ∀ u : Multiset H, u ≤ U → u.card = q_m →
        u = Multiset.replicate q_m w := by
        intro u huU huc
        rw [Multiset.eq_replicate]
        refine ⟨huc, fun z hz => ?_⟩
        have hmem : z ∈ Multiset.replicate (3 * q_m) w := hrep ▸ Multiset.mem_of_le huU hz
        exact (Multiset.mem_replicate.mp hmem).2
      have h1w : u₁ = Multiset.replicate q_m w := hall_w u₁ (by simp [U, add_assoc]) hu₁c
      have h2w : u₂ = Multiset.replicate q_m w := hall_w u₂ (by
        have : u₂ ≤ u₁ + u₂ := Multiset.le_add_left _ _
        exact this.trans (Multiset.le_add_right _ _)) hu₂c
      have h3w : u₃ = Multiset.replicate q_m w := hall_w u₃ (Multiset.le_add_left _ _) hu₃c
      have hx_eq_l : ∀ x ∈ V, ∀ u : Multiset H, u = Multiset.replicate q_m w →
          x - u.sum ∈ ballOn B.P₁₃ (2 * B.r₁₃) → x = l := by
        intro x hx u hu hxe
        rw [hu, Multiset.sum_replicate] at hxe
        have hdiff := add_mem_ballOn hxe hwl
        rw [show x - q_m • w + (q_m • w - l) = x - l by abel,
          show 2 * B.r₁₃ + B.r₁₃ = 3 * B.r₁₃ by ring] at hdiff
        have hdiff3 : l - x ∈ ballOn B.P₃ (2 * R_star) :=
          ballOn_sub_symm (ballOn_mono hP13_3 (by omega) hdiff)
        exact Classical.byContradiction fun hne => hiso3 l (hI_iso hl) x hx hne hdiff3
      have he1 := hx_eq_l x₁ (hxV x₁ (by simp)) u₁ h1w hu₁e
      have he2 := hx_eq_l x₂ (hxV x₂ (by simp)) u₂ h2w hu₂e
      have he3 := hx_eq_l x₃ (hxV x₃ (by simp)) u₃ h3w hu₃e
      apply hm_ne
      rw [he1, he2, he3]
      rfl
    exact arrow_of_changed_multiset hUc hUW hUne hUerr
  by_cases hReg1 : s / h ≤ J₃.card
  · have hrule3 : ∀ w ∈ B_star, ∃ y, y ≠ w ∧ DigitLinks (fun _ =>
      3) W B.P₁₃ (10 * B.r₁₃) w y := by
      intro w hw
      obtain ⟨T, hT, hsize, ht⟩ := hleft w hw J₃ (Finset.filter_subset _ _) hReg1
      rcases test_on_neighbours hs hunif h0W hWV hV_iso h0_not_iso hBW hB_iso hI_iso
          hV_eq hdisj_IW (hT.trans (Finset.filter_subset _ _)) hcov hEdom hEP B
          hiso3 hR13 hsize hw ht with
        ⟨m, hmc, hmW, hmne, hmerr⟩ | ⟨_, _, _, _, _, y, hyT,
          hy2⟩ | ⟨_, _, _, y, hyT, hy3⟩
      · obtain ⟨y, hyW, hne, harr⟩ := arrow_of_changed_multiset hmc hmW hmne
          (ballOn_mono Subset.rfl (show B.r₁₃ ≤ 10 * B.r₁₃ by omega) hmerr)
        exact ⟨y, hne, hyW, harr⟩
      · exact ((Finset.mem_filter.mp (hJ₃J₂ (hT hyT))).2 hy2).elim
      · exact ((Finset.mem_filter.mp (hT hyT)).2 hy3).elim
    refine ⟨W, D, fun _ => 3, Subset.rfl, hWV, hDW, h0D, ?_, by omega,
      fun _ => (by decide : 1 ≤ 3), fun _ => (by decide : 3 ≤ 9), hrule3, ?_⟩
    · rw [hW_eq, Finset.union_sdiff_cancel_right hdisj_BD]
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hle : (B_star.card : ℝ) ≤ ((B_star.card + min B_star.card I.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right _ _
      exact mul_le_mul_of_nonneg_right hle hlog3
  · by_cases hReg2 : J₂.card < 2 * (s / h)
    · let Y := I \ J₂
      have hYI : Y ⊆ I := Finset.sdiff_subset
      have hYcard : s / h ≤ Y.card := by
        have hpart : Y.card + J₂.card = I.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        omega
      let W' := W ∪ J₂
      let R₀ := D ∪ J₂
      have hWW' : W ⊆ W' := Finset.subset_union_left
      have hW'V : W' ⊆ V := Finset.union_subset hWV ((Finset.filter_subset _ _).trans
        (by rw [hV_eq]; exact Finset.subset_union_right))
      have hR₀W' : R₀ ⊆ W' := Finset.union_subset (hDW.trans hWW') Finset.subset_union_right
      have hW'sdiff : W' \ R₀ = B_star := by
        ext x
        simp only [W', R₀, hW_eq, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨(hxB | hxD) | hxJ, hnot⟩
          · exact hxB
          · exact (hnot (Or.inl hxD)).elim
          · exact (hnot (Or.inr hxJ)).elim
        · intro hxB
          refine ⟨Or.inl (Or.inl hxB), ?_⟩
          rintro (hxD | hxJ)
          · exact Finset.disjoint_left.mp hdisj_BD hxB hxD
          · exact Finset.disjoint_left.mp hdisj_IW (Finset.filter_subset _ _ hxJ) (hBW hxB)
      have hR₀card : R₀.card ≤ D.card + 2 * (s / h) :=
        (Finset.card_union_le D J₂).trans (by omega)
      have hexp2 : ∀ x ∈ V \ W', ∃ u : Multiset H, u.card = 2 ∧ (∀ z ∈ u, z ∈ W) ∧
          x - u.sum ∈ ballOn B.P₁₃ (2 * B.r₁₃) := by
        intro x hx
        obtain ⟨hxV, hxnot⟩ := Finset.mem_sdiff.mp hx
        have hxW : x ∉ W := fun h => hxnot (Finset.mem_union_left _ h)
        have hxJ₂ : x ∉ J₂ := fun h => hxnot (Finset.mem_union_right _ h)
        have hxI : x ∈ I := by rw [hV_eq, Finset.mem_union] at hxV; exact hxV.resolve_left hxW
        have hxWW : x ∈ W + W + ballOn B.P₁₃ (2 * B.r₁₃) :=
          Classical.byContradiction fun h => hxJ₂ (Finset.mem_filter.mpr ⟨hxI, h⟩)
        obtain ⟨ab, hab, e, he, hx_eq⟩ := Finset.mem_add.mp hxWW
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp hab
        refine ⟨u₁ ::ₘ u₂ ::ₘ 0, by simp, fun z hz => by
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
          rcases hz with rfl | rfl <;> assumption, ?_⟩
        have : x - (u₁ ::ₘ u₂ ::ₘ 0).sum = e := by rw [← hx_eq]; simp
        rwa [this]
      -- Classify each `w ∈ B_*`: either direct changed `3 w`-rule in `W'`, or `2 • w ≈
      -- l_w ∈ I`.
      have hclass : ∀ w ∈ B_star,
          (∃ y ∈ W', y ≠ w ∧ DigitArrow W' B.P₁₃ 3 (10 * B.r₁₃) w y) ∨
          (∃ l ∈ I, 2 • w - l ∈ ballOn B.P₁₃ B.r₁₃) := by
        intro w hw
        obtain ⟨T, hT, hsize, ht⟩ := hleft w hw Y hYI hYcard
        rcases test_on_neighbours hs hunif h0W hWV hV_iso h0_not_iso hBW hB_iso hI_iso
            hV_eq hdisj_IW (hT.trans hYI) hcov hEdom hEP B hiso3 hR13 hsize hw ht with
          ⟨m, hmc, hmW, hmne, hmerr⟩ | ⟨a, haW, b, hbI, herr, _⟩ | ⟨b, hbI, herr, _⟩
        · left
          exact arrow_of_changed_multiset hmc (fun z hz => hWW' (hmW z hz)) hmne
            (ballOn_mono Subset.rfl (by omega) hmerr)
        · by_cases hbJ₂ : b ∈ J₂
          · left
            let m : Multiset H := a ::ₘ b ::ₘ 0 ::ₘ 0
            have hmc : m.card = 3 := by simp [m]
            have hmW' : ∀ z ∈ m, z ∈ W' := fun z hz => by
              simp only [m, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact hWW' haW
              · exact Finset.mem_union_right _ hbJ₂
              · exact hWW' h0W
            have hmne : m ≠ Multiset.replicate 3 w := fun heq => by
              have h0m : (0 : H) ∈ m := by simp [m]
              rw [heq] at h0m
              exact h0_not_iso ((Multiset.mem_replicate.mp h0m).2 ▸ hB_iso hw)
            have hmerr : 3 • w - m.sum ∈ ballOn B.P₁₃ (10 * B.r₁₃) := by
              have : m.sum = a + b := by simp [m]
              rw [this]; exact ballOn_mono Subset.rfl (by omega) herr
            exact arrow_of_changed_multiset hmc hmW' hmne hmerr
          · by_cases haw : a = w
            · right
              rw [haw] at herr
              refine ⟨b, hbI, ?_⟩
              have heq : 3 • w - (w + b) = 2 • w - b := by
                rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]; abel
              rwa [heq] at herr
            · left
              have hbVW' : b ∈ V \ W' := Finset.mem_sdiff.mpr ⟨by
                rw [hV_eq]; exact Finset.mem_union_right _ hbI,
                fun h => by
                  rcases Finset.mem_union.mp h with hW | hJ
                  · exact Finset.disjoint_left.mp hdisj_IW hbI hW
                  · exact hbJ₂ hJ⟩
              obtain ⟨u, huc, huW, huerr⟩ := hexp2 b hbVW'
              let m : Multiset H := a ::ₘ u
              have hmc : m.card = 3 := by simp [m, huc]
              have hmW' : ∀ z ∈ m, z ∈ W' := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h
                · exact hWW' haW
                · exact hWW' (huW z h)
              have hmne : m ≠ Multiset.replicate 3 w := fun heq => by
                have ham : a ∈ m := Multiset.mem_cons_self _ _
                rw [heq] at ham
                exact haw (Multiset.mem_replicate.mp ham).2
              have hmerr : 3 • w - m.sum ∈ ballOn B.P₁₃ (10 * B.r₁₃) := by
                have hae := add_mem_ballOn herr huerr
                rw [show 3 • w - (a + b) + (b - u.sum) = 3 • w - (a ::ₘ u).sum by
                  rw [Multiset.sum_cons]; abel] at hae
                exact ballOn_mono Subset.rfl (by omega) hae
              exact arrow_of_changed_multiset hmc hmW' hmne hmerr
        · left
          by_cases hbJ₂ : b ∈ J₂
          · let m : Multiset H := b ::ₘ 0 ::ₘ 0 ::ₘ 0
            have hmc : m.card = 3 := by simp [m]
            have hmW' : ∀ z ∈ m, z ∈ W' := fun z hz => by
              simp only [m, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact Finset.mem_union_right _ hbJ₂
              · exact hWW' h0W
              · exact hWW' h0W
            have hmne : m ≠ Multiset.replicate 3 w := fun heq => by
              have h0m : (0 : H) ∈ m := by simp [m]
              rw [heq] at h0m
              exact h0_not_iso ((Multiset.mem_replicate.mp h0m).2 ▸ hB_iso hw)
            have hmerr : 3 • w - m.sum ∈ ballOn B.P₁₃ (10 * B.r₁₃) := by
              have : m.sum = b := by simp [m]
              rw [this]; exact ballOn_mono Subset.rfl (by omega) herr
            exact arrow_of_changed_multiset hmc hmW' hmne hmerr
          · have hbVW' : b ∈ V \ W' := Finset.mem_sdiff.mpr ⟨by
              rw [hV_eq]; exact Finset.mem_union_right _ hbI,
              fun h => by
                rcases Finset.mem_union.mp h with hW | hJ
                · exact Finset.disjoint_left.mp hdisj_IW hbI hW
                · exact hbJ₂ hJ⟩
            obtain ⟨u, huc, huW, huerr⟩ := hexp2 b hbVW'
            let m : Multiset H := 0 ::ₘ u
            have hmc : m.card = 3 := by simp [m, huc]
            have hmW' : ∀ z ∈ m, z ∈ W' := fun z hz => by
              rcases Multiset.mem_cons.mp hz with rfl | h
              · exact hWW' h0W
              · exact hWW' (huW z h)
            have hmne : m ≠ Multiset.replicate 3 w := fun heq => by
              have h0m : (0 : H) ∈ m := Multiset.mem_cons_self _ _
              rw [heq] at h0m
              exact h0_not_iso ((Multiset.mem_replicate.mp h0m).2 ▸ hB_iso hw)
            have hmerr : 3 • w - m.sum ∈ ballOn B.P₁₃ (10 * B.r₁₃) := by
              have hae := add_mem_ballOn herr huerr
              rw [show 3 • w - b + (b - u.sum) = 3 • w - (0 ::ₘ u).sum by
                rw [Multiset.sum_cons, zero_add]; abel] at hae
              exact ballOn_mono Subset.rfl (by omega) hae
            exact arrow_of_changed_multiset hmc hmW' hmne hmerr
      open scoped Classical in
      let S₆ := B_star.filter fun w => ¬ ∃ y ∈ W', y ≠ w ∧
        DigitArrow W' B.P₁₃ 3 (10 * B.r₁₃) w y
      have hS₆_card : S₆.card ≤ min B_star.card I.card := by
        refine le_min (Finset.card_le_card (Finset.filter_subset _ _)) ?_
        exact card_le_of_near_multiples B h9P hh (by decide) (by decide)
          (Finset.filter_subset _ _) hB_iso hV_iso hiso hR13 fun w hw =>
          (hclass w (Finset.mem_filter.mp hw).1).resolve_left (Finset.mem_filter.mp hw).2
      open scoped Classical in
      let k : H → ℕ := fun w => if w ∈ S₆ then 6 else 3
      refine ⟨W', R₀, k, hWW', hW'V, hR₀W', Finset.mem_union_left _ h0D, hW'sdiff, hR₀card,
        fun w => by dsimp only [k]; split_ifs <;> decide,
        fun w => by dsimp only [k]; split_ifs <;> decide, ?_, ?_⟩
      · intro w hw
        by_cases hw6 : w ∈ S₆
        · obtain ⟨l, hlI, hwl⟩ := (hclass w hw).resolve_left (Finset.mem_filter.mp hw6).2
          obtain ⟨y, hyW', hne, harr⟩ :=
            hexpand_rule W' 2 hWW' hW'V (Or.inl rfl) hexp2 w hw l hlI hwl
          refine ⟨y, hne, hyW', ?_⟩
          simpa only [k, hw6, ↓reduceIte] using harr
        · have hW_mem : ∃ y ∈ W', y ≠ w ∧ DigitArrow W' B.P₁₃ 3 (10 *
            B.r₁₃) w y := by
            by_contra hno
            exact hw6 (Finset.mem_filter.mpr ⟨hw, hno⟩)
          obtain ⟨y, hyW', hne, harr⟩ := hW_mem
          refine ⟨y, hne, hyW', ?_⟩
          simpa only [k, hw6, ↓reduceIte] using harr
      · have hlog6 : Real.log 6 ≤ 2 * Real.log 3 := by
          have : (6 : ℝ) ≤ 3 ^ 2 := by norm_num
          have hlog := Real.log_le_log (by norm_num) this
          rwa [Real.log_pow] at hlog
        have hsum_le : ∑ w ∈ B_star, Real.log (k w : ℝ) ≤
            ∑ w ∈ B_star, (Real.log 3 + if w ∈ S₆ then Real.log 3 else 0) := by
          refine Finset.sum_le_sum fun w _ => ?_
          dsimp only [k]
          split_ifs
          · push_cast; linarith
          · push_cast; linarith
        refine hsum_le.trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
          show B_star.filter (fun w => w ∈ S₆) = S₆ by
            ext w; simp only [Finset.mem_filter, S₆, and_self_left],
          Finset.sum_const, nsmul_eq_mul, ← add_mul]
        have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        have hle : (B_star.card : ℝ) + (S₆.card : ℝ) ≤
            ((B_star.card + min B_star.card I.card : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_left hS₆_card B_star.card
        exact mul_le_mul_of_nonneg_right hle hlog3
    · let Y := J₂ \ J₃
      have hYJ₂ : Y ⊆ J₂ := Finset.sdiff_subset
      have hYI : Y ⊆ I := hYJ₂.trans (Finset.filter_subset _ _)
      have hYcard : s / h ≤ Y.card := by
        have hpart : Y.card + J₃.card = J₂.card := Finset.card_sdiff_add_card_eq_card hJ₃J₂
        omega
      let W' := W ∪ J₃
      let R₀ := D ∪ J₃
      have hWW' : W ⊆ W' := Finset.subset_union_left
      have hW'V : W' ⊆ V := Finset.union_subset hWV ((Finset.filter_subset _ _).trans
        (by rw [hV_eq]; exact Finset.subset_union_right))
      have hR₀W' : R₀ ⊆ W' := Finset.union_subset (hDW.trans hWW') Finset.subset_union_right
      have hW'sdiff : W' \ R₀ = B_star := by
        ext x
        simp only [W', R₀, hW_eq, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨(hxB | hxD) | hxJ, hnot⟩
          · exact hxB
          · exact (hnot (Or.inl hxD)).elim
          · exact (hnot (Or.inr hxJ)).elim
        · intro hxB
          refine ⟨Or.inl (Or.inl hxB), ?_⟩
          rintro (hxD | hxJ)
          · exact Finset.disjoint_left.mp hdisj_BD hxB hxD
          · exact Finset.disjoint_left.mp hdisj_IW (Finset.filter_subset _ _ hxJ) (hBW hxB)
      have hR₀card : R₀.card ≤ D.card + 2 * (s / h) :=
        (Finset.card_union_le D J₃).trans (by omega)
      have hexp3 : ∀ x ∈ V \ W', ∃ u : Multiset H, u.card = 3 ∧ (∀ z ∈ u, z ∈ W) ∧
          x - u.sum ∈ ballOn B.P₁₃ (2 * B.r₁₃) := by
        intro x hx
        obtain ⟨hxV, hxnot⟩ := Finset.mem_sdiff.mp hx
        have hxW : x ∉ W := fun h => hxnot (Finset.mem_union_left _ h)
        have hxJ₃ : x ∉ J₃ := fun h => hxnot (Finset.mem_union_right _ h)
        have hxI : x ∈ I := by rw [hV_eq, Finset.mem_union] at hxV; exact hxV.resolve_left hxW
        have hxWWW : x ∈ W + W + W + ballOn B.P₁₃ (2 * B.r₁₃) :=
          Classical.byContradiction fun h => hxJ₃ (Finset.mem_filter.mpr ⟨hxI, h⟩)
        obtain ⟨abc, habc, e, he, hx_eq⟩ := Finset.mem_add.mp hxWWW
        obtain ⟨ab, hab, u₃, hu₃, rfl⟩ := Finset.mem_add.mp habc
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp hab
        refine ⟨u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0, by simp, fun z hz => by
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
          rcases hz with rfl | rfl | rfl <;> assumption, ?_⟩
        have : x - (u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0).sum =
          e := by rw [← hx_eq]; simp [add_assoc]
        rwa [this]
      have hclass : ∀ w ∈ B_star,
          (∃ y ∈ W', y ≠ w ∧ DigitArrow W' B.P₁₃ 3 (10 * B.r₁₃) w y) ∨
          (∃ l ∈ I, 3 • w - l ∈ ballOn B.P₁₃ B.r₁₃) := by
        intro w hw
        obtain ⟨T, hT, hsize, ht⟩ := hleft w hw Y hYI hYcard
        rcases test_on_neighbours hs hunif h0W hWV hV_iso h0_not_iso hBW hB_iso hI_iso
            hV_eq hdisj_IW (hT.trans hYI) hcov hEdom hEP B hiso3 hR13 hsize hw ht with
          ⟨m, hmc, hmW, hmne, hmerr⟩ | ⟨_, _, _, _, _, y, hyT, hy2⟩ | ⟨b, hbI, herr, _⟩
        · left
          exact arrow_of_changed_multiset hmc (fun z hz => hWW' (hmW z hz)) hmne
            (ballOn_mono Subset.rfl (by omega) hmerr)
        · exact ((Finset.mem_filter.mp (hYJ₂ (hT hyT))).2 hy2).elim
        · exact Or.inr ⟨b, hbI, herr⟩
      open scoped Classical in
      let S₉ := B_star.filter fun w => ¬ ∃ y ∈ W', y ≠ w ∧
        DigitArrow W' B.P₁₃ 3 (10 * B.r₁₃) w y
      have hS₉_card : S₉.card ≤ min B_star.card I.card := by
        refine le_min (Finset.card_le_card (Finset.filter_subset _ _)) ?_
        exact card_le_of_near_multiples B h9P hh (by decide) (by decide)
          (Finset.filter_subset _ _) hB_iso hV_iso hiso hR13 fun w hw =>
          (hclass w (Finset.mem_filter.mp hw).1).resolve_left (Finset.mem_filter.mp hw).2
      open scoped Classical in
      let k : H → ℕ := fun w => if w ∈ S₉ then 9 else 3
      refine ⟨W', R₀, k, hWW', hW'V, hR₀W', Finset.mem_union_left _ h0D, hW'sdiff, hR₀card,
        fun w => by dsimp only [k]; split_ifs <;> decide,
        fun w => by dsimp only [k]; split_ifs <;> decide, ?_, ?_⟩
      · intro w hw
        by_cases hw9 : w ∈ S₉
        · obtain ⟨l, hlI, hwl⟩ := (hclass w hw).resolve_left (Finset.mem_filter.mp hw9).2
          obtain ⟨y, hyW', hne, harr⟩ :=
            hexpand_rule W' 3 hWW' hW'V (Or.inr rfl) hexp3 w hw l hlI hwl
          refine ⟨y, hne, hyW', ?_⟩
          simpa only [k, hw9, ↓reduceIte] using harr
        · have hW_mem : ∃ y ∈ W', y ≠ w ∧ DigitArrow W' B.P₁₃ 3 (10 *
            B.r₁₃) w y := by
            by_contra hno
            exact hw9 (Finset.mem_filter.mpr ⟨hw, hno⟩)
          obtain ⟨y, hyW', hne, harr⟩ := hW_mem
          refine ⟨y, hne, hyW', ?_⟩
          simpa only [k, hw9, ↓reduceIte] using harr
      · have hlog9 : Real.log 9 = 2 * Real.log 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
        have hsum_le : ∑ w ∈ B_star, Real.log (k w : ℝ) ≤
            ∑ w ∈ B_star, (Real.log 3 + if w ∈ S₉ then Real.log 3 else 0) := by
          refine Finset.sum_le_sum fun w _ => ?_
          dsimp only [k]
          split_ifs
          · push_cast; linarith
          · push_cast; linarith
        refine hsum_le.trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
          show B_star.filter (fun w => w ∈ S₉) = S₉ by
            ext w; simp only [Finset.mem_filter, S₉, and_self_left],
          Finset.sum_const, nsmul_eq_mul, ← add_mul]
        have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        have hle : (B_star.card : ℝ) + (S₉.card : ℝ) ≤
            ((B_star.card + min B_star.card I.card : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_left hS₉_card B_star.card
        exact mul_le_mul_of_nonneg_right hle hlog3

end TripleSums
