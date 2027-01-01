/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.OccupiedPairs

/-!
We select a triple of letters with the required representations and obtain a rule for a looped
letter. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise

/-! ### Pure power-of-two dyadic scale thresholds -/

section DyadicScales

end DyadicScales

/-! ### Successive applications of short-sum matching -/

section Peeling

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Single-step peeling of an isolated variable `y ∈ V_iso` from `h + y - s.sum ∈ ballOn P r`.
Outside the exceptional set `X` given by `MatchesOn`, either `y ∈ s` (match: `y` cancels
identically from `s` with zero error growth) or `y` misses (leaving a submultiset `w ≤ s` with
`w.card + 2 ≤ n`, `h - w.sum ∈ ballOn Q R`, and `y - (s - w).sum ∈ ballOn Q (2 * R)`). -/
lemma peel_one {V P Q : Finset G} {qMax r n : ℕ} {h y : G} {X : Finset G} {s : Multiset G}
    (hmatch : ∀ y' ∈ V, ∀ s' : Multiset G, s'.card = n → (∀ a ∈ s', a ∈ V) →
      h + y' - s'.sum ∈ ballOn P r →
      (∃ x ∈ X, y' - x ∈ ballOn Q (2 * r + qMax + 1)) ∨
      (∃ a ∈ s', y' - a ∈ ballOn Q (2 * r + qMax + 1)) ∨
      (∃ w ≤ s', w.card + 2 ≤ n ∧ h - w.sum ∈ ballOn Q (2 * r + qMax + 1)))
    (hPQ : P ⊆ Q)
    (hyV : y ∈ V)
    (hy_iso : ∀ z ∈ V, z ≠ y → y - z ∉ ballOn Q (2 * r + qMax + 1))
    (hnoX : ∀ x ∈ X, y - x ∉ ballOn Q (2 * r + qMax + 1))
    (hscard : s.card = n) (hssub : ∀ a ∈ s, a ∈ V)
    (herr : h + y - s.sum ∈ ballOn P r) :
    ∃ (w d_out : Multiset G) (matched : Bool),
      s = w + d_out ∧
      h - w.sum ∈ ballOn Q (2 * r + qMax + 1) ∧
      (if matched then d_out = {y}
       else 2 ≤ d_out.card ∧ y - d_out.sum ∈ ballOn Q (2 * (2 * r + qMax + 1))) := by
  let R := 2 * r + qMax + 1
  rcases hmatch y hyV s hscard hssub herr with
    ⟨x, hxX, hyx⟩ | ⟨a, ha_s, hya⟩ | ⟨w, hws, hwcard, hhw⟩
  · exact (hnoX x hxX hyx).elim
  · have hya_eq : y = a := Classical.byContradiction fun hne =>
      hy_iso a (hssub a ha_s) (Ne.symm hne) hya
    subst hya_eq
    refine ⟨s.erase y, {y}, true, ?_, ?_, rfl⟩
    · rw [add_comm, Multiset.singleton_add, Multiset.cons_erase ha_s]
    · have hsum_s : s.sum = y + (s.erase y).sum := by
        conv_lhs => rw [← Multiset.cons_erase ha_s]
        rw [Multiset.sum_cons]
      rw [hsum_s, show h + y - (y + (s.erase y).sum) = h - (s.erase y).sum by abel] at herr
      exact ballOn_mono hPQ (by omega) herr
  · refine ⟨w, s - w, false, (add_tsub_cancel_of_le hws).symm, hhw, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · have hcard := congrArg Multiset.card (add_tsub_cancel_of_le hws)
      rw [Multiset.card_add] at hcard
      omega
    · have hsum_s : s.sum = w.sum + (s - w).sum := by
        rw [← Multiset.sum_add, add_tsub_cancel_of_le hws]
      have hballOn_mem : h + y - s.sum ∈ ballOn Q R :=
        ballOn_mono hPQ (by omega) herr
      have hsub := sub_mem_ballOn hballOn_mem hhw
      rw [hsum_s, show h + y - (w.sum + (s - w).sum) - (h - w.sum) = y - (s - w).sum by abel,
        ← two_mul] at hsub
      exact hsub

/-- Sequential 3-step choice of `(y₁, y₂, y₃) ∈
  Y₁ × Y₂ × Y₃` avoiding a bounded-degree
forbidden relation `forb` and all `MatchingBalls` exceptional sets at `hbase ∈ 3 • V`. -/
lemma exists_good_triple {V E V_iso Y₁ Y₂ Y₃ : Finset G} {rE d R_star forbidden : ℕ}
    (B : MatchingBalls V E rE d)
    (h0V : 0 ∈ V) (hV_iso : V_iso ⊆ V)
    (hY₁ : Y₁ ⊆ V_iso) (hY₂ : Y₂ ⊆ V_iso) (hY₃ : Y₃ ⊆ V_iso)
    (hiso : ∀ x ∈ V_iso, ∀ y ∈ V, y ≠ x → x - y ∉ ballOn B.P₃ (2 * R_star))
    (hR : B.r₁₃ ≤ R_star)
    (forb : G → G → Prop) [DecidableRel forb]
    (hforb : ∀ y ∈ V_iso, (Y₂.filter (forb y)).card ≤ forbidden ∧
      (Y₃.filter (forb y)).card ≤ forbidden)
    (hcard₁ : 5 * (10 * d ^ 5 + 1) ^ 4 < Y₁.card)
    (hcard₂ : forbidden + 6 * (12 * d ^ 6 + 1) ^ 5 < Y₂.card)
    (hcard₃ : 2 * forbidden + (14 * d ^ 7 + 1) ^ 6 < Y₃.card)
    (base : G) (hbase : base ∈ 3 • V) :
    ∃ (y₁ y₂ y₃ : G), y₁ ∈ Y₁ ∧ y₂ ∈ Y₂ ∧ y₃ ∈ Y₃ ∧
      ¬ forb y₁ y₂ ∧ ¬ forb y₁ y₃ ∧ ¬ forb y₂ y₃ ∧
      ∀ s : Multiset G, s.card = 6 → (∀ a ∈ s, a ∈ V) →
        base + y₁ + y₂ + y₃ - s.sum ∈ ballOn E (10 * rE) →
        ∃ (s₃ d₁ d₂ d₃ : Multiset G) (m₁ m₂ m₃ : Bool),
          s = s₃ + d₁ + d₂ + d₃ ∧
          base - s₃.sum ∈ ballOn B.P₁₃ B.r₁₃ ∧
          (if m₁ then d₁ = {y₁} else 2 ≤ d₁.card ∧
            y₁ - d₁.sum ∈ ballOn B.P₁₃ (2 * B.r₁₃)) ∧
          (if m₂ then d₂ = {y₂} else 2 ≤ d₂.card ∧
            y₂ - d₂.sum ∈ ballOn B.P₁₃ (2 * B.r₁₃)) ∧
          (if m₃ then d₃ = {y₃} else 2 ≤ d₃.card ∧
            y₃ - d₃.sum ∈ ballOn B.P₁₃ (2 * B.r₁₃)) := by
  have h0_mem : ∀ k : ℕ, (0 : G) ∈ k • V := fun k => by
    have := sum_mem_nsmul_of_mem (h := k) (u := fun _ => (0 : G)) (fun _ => h0V)
    simpa using this
  have hsub_nsmul : ∀ a b : ℕ, a ≤ b → a • V ⊆ b • V := by
    intro a b hab x hx
    rw [show b = (b - a) + a by omega, add_nsmul]
    simpa using Finset.add_mem_add (h0_mem (b - a)) hx
  have hr11_le : B.r₁₁ ≤ B.r₁₂ := by have := B.eq_r12; omega
  have hr12_le : B.r₁₂ ≤ B.r₁₃ := by have := B.eq_r13; omega
  have hP11_13 : B.P₁₁ ⊆ B.P₁₃ := B.sub_11.trans B.sub_12
  have hP13_3 : B.P₁₃ ⊆ B.P₃ := B.sub_13.trans (B.sub_2a.trans B.sub_2b)
  -- isolation at any radius ≤ 2 * R_star on P₁₁, P₁₂, P₁₃.
  have hiso_sub : ∀ {P : Finset G} {r : ℕ}, P ⊆ B.P₃ → r ≤ 2 * R_star →
      ∀ x ∈ V_iso, ∀ y ∈ V, y ≠ x → x - y ∉ ballOn P r :=
        fun hP hr x hx y hy hne h =>
    hiso x hx y hy hne (ballOn_mono hP hr h)
  have hsep_Y : ∀ {Y P : Finset G} {r : ℕ}, Y ⊆ V_iso → P ⊆ B.P₃ → r ≤ R_star →
      ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ - y₂ ∈ ballOn P (2 * r) → y₁ = y₂ := by
    intro Y P r hY hP hr y₁ hy₁ y₂ hy₂ hdiff
    by_contra hne
    exact hiso_sub hP (by omega) y₁ (hY hy₁) y₂ (hV_iso (hY hy₂)) (Ne.symm hne) hdiff
  -- pick y₁ ∈ Y₁ avoiding X₃(base, n) for all n ≤ 4.
  have hbaseFive : base ∈ 5 • V := hsub_nsmul 3 5 (by decide) hbase
  have hmatch3 : ∀ n : Fin 5, ∃ X : Finset G, X.card ≤ (10 * d ^ 5 + 1) ^ 4 ∧
      ∀ y ∈ V, ∀ s : Multiset G, s.card = n.val → (∀ a ∈ s, a ∈ V) →
        base + y - s.sum ∈ ballOn B.P₁₂ (2 * B.r₁₂) →
        (∃ x ∈ X, y - x ∈ ballOn B.P₁₃ B.r₁₃) ∨
        (∃ a ∈ s, y - a ∈ ballOn B.P₁₃ B.r₁₃) ∨
        (∃ w ≤ s, w.card + 2 ≤ n.val ∧
          base - w.sum ∈ ballOn B.P₁₃ B.r₁₃) := by
    intro n
    obtain ⟨X, hXc, hXu⟩ := B.match13 base hbaseFive n.val (by omega)
    have hr13 : 2 * (2 * B.r₁₂) + 4 + 1 = B.r₁₃ := by rw [B.eq_r13]; ring
    refine ⟨X, ?_, fun y hy s hsc hss herr => ?_⟩
    · refine hXc.trans ?_
      have hd_eq : 2 * (5 * d ^ 5) + 1 = 10 * d ^ 5 + 1 := by ring
      rw [hd_eq]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · simpa only [hr13] using hXu y hy s hsc hss herr
  choose X₃ hX₃_card hX₃_use using hmatch3
  let bad₁ := Y₁.filter fun y => ∃ n : Fin 5, ∃ x ∈ X₃ n,
    y - x ∈ ballOn B.P₁₃ B.r₁₃
  have hbad₁_card : bad₁.card ≤ 5 * (10 * d ^ 5 + 1) ^ 4 := by
    have hsub : bad₁ ⊆ (Finset.univ : Finset (Fin 5)).biUnion fun n =>
        Y₁.filter fun y => ∃ x ∈ X₃ n, y - x ∈ ballOn B.P₁₃ B.r₁₃ := by
      intro y hy
      obtain ⟨hyY, n, x, hx, hdiff⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_univ n,
        Finset.mem_filter.mpr ⟨hyY, x, hx, hdiff⟩⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ n : Fin 5, (Y₁.filter fun y => ∃ x ∈ X₃ n,
      y - x ∈ ballOn B.P₁₃ B.r₁₃).card
        ≤ ∑ _n : Fin 5, (10 * d ^ 5 + 1) ^ 4 := Finset.sum_le_sum fun n _ =>
          (card_near_exceptional_le (hsep_Y hY₁ hP13_3 hR)).trans (hX₃_card n)
      _ = 5 * (10 * d ^ 5 + 1) ^ 4 := by simp
  have hgood₁_ne : (Y₁ \ bad₁).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Y₁ ⊆ bad₁ := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := (Finset.card_le_card hsub).trans hbad₁_card
    omega
  obtain ⟨y₁, hy₁_mem⟩ := hgood₁_ne
  obtain ⟨hy₁Y, hy₁_notbad⟩ := Finset.mem_sdiff.mp hy₁_mem
  have hy₁_noX : ∀ n : Fin 5, ∀ x ∈ X₃ n,
    y₁ - x ∉ ballOn B.P₁₃ B.r₁₃ := fun n x hx h =>
    hy₁_notbad (Finset.mem_filter.mpr ⟨hy₁Y, n, x, hx, h⟩)
  -- pick y₂ ∈ Y₂ avoiding `forb y₁` and X₂(base + y₁, n) for all n ≤ 5.
  have hh₁5 : base + y₁ ∈ 5 • V := by
    have hV_mem : base + y₁ ∈ 4 • V := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, add_nsmul, one_nsmul]
      exact Finset.add_mem_add hbase (hV_iso (hY₁ hy₁Y))
    exact hsub_nsmul 4 5 (by decide) hV_mem
  have hmatch2 : ∀ n : Fin 6, ∃ X : Finset G, X.card ≤ (12 * d ^ 6 + 1) ^ 5 ∧
      ∀ y ∈ V, ∀ s : Multiset G, s.card = n.val → (∀ a ∈ s, a ∈ V) →
        (base + y₁) + y - s.sum ∈ ballOn B.P₁₁ (2 * B.r₁₁) →
        (∃ x ∈ X, y - x ∈ ballOn B.P₁₂ B.r₁₂) ∨
        (∃ a ∈ s, y - a ∈ ballOn B.P₁₂ B.r₁₂) ∨
        (∃ w ≤ s, w.card + 2 ≤ n.val ∧
          (base + y₁) - w.sum ∈ ballOn B.P₁₂ B.r₁₂) := by
    intro n
    obtain ⟨X, hXc, hXu⟩ := B.match12 (base + y₁) hh₁5 n.val (by omega)
    have hr12 : 2 * (2 * B.r₁₁) + 5 + 1 = B.r₁₂ := by rw [B.eq_r12]; ring
    refine ⟨X, ?_, fun y hy s hsc hss herr => ?_⟩
    · refine hXc.trans ?_
      have hd_eq : 2 * (6 * d ^ 6) + 1 = 12 * d ^ 6 + 1 := by ring
      rw [hd_eq]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · simpa only [hr12] using hXu y hy s hsc hss herr
  choose X₂ hX₂_card hX₂_use using hmatch2
  let bad₂ := Y₂.filter (forb y₁) ∪
    Y₂.filter fun y => ∃ n : Fin 6, ∃ x ∈ X₂ n, y - x ∈ ballOn B.P₁₂ B.r₁₂
  have hbad₂_card : bad₂.card ≤ forbidden + 6 * (12 * d ^ 6 + 1) ^ 5 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (hforb y₁ (hY₁ hy₁Y)).1 ?_)
    have hsub : (Y₂.filter fun y => ∃ n : Fin 6, ∃ x ∈ X₂ n,
      y - x ∈ ballOn B.P₁₂ B.r₁₂) ⊆
        (Finset.univ : Finset (Fin 6)).biUnion fun n =>
          Y₂.filter fun y => ∃ x ∈ X₂ n, y - x ∈ ballOn B.P₁₂ B.r₁₂ := by
      intro y hy
      obtain ⟨hyY, n, x, hx, hdiff⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_univ n,
        Finset.mem_filter.mpr ⟨hyY, x, hx, hdiff⟩⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ n : Fin 6, (Y₂.filter fun y => ∃ x ∈ X₂ n,
      y - x ∈ ballOn B.P₁₂ B.r₁₂).card
        ≤ ∑ _n : Fin 6, (12 * d ^ 6 + 1) ^ 5 := Finset.sum_le_sum fun n _ =>
          (card_near_exceptional_le (hsep_Y hY₂ (B.sub_12.trans hP13_3) (hr12_le.trans hR))).trans
            (hX₂_card n)
      _ = 6 * (12 * d ^ 6 + 1) ^ 5 := by simp
  have hgood₂_ne : (Y₂ \ bad₂).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).trans hbad₂_card
    omega
  obtain ⟨y₂, hy₂_mem⟩ := hgood₂_ne
  obtain ⟨hy₂Y, hy₂_notbad⟩ := Finset.mem_sdiff.mp hy₂_mem
  have hnf12 : ¬ forb y₁ y₂ := fun h =>
    hy₂_notbad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy₂Y, h⟩))
  have hy₂_noX : ∀ n : Fin 6, ∀ x ∈ X₂ n,
    y₂ - x ∉ ballOn B.P₁₂ B.r₁₂ := fun n x hx h =>
    hy₂_notbad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₂Y, n, x, hx, h⟩))
  -- pick y₃ ∈ Y₃ avoiding `forb y₁`, `forb y₂`, and X₁(base + y₁ + y₂, 6).
  have hh₂5 : base + y₁ + y₂ ∈ 5 • V := by
    have hV_mem : base + y₁ ∈ 4 • V := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, add_nsmul, one_nsmul]
      exact Finset.add_mem_add hbase (hV_iso (hY₁ hy₁Y))
    rw [show (5 : ℕ) = 4 + 1 by rfl, add_nsmul, one_nsmul]
    exact Finset.add_mem_add hV_mem (hV_iso (hY₂ hy₂Y))
  obtain ⟨X₁, hX₁_card, hX₁_use⟩ := B.match11 (base + y₁ + y₂) hh₂5 6 le_rfl
  have hr11 : 2 * (10 * rE) + 6 + 1 = B.r₁₁ := by rw [B.eq_r11]; ring
  have hX₁_card' : X₁.card ≤ (14 * d ^ 7 + 1) ^ 6 := by
    simpa only [show 2 * (7 * d ^ 7) + 1 = 14 * d ^ 7 + 1 by ring] using hX₁_card
  let bad₃ := (Y₃.filter (forb y₁) ∪ Y₃.filter (forb y₂)) ∪
    Y₃.filter fun y => ∃ x ∈ X₁, y - x ∈ ballOn B.P₁₁ B.r₁₁
  have hbad₃_card : bad₃.card ≤ 2 * forbidden + (14 * d ^ 7 + 1) ^ 6 := by
    have hu1 := Finset.card_union_le (Y₃.filter (forb y₁) ∪ Y₃.filter (forb y₂))
      (Y₃.filter fun y => ∃ x ∈ X₁, y - x ∈ ballOn B.P₁₁ B.r₁₁)
    have hu2 := Finset.card_union_le (Y₃.filter (forb y₁)) (Y₃.filter (forb y₂))
    have hxc : (Y₃.filter fun y => ∃ x ∈ X₁,
      y - x ∈ ballOn B.P₁₁ B.r₁₁).card ≤
        (14 * d ^ 7 + 1) ^ 6 :=
      (card_near_exceptional_le
        (hsep_Y hY₃ (hP11_13.trans hP13_3) (hr11_le.trans (hr12_le.trans hR)))).trans hX₁_card'
    have hf1 := (hforb y₁ (hY₁ hy₁Y)).2
    have hf2 := (hforb y₂ (hY₂ hy₂Y)).2
    dsimp only [bad₃]
    omega
  have hgood₃_ne : (Y₃ \ bad₃).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).trans hbad₃_card
    omega
  obtain ⟨y₃, hy₃_mem⟩ := hgood₃_ne
  obtain ⟨hy₃Y, hy₃_notbad⟩ := Finset.mem_sdiff.mp hy₃_mem
  have hnf13 : ¬ forb y₁ y₃ := fun h =>
    hy₃_notbad (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hy₃Y, h⟩)))
  have hnf23 : ¬ forb y₂ y₃ := fun h =>
    hy₃_notbad (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₃Y, h⟩)))
  have hy₃_noX : ∀ x ∈ X₁, y₃ - x ∉ ballOn B.P₁₁ B.r₁₁ := fun x hx h =>
    hy₃_notbad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₃Y, x, hx, h⟩))
  -- Now run the 3 sequential peels on any 6-letter multiset `s`.
  refine ⟨y₁, y₂, y₃, hy₁Y, hy₂Y, hy₃Y, hnf12, hnf13, hnf23, ?_⟩
  intro s hscard hssub herr
  -- Peel y₃ using B.match11
  obtain ⟨s₁, d₃, m₃, hs_eq1, hs₁_err, hd₃⟩ :=
    peel_one hX₁_use B.sub_E (hV_iso (hY₃ hy₃Y))
    (hiso_sub (hP11_13.trans hP13_3) (by rw [hr11]; omega) y₃ (hY₃ hy₃Y))
    (by simpa only [hr11] using hy₃_noX) hscard hssub herr
  rw [hr11] at hs₁_err hd₃
  have hs₁_sub : ∀ a ∈ s₁, a ∈ V := fun a ha =>
    hssub a (by rw [hs_eq1]; exact Multiset.mem_add.mpr (Or.inl ha))
  have hs₁_card_le : s₁.card ≤ 5 := by
    have hc := congrArg Multiset.card hs_eq1
    rw [Multiset.card_add] at hc
    cases m₃
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd₃; omega
    · simp only [↓reduceIte] at hd₃; rw [hd₃, Multiset.card_singleton] at hc; omega
  -- Peel y₂ using B.match12
  let n₂ : Fin 6 := ⟨s₁.card, by omega⟩
  have hs₁_err2 : (base + y₁) + y₂ - s₁.sum ∈ ballOn B.P₁₁ (2 * B.r₁₁) :=
    ballOn_mono Subset.rfl (by omega) hs₁_err
  have hX₂_use' : ∀ y' ∈ V, ∀ s' : Multiset G, s'.card = n₂.val →
    (∀ a ∈ s', a ∈ V) →
      (base + y₁) + y' - s'.sum ∈ ballOn B.P₁₁ (2 * B.r₁₁) →
      (∃ x ∈ X₂ n₂, y' - x ∈ ballOn B.P₁₂ (2 * (2 * B.r₁₁) + 5 + 1)) ∨
      (∃ a ∈ s', y' - a ∈ ballOn B.P₁₂ (2 * (2 * B.r₁₁) + 5 + 1)) ∨
      (∃ w ≤ s', w.card + 2 ≤ n₂.val ∧
        (base + y₁) - w.sum ∈ ballOn B.P₁₂ (2 * (2 * B.r₁₁) + 5 + 1)) := by
    have hr12 : 2 * (2 * B.r₁₁) + 5 + 1 = B.r₁₂ := by rw [B.eq_r12]; ring
    simpa only [hr12] using hX₂_use n₂
  have hr12 : 2 * (2 * B.r₁₁) + 5 + 1 = B.r₁₂ := by rw [B.eq_r12]; ring
  obtain ⟨s₂, d₂, m₂, hs_eq2, hs₂_err, hd₂⟩ :=
    peel_one hX₂_use' B.sub_11 (hV_iso (hY₂ hy₂Y))
    (hiso_sub (B.sub_12.trans hP13_3) (by rw [hr12]; omega) y₂ (hY₂ hy₂Y))
    (by simpa only [hr12] using hy₂_noX n₂) rfl hs₁_sub hs₁_err2
  rw [hr12] at hs₂_err hd₂
  have hs₂_sub : ∀ a ∈ s₂, a ∈ V := fun a ha =>
    hs₁_sub a (by rw [hs_eq2]; exact Multiset.mem_add.mpr (Or.inl ha))
  have hs₂_card_le : s₂.card ≤ 4 := by
    have hc := congrArg Multiset.card hs_eq2
    rw [Multiset.card_add] at hc
    cases m₂
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd₂; omega
    · simp only [↓reduceIte] at hd₂; rw [hd₂, Multiset.card_singleton] at hc; omega
  -- Peel y₁ using B.match13
  let n₃ : Fin 5 := ⟨s₂.card, by omega⟩
  have hs₂_err3 : base + y₁ - s₂.sum ∈ ballOn B.P₁₂ (2 * B.r₁₂) :=
    ballOn_mono Subset.rfl (by omega) hs₂_err
  have hr13 : 2 * (2 * B.r₁₂) + 4 + 1 = B.r₁₃ := by rw [B.eq_r13]; ring
  have hX₃_use' : ∀ y' ∈ V, ∀ s' : Multiset G, s'.card = n₃.val →
    (∀ a ∈ s', a ∈ V) →
      base + y' - s'.sum ∈ ballOn B.P₁₂ (2 * B.r₁₂) →
      (∃ x ∈ X₃ n₃, y' - x ∈ ballOn B.P₁₃ (2 * (2 * B.r₁₂) + 4 + 1)) ∨
      (∃ a ∈ s', y' - a ∈ ballOn B.P₁₃ (2 * (2 * B.r₁₂) + 4 + 1)) ∨
      (∃ w ≤ s', w.card + 2 ≤ n₃.val ∧
        base - w.sum ∈ ballOn B.P₁₃ (2 * (2 * B.r₁₂) + 4 + 1)) := by
    simpa only [hr13] using hX₃_use n₃
  obtain ⟨s₃, d₁, m₁, hs_eq3, hs₃_err, hd₁⟩ :=
    peel_one hX₃_use' B.sub_12 (hV_iso (hY₁ hy₁Y))
    (hiso_sub hP13_3 (by rw [hr13]; omega) y₁ (hY₁ hy₁Y))
    (by simpa only [hr13] using hy₁_noX n₃) rfl hs₂_sub hs₂_err3
  rw [hr13] at hs₃_err hd₁
  refine ⟨s₃, d₁, d₂, d₃, m₁, m₂, m₃, ?_, hs₃_err, hd₁, ?_, ?_⟩
  · rw [hs_eq1, hs_eq2, hs_eq3]
  · cases m₂
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd₂ ⊢
      exact ⟨hd₂.1, ballOn_mono B.sub_12 (by omega) hd₂.2⟩
    · simpa using hd₂
  · cases m₃
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd₃ ⊢
      exact ⟨hd₃.1, ballOn_mono hP11_13 (by omega) hd₃.2⟩
    · simpa using hd₃

/-- 5-rule for any looped vertex (`v ∈ V_iso`, `2 • v ∈ A + ballOn E rE`) having strictly more
than `(14 * d ^ 7 + 1) ^ 6` occupied neighbors in `V_iso`. -/
lemma five_rule_of_looped {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]
    {A V E V_iso : Finset H} {rE d R_star s : ℕ} (hs : 1 ≤ s)
    (hunif : Uniform A 3 2)
    (h0V : 0 ∈ V) (hV_iso : V_iso ⊆ V) (h0_not_iso : 0 ∉ V_iso)
    (hcov : ∀ x ∈ A, ∃ u ∈ V, ∃ v ∈ V, x - (u + v) ∈ ballOn E rE)
    (hEdom : 2 * Real.log ((ballOn E (20 * s * rE)).card : ℝ) <
      ((20 * s : ℕ) : ℝ) * Real.log (3 / 2 : ℝ))
    (hEP : Real.log ((ballOn E (3 * (20 * s) * rE)).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ))
    (B : MatchingBalls V E rE d)
    (hiso : ∀ x ∈ V_iso, ∀ y ∈ V, y ≠ x → x - y ∉ ballOn B.P₃ (2 * R_star))
    (hR : B.r₁₁ ≤ R_star)
    {v : H} (hv : v ∈ V_iso)
    (hloop : ∃ x ∈ A, (v + v) - x ∈ ballOn E rE)
    (hdeg : (14 * d ^ 7 + 1) ^ 6 <
      (V_iso.filter fun y => ∃ x ∈ A, (v + y) - x ∈ ballOn E rE).card) :
    ∃ y ∈ V, y ≠ v ∧ DigitArrow V B.P₁₁ 5 B.r₁₁ v y := by
  have h5v : 5 • v ∈ 5 • V := Finset.nsmul_mem_nsmul (hV_iso hv)
  obtain ⟨X, hXc, hXu⟩ := B.match11 (5 • v) h5v 6 le_rfl
  have hr11 : 2 * (10 * rE) + 6 + 1 = B.r₁₁ := by rw [B.eq_r11]; ring
  have hXc' : X.card ≤ (14 * d ^ 7 + 1) ^ 6 := by
    simpa only [show 2 * (7 * d ^ 7) + 1 = 14 * d ^ 7 + 1 by ring] using hXc
  let Nv := V_iso.filter fun y => ∃ x ∈ A, (v + y) - x ∈ ballOn E rE
  have hP11_3 : B.P₁₁ ⊆ B.P₃ :=
    B.sub_11.trans (B.sub_12.trans (B.sub_13.trans (B.sub_2a.trans B.sub_2b)))
  have hsep : ∀ y₁ ∈ Nv, ∀ y₂ ∈ Nv,
    y₁ - y₂ ∈ ballOn B.P₁₁ (2 * B.r₁₁) → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ hdiff
    by_contra hne
    exact hiso y₁ (Finset.mem_filter.mp hy₁).1 y₂ (hV_iso (Finset.mem_filter.mp hy₂).1)
      (Ne.symm hne) (ballOn_mono hP11_3 (by omega) hdiff)
  have hbad : (Nv.filter fun y => ∃ x ∈ X, y - x ∈ ballOn B.P₁₁ B.r₁₁).card ≤
      (14 * d ^ 7 + 1) ^ 6 :=
    (card_near_exceptional_le hsep).trans hXc'
  have hgood_ne : (Nv \ Nv.filter fun y => ∃ x ∈ X,
    y - x ∈ ballOn B.P₁₁ B.r₁₁).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).trans hbad
    dsimp only [Nv] at this
    omega
  obtain ⟨y, hy_mem⟩ := hgood_ne
  obtain ⟨hyNv, hy_notbad⟩ := Finset.mem_sdiff.mp hy_mem
  obtain ⟨hy_iso, x₃, hx₃A, hx₃E⟩ := Finset.mem_filter.mp hyNv
  obtain ⟨x₁, hx₁A, hx₁E⟩ := hloop
  have hy_noX : ∀ x ∈ X, y - x ∉ ballOn B.P₁₁ B.r₁₁ := fun x hx h =>
    hy_notbad (Finset.mem_filter.mpr ⟨hyNv, x, hx, h⟩)
  let t : Fin 3 → H := ![v + v, v + v, v + y]
  have htVV : ∀ i : Fin 3, t i ∈ V + V := by
    intro i; fin_cases i
    · exact Finset.add_mem_add (hV_iso hv) (hV_iso hv)
    · exact Finset.add_mem_add (hV_iso hv) (hV_iso hv)
    · exact Finset.add_mem_add (hV_iso hv) (hV_iso hy_iso)
  have htocc : ∀ i : Fin 3, ∃ x ∈ A, x - t i ∈ ballOn E rE := by
    intro i; fin_cases i
    · exact ⟨x₁, hx₁A, ballOn_sub_symm hx₁E⟩
    · exact ⟨x₁, hx₁A, ballOn_sub_symm hx₁E⟩
    · exact ⟨x₃, hx₃A, ballOn_sub_symm hx₃E⟩
  obtain ⟨a, b, habV, hbag_ne, herr⟩ :=
    triple_pair_exchange hs hunif hcov hEdom hEP t htVV htocc
  let s_out : Multiset H := a 0 ::ₘ b 0 ::ₘ a 1 ::ₘ b 1 ::ₘ a 2 ::ₘ b 2 ::ₘ 0
  have hs_card : s_out.card = 6 := by simp [s_out]
  have hs_sub : ∀ z ∈ s_out, z ∈ V := by
    intro z hz
    simp only [s_out, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (habV 0).1
    · exact (habV 0).2
    · exact (habV 1).1
    · exact (habV 1).2
    · exact (habV 2).1
    · exact (habV 2).2
  have hs_err : 5 • v + y - s_out.sum ∈ ballOn E (10 * rE) := by
    have hsum_t : ∑ i : Fin 3, t i = 5 • v + y := by
      rw [Fin.sum_univ_three]; dsimp only [t]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have : (5 : ℕ) • v = v + v + v + v + v := by
        simp only [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 by rfl, add_nsmul, one_nsmul]
      rw [this]; abel
    have hsum_ab : ∑ i : Fin 3, (a i + b i) = s_out.sum := by
      rw [Fin.sum_univ_three]
      simp only [s_out, Multiset.sum_cons, Multiset.sum_zero, add_zero]
      abel
    rw [hsum_t, hsum_ab] at herr
    exact ballOn_mono Subset.rfl (by omega) herr
  obtain ⟨w, d_out, matched, hs_eq, hw_err, hd_out⟩ := peel_one hXu B.sub_E (hV_iso hy_iso)
    (fun z hz hne h => hiso y hy_iso z hz hne (ballOn_mono hP11_3 (by rw [hr11]; omega) h))
    (by simpa only [hr11] using hy_noX) hs_card hs_sub hs_err
  rw [hr11] at hw_err hd_out
  have hw_sub : ∀ z ∈ w, z ∈ V := fun z hz =>
    hs_sub z (by rw [hs_eq]; exact Multiset.mem_add.mpr (Or.inl hz))
  cases matched
  · simp only [Bool.false_eq_true, ↓reduceIte] at hd_out
    have hw_card : w.card ≤ 4 := by
      have hc := congrArg Multiset.card hs_eq
      rw [Multiset.card_add] at hc
      omega
    let w' : Multiset H := w + Multiset.replicate (5 - w.card) 0
    have hw'_card : w'.card = 5 := by simp [w']; omega
    have hw'_sub : ∀ z ∈ w', z ∈ V := by
      intro z hz
      rcases Multiset.mem_add.mp hz with h | h
      · exact hw_sub z h
      · rw [Multiset.mem_replicate.mp h |>.2]; exact h0V
    have hw'_sum : w'.sum = w.sum := by simp [w']
    have hw'_ne : w' ≠ Multiset.replicate 5 v := by
      intro heq
      have h0mem : (0 : H) ∈ w' :=
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      rw [heq] at h0mem
      exact h0_not_iso ((Multiset.mem_replicate.mp h0mem).2 ▸ hv)
    exact arrow_of_changed_multiset hw'_card hw'_sub hw'_ne (by rwa [hw'_sum])
  · simp only [↓reduceIte] at hd_out
    subst hd_out
    have hw_card : w.card = 5 := by
      have hc := congrArg Multiset.card hs_eq
      rw [Multiset.card_add, Multiset.card_singleton] at hc
      omega
    have hw_ne : w ≠ Multiset.replicate 5 v := by
      intro heq
      rw [heq] at hs_eq
      -- `s_out = {v, v, v, v, v, y}`, so the 3 output pairs must equal `{v + v, v + v, v + y}`.
      have hcnt_y : s_out.count y = (if y = v then 6 else 1) := by
        rw [hs_eq, Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton_self]
        by_cases hyv : y = v
        · simp [hyv]
        · simp [hyv, Ne.symm hyv]
      have hall_v_or_y : ∀ i : Fin 3, (a i = v ∨ a i = y) ∧ (b i = v ∨ b i = y) := by
        have hmem_vy : ∀ z ∈ s_out, z = v ∨ z = y := by
          intro z hz
          rw [hs_eq, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hz
          rcases hz with ⟨_, rfl⟩ | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        intro i; fin_cases i
        · exact ⟨hmem_vy _ (by simp [s_out]), hmem_vy _ (by simp [s_out])⟩
        · exact ⟨hmem_vy _ (by simp [s_out]), hmem_vy _ (by simp [s_out])⟩
        · exact ⟨hmem_vy _ (by simp [s_out]), hmem_vy _ (by simp [s_out])⟩
      have hsum_eq : (↑(List.ofFn fun i : Fin 3 =>
        a i + b i) : Multiset H) = ↑(List.ofFn t) := by
        by_cases hyv : y = v
        · subst hyv
          have ha_eq : ∀ i : Fin 3, a i = y := fun i => (hall_v_or_y i).1.elim id id
          have hb_eq : ∀ i : Fin 3, b i = y := fun i => (hall_v_or_y i).2.elim id id
          congr 1
          apply List.ext_getElem (by simp)
          intro i hallSpec _
          have hi3 : i < 3 := by simpa using hallSpec
          interval_cases i <;> simp [t, ha_eq, hb_eq]
        · -- Exactly one of the 6 entries `a 0, b 0, a 1, b 1, a 2, b 2` equals `y`;
          -- the other 5 equal `v`.
          have hc1 : s_out.count y = 1 := by simpa [hyv] using hcnt_y
          have hex_y : ∃ i : Fin 3, a i = y ∨ b i = y := by
            by_contra hall
            push Not at hall
            have hc0 : s_out.count y = 0 := by
              have hallSpec'' := hall 0; have hallSpec := hall 1; have hallSpec' := hall 2
              simp only [s_out, Multiset.count_cons, Multiset.count_zero,
                Ne.symm hallSpec''.1, Ne.symm hallSpec''.2, Ne.symm hallSpec.1, Ne.symm hallSpec.2,
                Ne.symm hallSpec'.1, Ne.symm hallSpec'.2, ↓reduceIte]
            omega
          obtain ⟨i₀, hi₀⟩ := hex_y
          have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
          have hother : ∀ j : Fin 3, j ≠ i₀ → a j = v ∧ b j = v := by
            intro j hne
            have hny : a j ≠ y ∧ b j ≠ y := by
              constructor <;> intro h <;>
              · have hge2 : 2 ≤ s_out.count y := by
                  rcases hfin3 i₀ with rfl | rfl | rfl <;>
                    rcases hfin3 j with rfl | rfl | rfl <;>
                    try exact absurd rfl hne
                  all_goals
                    rcases hi₀ with hi | hi <;>
                    (simp only [s_out, Multiset.count_cons, Multiset.count_zero];
                      rw [hi, h]; simp only [↓reduceIte]; omega)
                omega
            exact ⟨(hall_v_or_y j).1.resolve_right hny.1, (hall_v_or_y j).2.resolve_right hny.2⟩
          have hi₀_sum : a i₀ + b i₀ = v + y := by
            rcases hi₀ with ha | hb
            · have hb_ne : b i₀ ≠ y := by
                intro hb
                have hge2 : 2 ≤ s_out.count y := by
                  rcases hfin3 i₀ with rfl | rfl | rfl <;>
                    (simp only [s_out, Multiset.count_cons, Multiset.count_zero];
                      rw [ha, hb]; simp only [↓reduceIte]; omega)
                omega
              rw [ha, (hall_v_or_y i₀).2.resolve_right hb_ne, add_comm]
            · have ha_ne : a i₀ ≠ y := by
                intro ha
                have hge2 : 2 ≤ s_out.count y := by
                  rcases hfin3 i₀ with rfl | rfl | rfl <;>
                    (simp only [s_out, Multiset.count_cons, Multiset.count_zero];
                      rw [ha, hb]; simp only [↓reduceIte]; omega)
                omega
              rw [(hall_v_or_y i₀).1.resolve_right ha_ne, hb]
          rcases hfin3 i₀ with rfl | rfl | rfl
          · have hotherSpec := hother 1 (by decide); have hallSpec' := hother 2 (by decide)
            change (↑(List.ofFn fun i : Fin 3 => a i + b i) : Multiset H) = ↑(List.ofFn t)
            simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
              t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons]
            rw [hi₀_sum, hotherSpec.1, hotherSpec.2, hallSpec'.1, hallSpec'.2]
            rw [← Multiset.cons_coe, ← Multiset.cons_coe, ← Multiset.cons_coe,
              ← Multiset.cons_coe, ← Multiset.cons_coe, ← Multiset.cons_coe]
            rw [Multiset.cons_swap (v + y) (v + v), Multiset.cons_swap (v + y) (v + v)]
          · have hotherSpec := hother 0 (by decide); have hallSpec' := hother 2 (by decide)
            change (↑(List.ofFn fun i : Fin 3 => a i + b i) : Multiset H) = ↑(List.ofFn t)
            simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
              t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons]
            rw [hi₀_sum, hotherSpec.1, hotherSpec.2, hallSpec'.1, hallSpec'.2]
            rw [← Multiset.cons_coe, ← Multiset.cons_coe, ← Multiset.cons_coe,
              ← Multiset.cons_coe, ← Multiset.cons_coe, ← Multiset.cons_coe]
            rw [Multiset.cons_swap (v + y) (v + v)]
          · have hotherSpec := hother 0 (by decide); have hallSpec := hother 1 (by decide)
            change (↑(List.ofFn fun i : Fin 3 => a i + b i) : Multiset H) = ↑(List.ofFn t)
            simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
              t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons]
            rw [hi₀_sum, hotherSpec.1, hotherSpec.2, hallSpec.1, hallSpec.2]
      exact hbag_ne hsum_eq
    exact arrow_of_changed_multiset hw_card hw_sub hw_ne hw_err

end Peeling

end TripleSums
