/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Tactic
public import TripleSums.Basic

/-!
Ambient neighbourhoods cover the relevant induced subgraphs. We deduce the restriction on three
competing neighbourhoods. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset

/-! ### Proposition 2.4: Deterministic 3-way nonedge rigidity from relation splitting -/

/-- A 3-edge perfect matching on six vertices `a, b, c, y₁, y₂,
  y₃` in relation `adj`, distinct
from the input matching `{{a, y₁}, {b, y₂}, {c, y₃}}`. -/
def HasAlternativeMatching {α : Type*} (adj : α → α → Prop)
    (a b c y₁ y₂ y₃ : α) : Prop :=
  ∃ (p₁ q₁ p₂ q₂ p₃ q₃ : α),
    adj p₁ q₁ ∧ adj p₂ q₂ ∧ adj p₃ q₃ ∧
    ({p₁, q₁, p₂, q₂, p₃, q₃} : Multiset α) = {a, b, c, y₁, y₂, y₃} ∧
    ({({p₁, q₁} : Multiset α), {p₂, q₂}, {p₃, q₃}} : Multiset (Multiset α)) ≠
      {{a, y₁}, {b, y₂}, {c, y₃}}

private lemma exists_mem_sdiff_of_card_lt {α : Type*}
    {S T : Finset α} (h : T.card < S.card) : ∃ x ∈ S, x ∉ T := by
  classical
  have hne : (S \ T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩

/-- Proposition 2.4 (`det_three_way_rigidity`): deterministic 3-way nonedge rigidity on `K = {v
∈ V : |N_E(v)| > 10 Δ₂}` from a symmetric edge relation `E` and symmetric reflexive
bounded-degree conflict relation `C`. -/
theorem det_three_way_rigidity
    {α : Type*} [DecidableEq α]
    (V : Finset α)
    (E C : α → α → Prop) [DecidableRel E] [DecidableRel C]
    (hEsym : ∀ u ∈ V, ∀ v ∈ V, E u v → E v u)
    (hCsym : ∀ u ∈ V, ∀ v ∈ V, C u v → C v u)
    (hCrefl : ∀ u ∈ V, C u u)
    (Δ₂ : ℕ) (hCdeg : ∀ u ∈ V, (nbhdIn V C u).card ≤ Δ₂)
    (hmatch : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ y₁ ∈ V, ∀ y₂ ∈ V, ∀ y₃ ∈ V,
      E a y₁ → E b y₂ → E c y₃ →
      ¬ C a b → ¬ C a c → ¬ C a y₁ → ¬ C a y₂ → ¬ C a y₃ →
      ¬ C b c → ¬ C b y₁ → ¬ C b y₂ → ¬ C b y₃ →
      ¬ C c y₁ → ¬ C c y₂ → ¬ C c y₃ →
      ¬ C y₁ y₂ → ¬ C y₁ y₃ → ¬ C y₂ y₃ →
      HasAlternativeMatching (fun u v => E u v ∨ C u v) a b c y₁ y₂ y₃) :
    let adj : α → α → Prop := fun u v => E u v ∨ C u v
    let K : Finset α := V.filter fun v => 10 * Δ₂ < (nbhdIn V E v).card
    ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a ≠ b → a ≠ c → b ≠ c →
      ¬ adj a b → ¬ adj a c → ¬ adj b c →
      24 * Δ₂ < (symmDiff (nbhdIn V adj a) (nbhdIn V adj b)).card →
      (nbhdIn V adj c \
        (nbhdIn V adj a ∪ nbhdIn V adj b)).card ≤ 24 * Δ₂ := by
  intro adj K
  let _ : DecidableRel adj := fun u v => inferInstanceAs (Decidable (E u v ∨ C u v))
  -- Core asymmetric step assuming `12 * Δ₂ < (N(a) \ N(b)).card`.
  have hcore : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K,
      ¬ adj a b → ¬ adj a c → ¬ adj b c →
      12 * Δ₂ < (nbhdIn V adj a \ nbhdIn V adj b).card →
      (nbhdIn V adj c \
        (nbhdIn V adj a ∪ nbhdIn V adj b)).card ≤ 24 * Δ₂ := by
    intro a haK b hbK c hcK hnab hnac hnbc hdiff
    by_contra hbig
    push Not at hbig
    have haV : a ∈ V := (Finset.mem_filter.mp haK).1
    have hbV : b ∈ V := (Finset.mem_filter.mp hbK).1
    have hcV : c ∈ V := (Finset.mem_filter.mp hcK).1
    have hbEdeg : 10 * Δ₂ < (nbhdIn V E b).card := (Finset.mem_filter.mp hbK).2
    have hncab : ¬ C a b := fun h => hnab (Or.inr h)
    have hncac : ¬ C a c := fun h => hnac (Or.inr h)
    have hncbc : ¬ C b c := fun h => hnbc (Or.inr h)
    -- pick `y₁ ∈ N_adj(a) \ N_adj(b)` avoiding `N_C(a) ∪ N_C(b) ∪ N_C(c)`.
    let T₁ := nbhdIn V C a ∪ nbhdIn V C b ∪ nbhdIn V C c
    have hT₁_card : T₁.card ≤ 3 * Δ₂ := by
      have hcardT₁_le : T₁.card ≤ (nbhdIn V C a).card + (nbhdIn V C b).card +
          (nbhdIn V C c).card :=
        (Finset.card_union_le (nbhdIn V C a ∪ nbhdIn V C b)
          (nbhdIn V C c)).trans
          (Nat.add_le_add_right
            (Finset.card_union_le (nbhdIn V C a) (nbhdIn V C b)) _)
      have := hCdeg a haV; have := hCdeg b hbV; have := hCdeg c hcV; omega
    obtain ⟨y₁, hy₁_mem, hy₁_notT₁⟩ :=
      exists_mem_sdiff_of_card_lt (by omega : T₁.card < (nbhdIn V adj a \
        nbhdIn V adj b).card)
    have hy₁V : y₁ ∈ V := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy₁_mem).1).1
    have hy₁_adja : adj a y₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy₁_mem).1).2
    have hy₁_nadjb : ¬ adj b y₁ := fun h =>
      (Finset.mem_sdiff.mp hy₁_mem).2 (Finset.mem_filter.mpr ⟨hy₁V, h⟩)
    have hnc_ay1 : ¬ C a y₁ := fun h =>
      hy₁_notT₁ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy₁V, h⟩)))
    have hnc_by1 : ¬ C b y₁ := fun h =>
      hy₁_notT₁ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₁V, h⟩)))
    have hnc_cy1 : ¬ C c y₁ := fun h =>
      hy₁_notT₁ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₁V, h⟩))
    have hEay1 : E a y₁ := hy₁_adja.resolve_right hnc_ay1
    -- pick `y₃ ∈ N_adj(c) \ (N_adj(a) ∪ N_adj(b))` avoiding `T₁ ∪ N_C(y₁)`.
    let T₃ := T₁ ∪ nbhdIn V C y₁
    have hT₃_card : T₃.card ≤ 4 * Δ₂ := by
      have hcardT₃_le : T₃.card ≤ T₁.card + (nbhdIn V C y₁).card :=
        Finset.card_union_le T₁ (nbhdIn V C y₁)
      have := hCdeg y₁ hy₁V; omega
    obtain ⟨y₃, hy₃_mem, hy₃_notT₃⟩ :=
      exists_mem_sdiff_of_card_lt (by omega : T₃.card < (nbhdIn V adj c \
        (nbhdIn V adj a ∪ nbhdIn V adj b)).card)
    have hy₃V : y₃ ∈ V := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy₃_mem).1).1
    have hy₃_adjc : adj c y₃ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy₃_mem).1).2
    have hy₃_not_ab := (Finset.mem_sdiff.mp hy₃_mem).2
    have hy₃_nadja : ¬ adj a y₃ := fun h =>
      hy₃_not_ab (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy₃V, h⟩))
    have hy₃_nadjb : ¬ adj b y₃ := fun h =>
      hy₃_not_ab (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₃V, h⟩))
    have hnc_ay3 : ¬ C a y₃ := fun h =>
      hy₃_notT₃ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy₃V, h⟩))))
    have hnc_by3 : ¬ C b y₃ := fun h =>
      hy₃_notT₃ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₃V, h⟩))))
    have hnc_cy3 : ¬ C c y₃ := fun h =>
      hy₃_notT₃ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₃V, h⟩)))
    have hnc_y1y3 : ¬ C y₁ y₃ := fun h =>
      hy₃_notT₃ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₃V, h⟩))
    have hEcy3 : E c y₃ := hy₃_adjc.resolve_right hnc_cy3
    -- pick `y₂ ∈ N_E(b)` avoiding `T₃ ∪ N_C(y₃)`.
    let T₂ := T₃ ∪ nbhdIn V C y₃
    have hT₂_card : T₂.card ≤ 5 * Δ₂ := by
      have hcardT₂_le : T₂.card ≤ T₃.card + (nbhdIn V C y₃).card :=
        Finset.card_union_le T₃ (nbhdIn V C y₃)
      have := hCdeg y₃ hy₃V; omega
    obtain ⟨y₂, hy₂_mem, hy₂_notT₂⟩ :=
      exists_mem_sdiff_of_card_lt (by omega : T₂.card < (nbhdIn V E b).card)
    have hy₂V : y₂ ∈ V := (Finset.mem_filter.mp hy₂_mem).1
    have hEby2 : E b y₂ := (Finset.mem_filter.mp hy₂_mem).2
    have hnc_ay2 : ¬ C a y₂ := fun h =>
      hy₂_notT₂ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy₂V, h⟩)))))
    have hnc_by2 : ¬ C b y₂ := fun h =>
      hy₂_notT₂ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₂V, h⟩)))))
    have hnc_cy2 : ¬ C c y₂ := fun h =>
      hy₂_notT₂ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₂V, h⟩))))
    have hnc_y1y2 : ¬ C y₁ y₂ := fun h =>
      hy₂_notT₂ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₂V, h⟩)))
    have hnc_y3y2 : ¬ C y₃ y₂ := fun h =>
      hy₂_notT₂ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₂V, h⟩))
    have hnc_y2y3 : ¬ C y₂ y₃ := fun h => hnc_y3y2 (hCsym y₂ hy₂V y₃ hy₃V h)
    -- obtain alternative matching and derive contradiction from non-adjacencies.
    obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, hadj1, hadj2, hadj3, hmult, hne_match⟩ :=
      hmatch a haV b hbV c hcV y₁ hy₁V y₂ hy₂V y₃ hy₃V hEay1 hEby2 hEcy3
        hncab hncac hnc_ay1 hnc_ay2 hnc_ay3 hncbc hnc_by1 hnc_by2 hnc_by3
        hnc_cy1 hnc_cy2 hnc_cy3 hnc_y1y2 hnc_y1y3 hnc_y2y3
    -- All 6 vertices are pairwise distinct (by reflexivity of `C`).
    have hne : ∀ u ∈ V, ∀ v ∈ V, ¬ C u v → u ≠ v := fun u hu v _ hnc heq =>
      hnc (heq ▸ hCrefl u hu)
    have hadj_sym : ∀ u ∈ V, ∀ v ∈ V, adj u v → adj v u := fun u hu v hv h =>
      h.elim (fun he => Or.inl (hEsym u hu v hv he)) (fun hc => Or.inr (hCsym u hu v hv hc))
    have hne_ab := hne a haV b hbV hncab
    have hne_ac := hne a haV c hcV hncac
    have hne_ay1 := hne a haV y₁ hy₁V hnc_ay1
    have hne_ay2 := hne a haV y₂ hy₂V hnc_ay2
    have hne_ay3 := hne a haV y₃ hy₃V hnc_ay3
    have hne_bc := hne b hbV c hcV hncbc
    have hne_by1 := hne b hbV y₁ hy₁V hnc_by1
    have hne_by2 := hne b hbV y₂ hy₂V hnc_by2
    have hne_by3 := hne b hbV y₃ hy₃V hnc_by3
    have hne_cy1 := hne c hcV y₁ hy₁V hnc_cy1
    have hne_cy2 := hne c hcV y₂ hy₂V hnc_cy2
    have hne_cy3 := hne c hcV y₃ hy₃V hnc_cy3
    have hne_y1y2 := hne y₁ hy₁V y₂ hy₂V hnc_y1y2
    have hne_y1y3 := hne y₁ hy₁V y₃ hy₃V hnc_y1y3
    have hne_y2y3 := hne y₂ hy₂V y₃ hy₃V hnc_y2y3
    -- Every element of `{a, b, c}` has count 1 in `{a, b, c, y₁, y₂, y₃}` and cannot be
    -- matched
    -- to another element of `{a, b, c}`, so each pair `(pᵢ, qᵢ)` contains at most one of
    -- `a, b, c`,
    -- hence exactly one of `a, b, c` and one of `y₁, y₂, y₃`.
    let S_in : Finset α := {a, b, c}
    have hno_in_in : ∀ u ∈ S_in, ∀ v ∈ S_in, u ≠ v → ¬ adj u v := by
      intro u hu v hv huv hadj
      simp only [S_in, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at huv hadj
      · exact huv rfl
      · exact hnab hadj
      · exact hnac hadj
      · exact hnab (hadj_sym b hbV a haV hadj)
      · exact huv rfl
      · exact hnbc hadj
      · exact hnac (hadj_sym c hcV a haV hadj)
      · exact hnbc (hadj_sym c hcV b hbV hadj)
      · exact huv rfl
    -- Every vertex of the 6-multiset has count 1.
    have hnodup : ({a, b, c, y₁, y₂, y₃} : Multiset α).Nodup := by
      simp [Multiset.insert_eq_cons, hne_ab, hne_ac, hne_ay1, hne_ay2, hne_ay3,
        hne_bc, hne_by1, hne_by2, hne_by3, hne_cy1, hne_cy2, hne_cy3,
        hne_y1y2, hne_y1y3, hne_y2y3]
    have hnodup_pq : ({p₁, q₁, p₂, q₂, p₃, q₃} : Multiset α).Nodup := hmult ▸ hnodup
    have hpair_ne : p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧ p₃ ≠ q₃ := by
      simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
        Multiset.mem_singleton, not_or] at hnodup_pq
      exact ⟨hnodup_pq.1.1, hnodup_pq.2.2.1.1, hnodup_pq.2.2.2.2.1⟩
    -- Count how many elements of `S_in` appear in each pair.
    have hpair_le1 : ∀ u v : α, u ≠ v → adj u v →
        (if u ∈ S_in then 1 else 0) + (if v ∈ S_in then 1 else 0) ≤ 1 := by
      intro u v huv hadj
      split_ifs with hu hv
      · exact (hno_in_in u hu v hv huv hadj).elim
      · omega
      · omega
      · omega
    have hfilt_cons : ∀ (x : α) (s : Multiset α),
        ((x ::ₘ s).filter (· ∈ S_in)).card =
          (if x ∈ S_in then 1 else 0) + (s.filter (· ∈ S_in)).card := by
      intro x s
      rw [Multiset.filter_cons]
      split_ifs <;> simp [add_comm]
    have hfilt_sing : ∀ (x : α),
        (({x} : Multiset α).filter (· ∈ S_in)).card = if x ∈ S_in then 1 else 0 := by
      intro x
      rw [Multiset.filter_singleton]
      split_ifs <;> simp
    have hsum_in : (if p₁ ∈ S_in then 1 else 0) + (if q₁ ∈ S_in then 1 else 0) +
        ((if p₂ ∈ S_in then 1 else 0) + (if q₂ ∈ S_in then 1 else 0)) +
        ((if p₃ ∈ S_in then 1 else 0) + (if q₃ ∈ S_in then 1 else 0)) = 3 := by
      have hfilt := congrArg (fun s : Multiset α => (s.filter (· ∈ S_in)).card) hmult
      have hrhs : (({a, b, c, y₁, y₂, y₃} : Multiset α).filter (· ∈ S_in)).card = 3 := by
        have haS : a ∈ S_in := by simp [S_in]
        have hbS : b ∈ S_in := by simp [S_in]
        have hcS : c ∈ S_in := by simp [S_in]
        have hy1S : y₁ ∉ S_in := by
          simp [S_in, hne_ay1.symm, hne_by1.symm, hne_cy1.symm]
        have hy2S : y₂ ∉ S_in := by
          simp [S_in, hne_ay2.symm, hne_by2.symm, hne_cy2.symm]
        have hy3S : y₃ ∉ S_in := by
          simp [S_in, hne_ay3.symm, hne_by3.symm, hne_cy3.symm]
        simp only [Multiset.insert_eq_cons]
        rw [hfilt_cons, hfilt_cons, hfilt_cons, hfilt_cons, hfilt_cons, hfilt_sing]
        simp [haS, hbS, hcS, hy1S, hy2S, hy3S]
      rw [hrhs] at hfilt
      simp only [Multiset.insert_eq_cons] at hfilt
      rw [hfilt_cons, hfilt_cons, hfilt_cons, hfilt_cons, hfilt_cons, hfilt_sing] at hfilt
      omega
    -- Each pair has exactly one element in `S_in` and one element in `{y₁, y₂, y₃}`.
    have hcardT₁_le := hpair_le1 p₁ q₁ hpair_ne.1 hadj1
    have hpairSpec := hpair_le1 p₂ q₂ hpair_ne.2.1 hadj2
    have hpairSpec' := hpair_le1 p₃ q₃ hpair_ne.2.2 hadj3
    -- Express each unordered pair `{pᵢ, qᵢ}` as `{uᵢ, wᵢ}` with `uᵢ ∈ S_in`, `wᵢ
    -- ∈ {y₁, y₂, y₃}`,
    -- and `adj uᵢ wᵢ`.
    have hmem_all : ∀ x ∈ ({p₁, q₁, p₂, q₂, p₃, q₃} : Multiset α),
        x ∈ S_in ∨ x = y₁ ∨ x = y₂ ∨ x = y₃ := by
      intro x hx
      rw [hmult] at hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S_in]
    have horient : ∀ u v : α, adj u v →
        (u ∈ S_in ∨ u = y₁ ∨ u = y₂ ∨ u = y₃) →
        (v ∈ S_in ∨ v = y₁ ∨ v = y₂ ∨ v = y₃) →
        (if u ∈ S_in then 1 else 0) + (if v ∈ S_in then 1 else 0) = 1 →
        ∃ s ∈ S_in, ∃ w, (w = y₁ ∨ w = y₂ ∨ w = y₃) ∧
          adj s w ∧ ({u, v} : Multiset α) = {s, w} := by
      intro u v hadj hu hv hcnt
      by_cases huS : u ∈ S_in
      · have hvS : v ∉ S_in := by split_ifs at hcnt <;> omega
        exact ⟨u, huS, v, hv.resolve_left hvS, hadj, rfl⟩
      · have hvS : v ∈ S_in := by split_ifs at hcnt <;> omega
        have huV : u ∈ V := by
          rcases hu.resolve_left huS with rfl | rfl | rfl <;> assumption
        have hvV : v ∈ V := by
          simp only [S_in, Finset.mem_insert, Finset.mem_singleton] at hvS
          rcases hvS with rfl | rfl | rfl <;> assumption
        exact ⟨v, hvS, u, hu.resolve_left huS, hadj_sym u huV v hvV hadj,
          Multiset.pair_comm u v⟩
    obtain ⟨s₁, hs₁, w₁, hw₁, ha₁, heq1⟩ := horient p₁ q₁ hadj1
      (hmem_all p₁ (by simp)) (hmem_all q₁ (by simp)) (by omega)
    obtain ⟨s₂, hs₂, w₂, hw₂, ha₂, heq2⟩ := horient p₂ q₂ hadj2
      (hmem_all p₂ (by simp)) (hmem_all q₂ (by simp)) (by omega)
    obtain ⟨s₃, hs₃, w₃, hw₃, ha₃, heq3⟩ := horient p₃ q₃ hadj3
      (hmem_all p₃ (by simp)) (hmem_all q₃ (by simp)) (by omega)
    -- Every `{sᵢ, wᵢ}` is one of the 3 valid pairs; in fact the bijective matching between
    -- `{a, b, c}` and `{y₁, y₂, y₃}` is uniquely forced.
    have hmult' : ({s₁, w₁, s₂, w₂, s₃, w₃} : Multiset α) = {a,
      b, c, y₁, y₂, y₃} := by
      have hjoin : ({p₁, q₁, p₂, q₂, p₃, q₃} : Multiset α) =
          ({p₁, q₁} : Multiset α) + {p₂, q₂} + {p₃, q₃} := by
        ext z
        simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
          Multiset.count_singleton]
        ring
      have hjoin' : ({s₁, w₁, s₂, w₂, s₃, w₃} : Multiset α) =
          ({s₁, w₁} : Multiset α) + {s₂, w₂} + {s₃, w₃} := by
        ext z
        simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
          Multiset.count_singleton]
        ring
      rw [hjoin', ← heq1, ← heq2, ← heq3, ← hjoin, hmult]
    have hS_eq : ({s₁, s₂, s₃} : Multiset α) = {a, b, c} := by
      have hfilt := congrArg (fun s : Multiset α => s.filter (· ∈ S_in)) hmult'
      have hyS : ∀ w, (w = y₁ ∨ w = y₂ ∨ w = y₃) → w ∉ S_in := by
        rintro w (rfl | rfl | rfl) <;> simp [S_in, hne_ay1.symm, hne_by1.symm, hne_cy1.symm,
          hne_ay2.symm, hne_by2.symm, hne_cy2.symm, hne_ay3.symm, hne_by3.symm, hne_cy3.symm]
      have haS : a ∈ S_in := by simp [S_in]
      have hbS : b ∈ S_in := by simp [S_in]
      have hcS : c ∈ S_in := by simp [S_in]
      simpa [Multiset.insert_eq_cons, Multiset.filter_singleton,
        hs₁, hs₂, hs₃, hyS w₁ hw₁, hyS w₂ hw₂, hyS w₃ hw₃,
        haS, hbS, hcS, hyS y₁ (Or.inl rfl), hyS y₂ (Or.inr (Or.inl rfl)),
        hyS y₃ (Or.inr (Or.inr rfl))] using hfilt
    have hW_eq : ({w₁, w₂, w₃} : Multiset α) = {y₁, y₂, y₃} := by
      have hfilt := congrArg (fun s : Multiset α => s.filter (· ∉ S_in)) hmult'
      have hyS : ∀ w, (w = y₁ ∨ w = y₂ ∨ w = y₃) → w ∉ S_in := by
        rintro w (rfl | rfl | rfl) <;> simp [S_in, hne_ay1.symm, hne_by1.symm, hne_cy1.symm,
          hne_ay2.symm, hne_by2.symm, hne_cy2.symm, hne_ay3.symm, hne_by3.symm, hne_cy3.symm]
      have haS : a ∈ S_in := by simp [S_in]
      have hbS : b ∈ S_in := by simp [S_in]
      have hcS : c ∈ S_in := by simp [S_in]
      simpa [Multiset.insert_eq_cons, Multiset.filter_singleton,
        hs₁, hs₂, hs₃, hyS w₁ hw₁, hyS w₂ hw₂, hyS w₃ hw₃,
        haS, hbS, hcS, hyS y₁ (Or.inl rfl), hyS y₂ (Or.inr (Or.inl rfl)),
        hyS y₃ (Or.inr (Or.inr rfl))] using hfilt
    -- Each `(sᵢ, wᵢ)` is forced: `wᵢ = y₃ → sᵢ = c`; `sᵢ = b → wᵢ = y₂`;
    -- hence `sᵢ = a → wᵢ = y₁`.
    have hforce_y3 : ∀ s w, s ∈ S_in → adj s w → w = y₃ → s = c := by
      intro s w hs hadj rfl
      simp only [S_in, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact (hy₃_nadja hadj).elim
      · exact (hy₃_nadjb hadj).elim
      · rfl
    have hforce_b : ∀ w, (w = y₁ ∨ w = y₂ ∨ w = y₃) → adj b w → w = y₂ := by
      intro w hw hadj
      rcases hw with rfl | rfl | rfl
      · exact (hy₁_nadjb hadj).elim
      · rfl
      · exact (hy₃_nadjb hadj).elim
    -- Deduce that the set of three pairs `{sᵢ, wᵢ}` equals `{{a, y₁}, {b, y₂}, {c, y₃}}`.
    have hy3_mem : y₃ ∈ ({w₁, w₂, w₃} : Multiset α) := hW_eq ▸ by simp
    have hnodup_s : ({s₁, s₂, s₃} : Multiset α).Nodup := by
      rw [hS_eq]; simp [Multiset.insert_eq_cons, hne_ab, hne_ac, hne_bc]
    have hnodup_w : ({w₁, w₂, w₃} : Multiset α).Nodup := by
      rw [hW_eq]; simp [Multiset.insert_eq_cons, hne_y1y2, hne_y1y3, hne_y2y3]
    -- if the three pairs are reordered so pair 3 has `w = y₃`, pair 2 has `s = b`,
    -- then pair 1 is `(a, y₁)`.
    have hperm_eq : ∀ (u₁ v₁ u₂ v₂ u₃ v₃ : α),
        u₁ ∈ S_in → u₂ ∈ S_in → u₃ ∈ S_in →
        (v₁ = y₁ ∨ v₁ = y₂ ∨ v₁ = y₃) →
        (v₂ = y₁ ∨ v₂ = y₂ ∨ v₂ = y₃) →
        (v₃ = y₁ ∨ v₃ = y₂ ∨ v₃ = y₃) →
        adj u₁ v₁ → adj u₂ v₂ → adj u₃ v₃ →
        ({u₁, u₂, u₃} : Multiset α) = {a, b, c} →
        ({v₁, v₂, v₃} : Multiset α) = {y₁, y₂, y₃} →
        ({({u₁, v₁} : Multiset α), {u₂, v₂}, {u₃, v₃}} : Multiset (Multiset α)) =
          {{a, y₁}, {b, y₂}, {c, y₃}} := by
      intro u₁ v₁ u₂ v₂ u₃ v₃ hu₁ hu₂ hu₃ hv₁ hv₂ hv₃ ha1 ha2 ha3 hU hV
      -- First case-split on which of `v₁, v₂, v₃` equals `y₃`, then on which remaining
      -- `u` is `b`.
      have hpair_rem : ∀ (x₁ z₁ x₂ z₂ : α),
          x₁ ∈ S_in → x₂ ∈ S_in →
          (z₁ = y₁ ∨ z₁ = y₂ ∨ z₁ = y₃) → (z₂ = y₁ ∨
            z₂ = y₂ ∨ z₂ = y₃) →
          adj x₁ z₁ → adj x₂ z₂ →
          ({x₁, x₂} : Multiset α) = {a, b} →
          ({z₁, z₂} : Multiset α) = {y₁, y₂} →
          ({({x₁, z₁} : Multiset α), {x₂, z₂}} : Multiset (Multiset α)) =
            {{a, y₁}, {b, y₂}} := by
        intro x₁ z₁ x₂ z₂ _ _ hz1 hz2 hax1 hax2 hX hZ
        have hx1_mem : x₁ ∈ ({a, b} : Multiset α) := hX ▸ by simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx1_mem
        rcases hx1_mem with hx1_eq | hx1_eq
        · subst x₁
          have hx2_eq : x₂ = b := by
            have hc := congrArg (Multiset.count x₂) hX
            simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc
            by_contra hne
            split_ifs at hc <;> omega
          subst x₂
          have hz2_eq : z₂ = y₂ := hforce_b z₂ hz2 hax2
          subst z₂
          have hz1_eq : z₁ = y₁ := by
            have hc := congrArg (Multiset.count z₁) hZ
            simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc
            by_contra hne
            split_ifs at hc <;> omega
          subst z₁
          rfl
        · subst x₁
          have hx2_eq : x₂ = a := by
            have hc := congrArg (Multiset.count x₂) hX
            simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc
            by_contra hne
            split_ifs at hc <;> omega
          subst x₂
          have hz1_eq : z₁ = y₂ := hforce_b z₁ hz1 hax1
          subst z₁
          have hz2_eq : z₂ = y₁ := by
            have hc := congrArg (Multiset.count z₂) hZ
            simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc
            by_contra hne
            split_ifs at hc <;> omega
          subst z₂
          exact Multiset.pair_comm _ _
      have hy3_in : y₃ ∈ ({v₁, v₂, v₃} : Multiset α) := hV ▸ by simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy3_in
      rcases hy3_in with hv1_eq | hv2_eq | hv3_eq
      · have hv1_eq' : v₁ = y₃ := hv1_eq.symm
        subst v₁
        have hu1_c : u₁ = c := hforce_y3 u₁ y₃ hu₁ ha1 rfl
        subst u₁
        have hU' : ({u₂, u₃} : Multiset α) = {a, b} := by
          ext z; have hz := congrArg (Multiset.count z) hU
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
            at hz ⊢
          omega
        have hV' : ({v₂, v₃} : Multiset α) = {y₁, y₂} := by
          ext z; have hz := congrArg (Multiset.count z) hV
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
            at hz ⊢
          omega
        have hSecondThird := hpair_rem u₂ v₂ u₃ v₃ hu₂ hu₃ hv₂ hv₃ ha2 ha3 hU' hV'
        calc ({({c, y₃} : Multiset α), {u₂, v₂}, {u₃, v₃}} : Multiset (Multiset α))
            = ({c, y₃} : Multiset α) ::ₘ ({({u₂, v₂} : Multiset α), {u₃, v₃}}) := rfl
          _ = ({c, y₃} : Multiset α) ::ₘ {{a, y₁}, {b, y₂}} := by rw [hSecondThird]
          _ = {{a, y₁}, {b, y₂}, {c, y₃}} := by
              ext s
              simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
              ring
      · have hv2_eq' : v₂ = y₃ := hv2_eq.symm
        subst v₂
        have hu2_c : u₂ = c := hforce_y3 u₂ y₃ hu₂ ha2 rfl
        subst u₂
        have hU' : ({u₁, u₃} : Multiset α) = {a, b} := by
          ext z; have hz := congrArg (Multiset.count z) hU
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
            at hz ⊢
          omega
        have hV' : ({v₁, v₃} : Multiset α) = {y₁, y₂} := by
          ext z; have hz := congrArg (Multiset.count z) hV
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
            at hz ⊢
          omega
        have hFirstThird := hpair_rem u₁ v₁ u₃ v₃ hu₁ hu₃ hv₁ hv₃ ha1 ha3 hU' hV'
        calc ({({u₁, v₁} : Multiset α), {c, y₃}, {u₃, v₃}} : Multiset (Multiset α))
            = ({c, y₃} : Multiset α) ::ₘ ({({u₁, v₁} : Multiset α), {u₃, v₃}}) := by
              ext s
              simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
              ring
          _ = ({c, y₃} : Multiset α) ::ₘ {{a, y₁}, {b, y₂}} := by rw [hFirstThird]
          _ = {{a, y₁}, {b, y₂}, {c, y₃}} := by
              ext s
              simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
              ring
      · have hv3_eq' : v₃ = y₃ := hv3_eq.symm
        subst v₃
        have hu3_c : u₃ = c := hforce_y3 u₃ y₃ hu₃ ha3 rfl
        subst u₃
        have hU' : ({u₁, u₂} : Multiset α) = {a, b} := by
          ext z; have hz := congrArg (Multiset.count z) hU
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
            at hz ⊢
          omega
        have hV' : ({v₁, v₂} : Multiset α) = {y₁, y₂} := by
          ext z; have hz := congrArg (Multiset.count z) hV
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
            at hz ⊢
          omega
        have hFirstSecond := hpair_rem u₁ v₁ u₂ v₂ hu₁ hu₂ hv₁ hv₂ ha1 ha2 hU' hV'
        calc ({({u₁, v₁} : Multiset α), {u₂, v₂}, {c, y₃}} : Multiset (Multiset α))
            = ({c, y₃} : Multiset α) ::ₘ ({({u₁, v₁} : Multiset α), {u₂, v₂}}) := by
              ext s
              simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
              ring
          _ = ({c, y₃} : Multiset α) ::ₘ {{a, y₁}, {b, y₂}} := by rw [hFirstSecond]
          _ = {{a, y₁}, {b, y₂}, {c, y₃}} := by
              ext s
              simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
              ring
    apply hne_match
    rw [heq1, heq2, heq3]
    exact hperm_eq s₁ w₁ s₂ w₂ s₃ w₃ hs₁ hs₂ hs₃ hw₁
      hw₂ hw₃ ha₁ ha₂ ha₃ hS_eq hW_eq
  -- Deduce the symmetric version by splitting `symmDiff A B = (A \ B) ∪ (B \ A)`.
  intro a ha b hb c hc _ _ _ hnab hnac hnbc hsym_big
  have hsd_le : (symmDiff (nbhdIn V adj a) (nbhdIn V adj b)).card ≤
      (nbhdIn V adj a \ nbhdIn V adj b).card +
      (nbhdIn V adj b \ nbhdIn V adj a).card := by
    rw [symmDiff_def]
    exact Finset.card_union_le _ _
  by_cases hcardT₁_le : 12 * Δ₂ < (nbhdIn V adj a \ nbhdIn V adj b).card
  · exact hcore a ha b hb c hc hnab hnac hnbc hcardT₁_le
  · have hΔ₂_lt : 12 * Δ₂ < (nbhdIn V adj b \ nbhdIn V adj a).card := by omega
    have hadj_ba : ¬ adj b a := fun h => hnab (h.elim
      (fun he => Or.inl (hEsym b (Finset.mem_filter.mp hb).1 a (Finset.mem_filter.mp ha).1 he))
      (fun hc' => Or.inr (hCsym b (Finset.mem_filter.mp hb).1 a (Finset.mem_filter.mp ha).1 hc')))
    have hres := hcore b hb a ha c hc hadj_ba hnbc hnac hΔ₂_lt
    rwa [Finset.union_comm] at hres

end TripleSums
