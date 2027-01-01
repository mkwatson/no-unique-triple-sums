/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.SinglePoolMatching
public import TripleSums.TwoCoordinates

/-!
We bound the number of triples excluded by the short-sum matching conditions. (Section 5 of the
paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section Fin6Comb

/-- Pair index `0, 1, 2` for each of the `6` output slots `Fin 6`. -/
def pairOf (i : Fin 6) : Fin 3 := ⟨i.val / 2, by omega⟩

/-- Opposite slot inside the same pair for each `i : Fin 6`. -/
def oppOf (i : Fin 6) : Fin 6 :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩

lemma oppOf_ne (i : Fin 6) : oppOf i ≠ i := by fin_cases i <;> decide
lemma pairOf_oppOf (i : Fin 6) : pairOf (oppOf i) = pairOf i := by fin_cases i <;> decide
lemma oppOf_invol (i : Fin 6) : oppOf (oppOf i) = i := by fin_cases i <;> decide

lemma oppOf_mod_two_of_even {i : Fin 6} (h : i.val % 2 = 0) : (oppOf i).val % 2 ≠ 0 := by
  fin_cases i <;> simp_all [oppOf]

lemma oppOf_mod_two_of_odd {i : Fin 6} (h : i.val % 2 ≠ 0) : (oppOf i).val % 2 = 0 := by
  fin_cases i <;> simp_all [oppOf]

lemma eq_or_eq_oppOf_of_pairOf_eq {i j : Fin 6} (h : pairOf i = pairOf j) :
    i = j ∨ i = oppOf j := by
  fin_cases i <;> fin_cases j <;> simp_all [pairOf, oppOf]

lemma oppOf_eq_of_ne_of_pairOf_eq {i j : Fin 6} (hne : i ≠ j) (hp : pairOf i = pairOf j) :
    oppOf i = j :=
  ((eq_or_eq_oppOf_of_pairOf_eq hp.symm).resolve_left hne.symm).symm

/-- Six pairwise distinct elements of `Fin 6` exhaust `Fin 6`. -/
lemma fin6_exhaustive {i₁ i₂ i₃ i₄ j₁ j₂ : Fin 6} {S₄ : Finset (Fin 6)}
    (hS4 : S₄ = {j₁, j₂}) (hj12 : j₁ ≠ j₂)
    (hdisj : i₁ ∉ S₄ ∧ i₂ ∉ S₄ ∧ i₃ ∉ S₄ ∧ i₄ ∉ S₄ ∧
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧
        i₃ ≠ i₄) :
    ∀ k : Fin 6, k = i₁ ∨ k = i₂ ∨ k = i₃ ∨ k = i₄ ∨ k = j₁ ∨ k = j₂ := by
  have hi_ne_j : ∀ a, a ∉ S₄ → a ≠ j₁ ∧ a ≠ j₂ := fun a ha => by
    rw [hS4] at ha
    exact ⟨fun h => ha (h ▸ Finset.mem_insert_self _ _),
      fun h => ha (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  obtain ⟨h1j1, h1j2⟩ := hi_ne_j i₁ hdisj.1
  obtain ⟨h2j1, h2j2⟩ := hi_ne_j i₂ hdisj.2.1
  obtain ⟨h3j1, h3j2⟩ := hi_ne_j i₃ hdisj.2.2.1
  obtain ⟨h4j1, h4j2⟩ := hi_ne_j i₄ hdisj.2.2.2.1
  have hcardi₁_eq : ({i₁, i₂, i₃, i₄, j₁, j₂} : Finset (Fin 6)).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hj12]
    · simp [h4j1, h4j2]
    · simp [hdisj.2.2.2.2.2.2.2.2.2, h3j1, h3j2]
    · simp [hdisj.2.2.2.2.2.2.2.1, hdisj.2.2.2.2.2.2.2.2.1, h2j1, h2j2]
    · simp [hdisj.2.2.2.2.1, hdisj.2.2.2.2.2.1, hdisj.2.2.2.2.2.2.1, h1j1, h1j2]
  have huniv : ({i₁, i₂, i₃, i₄, j₁, j₂} : Finset (Fin 6)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcardi₁_eq)
  intro k
  have hk : k ∈ ({i₁, i₂, i₃, i₄, j₁, j₂} : Finset (Fin 6)) :=
      huniv ▸ Finset.mem_univ k
  simpa [Finset.mem_insert, Finset.mem_singleton] using hk

/-- If `j₁, j₂` share a pair and `i₁, i₂` share a pair among six distinct
  elements of `Fin 6`,
then `i₃, i₄` share the third pair and `pairOf j₁, pairOf i₁,
  pairOf i₃` are pairwise distinct.
-/
lemma fin6_pair_of_eq {i₁ i₂ i₃ i₄ j₁ j₂ : Fin 6} {S₄ : Finset (Fin 6)}
    (hS4 : S₄ = {j₁, j₂}) (hj12 : j₁ ≠ j₂)
    (hdisj : i₁ ∉ S₄ ∧ i₂ ∉ S₄ ∧ i₃ ∉ S₄ ∧ i₄ ∉ S₄ ∧
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧
        i₃ ≠ i₄)
    (hpj : pairOf j₁ = pairOf j₂) (hpi12 : pairOf i₁ = pairOf i₂) :
    pairOf i₃ = pairOf i₄ ∧
      pairOf j₁ ≠ pairOf i₁ ∧ pairOf j₁ ≠ pairOf i₃ ∧ pairOf i₁ ≠ pairOf i₃ :=
        by
  have hopj : oppOf j₁ = j₂ := oppOf_eq_of_ne_of_pairOf_eq hj12 hpj
  have hopi : oppOf i₁ = i₂ := oppOf_eq_of_ne_of_pairOf_eq hdisj.2.2.2.2.1 hpi12
  have hne_j : ∀ a, a ∉ S₄ → pairOf a ≠ pairOf j₁ := fun a ha hp => by
    rcases eq_or_eq_oppOf_of_pairOf_eq hp with rfl | rfl
    · exact ha (hS4 ▸ Finset.mem_insert_self _ _)
    · exact ha (hS4 ▸ hopj ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne_i1 : ∀ a, a ≠ i₁ → a ≠ i₂ → pairOf a ≠ pairOf i₁ :=
      fun a hleft hright hp => by
    rcases eq_or_eq_oppOf_of_pairOf_eq hp with rfl | rfl
    · exact hleft rfl
    · exact hright hopi
  have hpairOf_ne : pairOf i₁ ≠ pairOf j₁ := hne_j i₁ hdisj.1
  have hpairOf_ne' : pairOf i₃ ≠ pairOf j₁ := hne_j i₃ hdisj.2.2.1
  have hpairOf_neBound : pairOf i₄ ≠ pairOf j₁ := hne_j i₄ hdisj.2.2.2.1
  have hpairOf_ne'' : pairOf i₃ ≠ pairOf i₁ :=
    hne_i1 i₃ (Ne.symm hdisj.2.2.2.2.2.1) (Ne.symm hdisj.2.2.2.2.2.2.2.1)
  have hpairOf_neUpper : pairOf i₄ ≠ pairOf i₁ :=
    hne_i1 i₄ (Ne.symm hdisj.2.2.2.2.2.2.1) (Ne.symm hdisj.2.2.2.2.2.2.2.2.1)
  refine ⟨?_, Ne.symm hpairOf_ne, Ne.symm hpairOf_ne', Ne.symm hpairOf_ne''⟩
  generalize ha : pairOf j₁ = a at hpairOf_ne hpairOf_ne' hpairOf_neBound
  generalize hb : pairOf i₁ = b at hpairOf_ne hpairOf_ne'' hpairOf_neUpper
  generalize hc : pairOf i₃ = c at hpairOf_ne' hpairOf_ne''
  generalize hd : pairOf i₄ = d at hpairOf_neBound hpairOf_neUpper
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- If `j₁, j₂` share a pair and `pairOf i₁ ≠
  pairOf i₂` among six distinct elements of `Fin
6`, then each of `i₃, i₄` equals `oppOf i₁` or `oppOf i₂`. -/
lemma fin6_pair_of_ne {i₁ i₂ i₃ i₄ j₁ j₂ : Fin 6} {S₄ : Finset (Fin 6)}
    (hS4 : S₄ = {j₁, j₂}) (hj12 : j₁ ≠ j₂)
    (hdisj : i₁ ∉ S₄ ∧ i₂ ∉ S₄ ∧ i₃ ∉ S₄ ∧ i₄ ∉ S₄ ∧
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧
        i₃ ≠ i₄)
    (hpj : pairOf j₁ = pairOf j₂) (hpi12 : pairOf i₁ ≠ pairOf i₂) :
    (i₃ = oppOf i₁ ∨ i₃ = oppOf i₂) ∧ (i₄ = oppOf i₁ ∨ i₄ = oppOf i₂) := by
  have hopj : oppOf j₁ = j₂ := oppOf_eq_of_ne_of_pairOf_eq hj12 hpj
  have hne_j : ∀ a, a ∉ S₄ → pairOf a ≠ pairOf j₁ := fun a ha hp => by
    rcases eq_or_eq_oppOf_of_pairOf_eq hp with rfl | rfl
    · exact ha (hS4 ▸ Finset.mem_insert_self _ _)
    · exact ha (hS4 ▸ hopj ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hpairOf_ne : pairOf i₁ ≠ pairOf j₁ := hne_j i₁ hdisj.1
  have hpairOf_ne' : pairOf i₂ ≠ pairOf j₁ := hne_j i₂ hdisj.2.1
  have hsolve : ∀ k, k ∉ S₄ → k ≠ i₁ → k ≠ i₂ →
      k = oppOf i₁ ∨ k = oppOf i₂ := by
    intro k hkS hk1 hk2
    have hk0 : pairOf k ≠ pairOf j₁ := hne_j k hkS
    have hpor : pairOf k = pairOf i₁ ∨ pairOf k = pairOf i₂ := by
      generalize ha : pairOf j₁ = a at hk0 hpairOf_ne hpairOf_ne'
      generalize hb : pairOf i₁ = b at hpi12 hpairOf_ne
      generalize hc : pairOf i₂ = c at hpi12 hpairOf_ne'
      generalize hd : pairOf k = d at hk0
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
    rcases hpor with hleft | hright
    · exact Or.inl ((eq_or_eq_oppOf_of_pairOf_eq hleft).resolve_left hk1)
    · exact Or.inr ((eq_or_eq_oppOf_of_pairOf_eq hright).resolve_left hk2)
  exact ⟨hsolve i₃ hdisj.2.2.1 (Ne.symm hdisj.2.2.2.2.2.1) (Ne.symm hdisj.2.2.2.2.2.2.2.1),
    hsolve i₄ hdisj.2.2.2.1 (Ne.symm hdisj.2.2.2.2.2.2.1) (Ne.symm hdisj.2.2.2.2.2.2.2.2.1)⟩

end Fin6Comb

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] [DecidableEq G] in
/-- Pull back a submultiset of `S.val.map w` to a subset `S' ⊆ S` with the same image multiset.
-/
lemma exists_subset_map_eq {ι : Type*} (w : ι → G) (S : Finset ι)
    {m : Multiset G} (hm : m ≤ S.val.map w) :
    ∃ S' ⊆ S, S'.val.map w = m := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m = 0 := Multiset.le_zero.mp (by simpa using hm)
    exact ⟨∅, Subset.rfl, by simp [hm0]⟩
  | @insert a s ha ih =>
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.map_cons] at hm
    by_cases hmem : w a ∈ m
    · obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hmem
      have hm' : m' ≤ s.val.map w := (Multiset.cons_le_cons_iff (w a)).mp hm
      obtain ⟨S', hS's, hS'eq⟩ := ih hm'
      refine ⟨insert a S', Finset.insert_subset_insert a hS's, ?_⟩
      have ha' : a ∉ S' := fun h => ha (hS's h)
      rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha', Multiset.map_cons, hS'eq]
    · have hm' : m ≤ s.val.map w := by
        rw [Multiset.le_iff_count] at hm ⊢
        intro x
        by_cases hx : x = w a
        · subst hx; simp [Multiset.count_eq_zero.mpr hmem]
        · simpa [Multiset.count_cons, hx] using hm x
      obtain ⟨S', hS's, hS'eq⟩ := ih hm'
      exact ⟨S', hS's.trans (Finset.subset_insert a s), hS'eq⟩

lemma card_nsmul_le {V : Finset G} (n : ℕ) : (n • V).card ≤ V.card ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact Finset.card_add_le.trans (Nat.mul_le_mul_right _ ih)

/-- If two elements `t₁, t₂ ∈ T₀` of a `10 r'`-isolated set satisfy `t₁ -
  (y₁ + z₁) ∈
B_{r'}(F')` and `t₂ - (y₂ + z₂) ∈ B_{r'}(F')` with `y₁ - y₂ ∈
  B_{2 r'}(F')` and `z₁ - z₂ ∈ B_{2
r'}(F')`, then `t₁ = t₂`. -/
lemma eq_of_isolated_pair {T₀ F' : Finset G} {r' : ℕ}
    (hiso : ∀ a ∈ T₀, ∀ b ∈ T₀, a - b ∈ ballOn F' (10 * r') → a = b)
    {t₁ t₂ y₁ z₁ y₂ z₂ : G} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀)
    (he₁ : t₁ - (y₁ + z₁) ∈
      ballOn F' r') (he₂ : t₂ - (y₂ + z₂) ∈ ballOn F' r')
    (hy : y₁ - y₂ ∈ ballOn F' (2 * r')) (hz : z₁ - z₂ ∈ ballOn F' (2 * r')) :
    t₁ = t₂ := by
  have hleft := add_mem_ballOn (sub_mem_ballOn he₁ he₂) (add_mem_ballOn hy hz)
  have heq : (t₁ - (y₁ + z₁) - (t₂ - (y₂ + z₂))) + ((y₁ - y₂) + (z₁ - z₂)) =
      t₁ - t₂ := by abel
  rw [heq] at hleft
  exact hiso t₁ ht₁ t₂ ht₂ (ballOn_mono Subset.rfl (by omega) hleft)

/-- Partner-neighborhood set `P_of T₀ F' r' leftPoint rightPoint v` for internal triples. -/
noncomputable def partnerSet (T₀ F' : Finset G) (r' : ℕ) (leftPoint rightPoint : G →
    G) (v : G) : Finset G :=
  T₀.biUnion fun a =>
    (if leftPoint a - v ∈ ballOn F' (2 * r') then {rightPoint a} else ∅) ∪
    (if rightPoint a - v ∈ ballOn F' (2 * r') then {leftPoint a} else ∅)

/-- Permuting the coordinates of a triple preserves its 3-element multiset. -/
private lemma multiset_triple_perm {α : Type*} {u : α × α × α} {p0 p1 p2 : Fin 3}
    (hp0_ne : p0 ≠ p1) (hp0_ne' : p0 ≠ p2) (hp1_ne : p1 ≠ p2) :
    ({u.1, u.2.1, u.2.2} : Multiset α) =
      {tripleCoord p0 u, tripleCoord p1 u, tripleCoord p2 u} := by
  classical
  fin_cases p0 <;> fin_cases p1 <;> fin_cases p2 <;>
    first
    | exact absurd rfl hp0_ne
    | exact absurd rfl hp0_ne'
    | exact absurd rfl hp1_ne
    | (dsimp only [tripleCoord]; apply Multiset.ext.mpr; intro x;
       simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton];
       omega)
    | rfl

/-- Combinatorial `Fin 6` classification of four matched slots and two unmatched slots. -/
lemma four_match_dichotomy {T₀ F' : Finset G} {r' : ℕ}
    (hiso : ∀ a ∈ T₀, ∀ b ∈ T₀, a - b ∈ ballOn F' (10 * r') → a = b)
    (leftPoint rightPoint : G → G)
    (hcov : ∀ t ∈ T₀, t - (leftPoint t + rightPoint t) ∈ ballOn F' r')
    (x t₁ t₂ : G) (hx : x ∈ T₀) (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀)
    (u : G × G × G) (hu : u.1 ∈ T₀ ∧ u.2.1 ∈ T₀ ∧ u.2.2 ∈ T₀)
    (hbag_ne : ({u.1, u.2.1, u.2.2} : Multiset G) ≠ {x, t₁, t₂})
    (i₁ i₂ i₃ i₄ : Fin 6) (S₄ : Finset (Fin 6)) (hS₄_card : S₄.card = 2)
    (hdisj : i₁ ∉ S₄ ∧ i₂ ∉ S₄ ∧ i₃ ∉ S₄ ∧ i₄ ∉ S₄ ∧
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧
        i₃ ≠ i₄)
    (w : Fin 6 → G)
    (hw_def : ∀ i : Fin 6, w i =
      if i.val % 2 = 0 then leftPoint (tripleCoord (pairOf i) u)
      else rightPoint (tripleCoord (pairOf i) u))
    (hm₁ : leftPoint t₁ - w i₁ ∈ ballOn F' r')
    (hm₂ : rightPoint t₁ - w i₂ ∈ ballOn F' r')
    (hm₃ : leftPoint t₂ - w i₃ ∈ ballOn F' r')
    (hm₄ : rightPoint t₂ - w i₄ ∈ ballOn F' r')
    (hrem : x - ∑ j ∈ S₄, w j ∈ ballOn F' r') :
    let P_of := partnerSet T₀ F' r' leftPoint rightPoint
    (t₂ ∈ (P_of (leftPoint t₁) ∪ P_of (rightPoint t₁)) + (P_of (leftPoint t₁) ∪
      P_of (rightPoint t₁)) +
      ballOn F' (3 * r')) ∨
    (x ∈ (P_of (leftPoint t₁) ∪ P_of (rightPoint t₁) ∪ P_of (leftPoint t₂) ∪
      P_of (rightPoint t₂)) +
      (P_of (leftPoint t₁) ∪ P_of (rightPoint t₁) ∪ P_of (leftPoint t₂) ∪
        P_of (rightPoint t₂)) +
      ballOn F' (3 * r')) := by
  classical
  intro P_of
  obtain ⟨j₁, j₂, hj12, hS4_eq⟩ := Finset.card_eq_two.mp hS₄_card
  have hu_coord : ∀ p : Fin 3, tripleCoord p u ∈ T₀ := fun p => by
    fin_cases p <;> simp [tripleCoord, hu]
  have hmemP : ∀ (i : Fin 6) (v : G), v - w i ∈ ballOn F' r' → w (oppOf i) ∈ P_of v :=
      by
    intro i v hv
    have hv' : w i - v ∈ ballOn F' (2 * r') :=
      ballOn_mono Subset.rfl (by omega) (ballOn_sub_symm hv)
    refine Finset.mem_biUnion.mpr ⟨tripleCoord (pairOf i) u, hu_coord (pairOf i), ?_⟩
    by_cases hev : i.val % 2 = 0
    · have hwi : w i = leftPoint (tripleCoord (pairOf i) u) := by rw [hw_def i, ite_eq_left hev]
      have hwo : w (oppOf i) = rightPoint (tripleCoord (pairOf i) u) := by
        rw [hw_def (oppOf i), pairOf_oppOf, ite_eq_right (oppOf_mod_two_of_even hev)]
      rw [hwi] at hv'
      exact Finset.mem_union_left _ (by simp [hv', hwo])
    · have hwi : w i = rightPoint (tripleCoord (pairOf i) u) := by rw [hw_def i, ite_eq_right hev]
      have hwo : w (oppOf i) = leftPoint (tripleCoord (pairOf i) u) := by
        rw [hw_def (oppOf i), pairOf_oppOf, ite_eq_left (oppOf_mod_two_of_odd hev)]
      rw [hwi] at hv'
      exact Finset.mem_union_right _ (by simp [hv', hwo])
  have hpair_sum : ∀ a b : Fin 6, a ≠ b → pairOf a = pairOf b →
      w a + w b = leftPoint (tripleCoord (pairOf a) u) + rightPoint (tripleCoord (pairOf a) u) := by
    intro a b hab hp
    have hb : b = oppOf a := (oppOf_eq_of_ne_of_pairOf_eq hab hp).symm
    subst hb
    rw [hw_def a, hw_def (oppOf a), pairOf_oppOf]
    by_cases hev : a.val % 2 = 0
    · rw [ite_eq_left hev, ite_eq_right (oppOf_mod_two_of_even hev)]
    · rw [ite_eq_right hev, ite_eq_left (oppOf_mod_two_of_odd hev), add_comm]
  by_cases hpj : pairOf j₁ = pairOf j₂
  · -- Partition `(2, 2, 0)`: `j₁, j₂` form one output pair, which must equal `x`.
    left
    have hsum_j : ∑ j ∈ S₄, w j =
        leftPoint (tripleCoord (pairOf j₁) u) + rightPoint (tripleCoord (pairOf j₁) u) := by
      rw [hS4_eq, Finset.sum_pair hj12]; exact hpair_sum j₁ j₂ hj12 hpj
    have hup0_eq_x : tripleCoord (pairOf j₁) u = x := by
      rw [hsum_j] at hrem
      have hdiff := sub_mem_ballOn (hcov _ (hu_coord (pairOf j₁))) hrem
      have halg : (tripleCoord (pairOf j₁) u - (leftPoint (tripleCoord (pairOf j₁) u) +
          rightPoint (tripleCoord (pairOf j₁) u))) -
        (x - (leftPoint (tripleCoord (pairOf j₁) u) + rightPoint (tripleCoord (pairOf j₁) u))) =
        tripleCoord (pairOf j₁) u - x := by abel
      rw [halg] at hdiff
      exact hiso _ (hu_coord (pairOf j₁)) x hx (ballOn_mono Subset.rfl (by omega) hdiff)
    have hpi12 : pairOf i₁ ≠ pairOf i₂ := by
      intro hpeq
      obtain ⟨hpi34, hd01, hd03, hd13⟩ := fin6_pair_of_eq hS4_eq hj12 hdisj hpj hpeq
      have hsum12 := hpair_sum i₁ i₂ hdisj.2.2.2.2.1 hpeq
      have hup1_eq_t1 : tripleCoord (pairOf i₁) u = t₁ := by
        have hleft := add_mem_ballOn
          (sub_mem_ballOn (hcov t₁ ht₁) (hcov _ (hu_coord (pairOf i₁))))
          (add_mem_ballOn hm₁ hm₂)
        have halg : (t₁ - (leftPoint t₁ + rightPoint t₁) - (tripleCoord (pairOf i₁) u -
            (leftPoint (tripleCoord (pairOf i₁) u) + rightPoint (tripleCoord (pairOf i₁) u)))) +
          ((leftPoint t₁ - w i₁) + (rightPoint t₁ - w i₂)) = t₁ -
            tripleCoord (pairOf i₁) u := by
          rw [← hsum12]; abel
        rw [halg] at hleft
        exact (hiso t₁ ht₁ _ (hu_coord (pairOf i₁))
          (ballOn_mono Subset.rfl (by omega) hleft)).symm
      have hsum34 := hpair_sum i₃ i₄ hdisj.2.2.2.2.2.2.2.2.2 hpi34
      have hup3_eq_t2 : tripleCoord (pairOf i₃) u = t₂ := by
        have hleft := add_mem_ballOn
          (sub_mem_ballOn (hcov t₂ ht₂) (hcov _ (hu_coord (pairOf i₃))))
          (add_mem_ballOn hm₃ hm₄)
        have halg : (t₂ - (leftPoint t₂ + rightPoint t₂) - (tripleCoord (pairOf i₃) u -
            (leftPoint (tripleCoord (pairOf i₃) u) + rightPoint (tripleCoord (pairOf i₃) u)))) +
          ((leftPoint t₂ - w i₃) + (rightPoint t₂ - w i₄)) = t₂ -
            tripleCoord (pairOf i₃) u := by
          rw [← hsum34]; abel
        rw [halg] at hleft
        exact (hiso t₂ ht₂ _ (hu_coord (pairOf i₃))
          (ballOn_mono Subset.rfl (by omega) hleft)).symm
      apply hbag_ne
      rw [multiset_triple_perm hd01 hd03 hd13, hup0_eq_x, hup1_eq_t1, hup3_eq_t2]
    obtain ⟨hi3_opp, hi4_opp⟩ := fin6_pair_of_ne hS4_eq hj12 hdisj hpj hpi12
    have hmem_of_opp : ∀ k : Fin 6, (k = oppOf i₁ ∨ k = oppOf i₂) →
        w k ∈ P_of (leftPoint t₁) ∪ P_of (rightPoint t₁) := fun k hk => by
      rcases hk with rfl | rfl
      · exact Finset.mem_union_left _ (hmemP i₁ (leftPoint t₁) hm₁)
      · exact Finset.mem_union_right _ (hmemP i₂ (rightPoint t₁) hm₂)
    have hleft := add_mem_ballOn (hcov t₂ ht₂) (add_mem_ballOn hm₃ hm₄)
    have halg : (t₂ - (leftPoint t₂ + rightPoint t₂)) + ((leftPoint t₂ - w i₃) +
      (rightPoint t₂ - w i₄)) =
        t₂ - (w i₃ + w i₄) := by abel
    rw [halg, show r' + (r' + r') = 3 * r' by omega] at hleft
    rw [show t₂ = (w i₃ + w i₄) + (t₂ - (w i₃ + w i₄)) by abel]
    exact Finset.add_mem_add
      (Finset.add_mem_add (hmem_of_opp i₃ hi3_opp) (hmem_of_opp i₄ hi4_opp)) hleft
  -- Partition `(2, 1, 1)`: `pairOf j₁ ≠ pairOf j₂`, so `oppOf j₁, oppOf j₂ ∈ {i₁,
  -- i₂, i₃, i₄}`.
  · right
    have hall6 := fin6_exhaustive hS4_eq hj12 hdisj
    have hmem_j : ∀ j ∈ S₄,
        w j ∈ P_of (leftPoint t₁) ∪ P_of (rightPoint t₁) ∪ P_of (leftPoint t₂) ∪
          P_of (rightPoint t₂) := by
      intro j hj
      have hne_S4 : oppOf j ∉ S₄ := by
        rw [hS4_eq] at hj ⊢
        rcases Finset.mem_insert.mp hj with rfl | hright
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨oppOf_ne j, fun heq => hpj (by rw [← heq, pairOf_oppOf])⟩
        · rw [Finset.mem_singleton] at hright; subst hright
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun heq => hpj (by rw [← heq, pairOf_oppOf]), oppOf_ne j⟩
      rcases hall6 (oppOf j) with hleft | hright | hthird | hfourth | hfifth | hsixth
      · rw [show j = oppOf i₁ by rw [← hleft, oppOf_invol]]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (hmemP i₁ (leftPoint t₁) hm₁)))
      · rw [show j = oppOf i₂ by rw [← hright, oppOf_invol]]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (hmemP i₂ (rightPoint t₁) hm₂)))
      · rw [show j = oppOf i₃ by rw [← hthird, oppOf_invol]]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (hmemP i₃ (leftPoint t₂) hm₃))
      · rw [show j = oppOf i₄ by rw [← hfourth, oppOf_invol]]
        exact Finset.mem_union_right _ (hmemP i₄ (rightPoint t₂) hm₄)
      · exact absurd (hS4_eq ▸ hfifth ▸ Finset.mem_insert_self _ _) hne_S4
      · exact absurd (hS4_eq ▸ hsixth ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          hne_S4
    rw [hS4_eq, Finset.sum_pair hj12] at hrem
    rw [show x = (w j₁ + w j₂) + (x - (w j₁ + w j₂)) by abel]
    exact Finset.add_mem_add
      (Finset.add_mem_add (hmem_j j₁ (hS4_eq ▸ Finset.mem_insert_self _ _))
        (hmem_j j₂ (hS4_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      (ballOn_mono Subset.rfl (by omega) hrem)

/-- Extract a single exceptional set `X(h)` from `∀ n ≤ qMax, MatchesOn V P Q qMax r m n h`,
independent of `y`, `w`, and `S ⊆ Fin 6`. -/
lemma candidates_of_matches {V P Q : Finset G} {qMax r m : ℕ} {h : G}
    (hPQ : P ⊆ Q) (hmatch : ∀ n ≤ qMax, MatchesOn V P Q qMax r m n h) :
    ∃ X : Finset G, X.card ≤ (qMax + 1) * (2 * m + 1) ^ qMax ∧
      ∀ (y : G) (w : Fin 6 → G) (S : Finset (Fin 6)),
        y ∈ V → (∀ i ∈ S, w i ∈ V) → S.card ≤ qMax →
        h + y - ∑ i ∈ S, w i ∈ ballOn P r →
        (∃ a ∈ X, y - a ∈ ballOn Q (2 * r + qMax + 1)) ∨
        (∃ i ∈ S, y - w i ∈ ballOn Q (2 * r + qMax + 1) ∧
          h - ∑ j ∈ S.erase i, w j ∈ ballOn Q (r + (2 * r + qMax + 1))) ∨
        (∃ S' ⊆ S, S'.card + 2 ≤ S.card ∧
          h - ∑ j ∈ S', w j ∈ ballOn Q (2 * r + qMax + 1)) := by
  classical
  choose Xn hXn_card hXn_spec using fun n : Fin (qMax + 1) => hmatch n.val (by omega)
  let X := (Finset.univ : Finset (Fin (qMax + 1))).biUnion Xn
  refine ⟨X, ?_, ?_⟩
  · calc X.card ≤ ∑ n : Fin (qMax + 1), (Xn n).card := Finset.card_biUnion_le
      _ ≤ ∑ n : Fin (qMax + 1), (2 * m + 1) ^ n.val := Finset.sum_le_sum fun n _ => hXn_card n
      _ ≤ ∑ _n : Fin (qMax + 1), (2 * m + 1) ^ qMax :=
          Finset.sum_le_sum fun n _ => Nat.pow_le_pow_right (by omega) (by omega)
      _ = (qMax + 1) * (2 * m + 1) ^ qMax := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro y w S hyV hwV hSle heq
    let n0 : Fin (qMax + 1) := ⟨S.card, by omega⟩
    have hm_card : (S.val.map w).card = n0.val := by simp [n0]
    have hm_mem : ∀ a ∈ S.val.map w, a ∈ V := by
      intro a ha; obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ha; exact hwV i hi
    have heq' : h + y - (S.val.map w).sum ∈ ballOn P r := heq
    rcases hXn_spec n0 y hyV (S.val.map w) hm_card hm_mem heq' with
      ⟨a, ha, hya⟩ | ⟨a, ha, hya⟩ | ⟨m', hm'le, hm'card, hm'err⟩
    · exact Or.inl ⟨a, Finset.mem_biUnion.mpr ⟨n0, Finset.mem_univ _, ha⟩, hya⟩
    · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ha
      refine Or.inr (Or.inl ⟨i, hi, hya, ?_⟩)
      have hS_mem : h + y - ∑ j ∈ S, w j ∈ ballOn Q r := ballOn_mono hPQ le_rfl heq
      have hsub := sub_mem_ballOn hS_mem hya
      have hsum_er : w i + ∑ j ∈ S.erase i, w j = ∑ j ∈ S, w j :=
          Finset.add_sum_erase S w hi
      have halg : (h + y - ∑ j ∈ S, w j) - (y - w i) = h - ∑ j ∈ S.erase i, w j := by
        rw [← hsum_er]; abel
      rwa [halg] at hsub
    · obtain ⟨S', hS'sub, hS'eq⟩ := exists_subset_map_eq w S hm'le
      refine Or.inr (Or.inr ⟨S', hS'sub, ?_, ?_⟩)
      · have hc : S'.card = m'.card := by
          have := congrArg Multiset.card hS'eq; simpa using this
        dsimp only [n0] at hm'card; omega
      · have hs : ∑ j ∈ S', w j = m'.sum := congrArg Multiset.sum hS'eq
        rwa [hs]

/-- Wrap a single `short_sum_matching` stage into a total map `X : G → Finset G`. -/
private lemma extract_candidates {V H P D : Finset G} {qMax r d : ℕ}
    (hm : ∀ h ∈ H, ∀ n ≤
      qMax, MatchesOn V P (P ∪ D) qMax r ((qMax + 1) * d ^ (qMax + 1)) n h) :
    ∃ X_st : G → Finset G,
      (∀ h, (X_st h).card ≤ (qMax + 1) * (2 * (qMax + 1) * d ^ (qMax + 1) + 1) ^ qMax) ∧
      ∀ h ∈ H, ∀ (y : G) (w : Fin 6 → G) (S : Finset (Fin 6)),
        y ∈ V → (∀ i ∈ S, w i ∈ V) → S.card ≤ qMax →
        h + y - ∑ i ∈ S, w i ∈ ballOn P r →
        (∃ a ∈ X_st h, y - a ∈ ballOn (P ∪ D) (2 * r + qMax + 1)) ∨
        (∃ i ∈ S, y - w i ∈ ballOn (P ∪ D) (2 * r + qMax + 1) ∧
          h - ∑ j ∈ S.erase i, w j ∈ ballOn (P ∪ D) (2 * (2 * r + qMax + 1))) ∨
        (∃ S' ⊆ S, S'.card + 2 ≤ S.card ∧
          h - ∑ j ∈ S', w j ∈ ballOn (P ∪ D) (2 * (2 * r + qMax + 1))) := by
  classical
  have hex : ∀ h, ∃ X : Finset G,
      X.card ≤ (qMax + 1) * (2 * (qMax + 1) * d ^ (qMax + 1) + 1) ^ qMax ∧
      (h ∈ H → ∀ (y : G) (w : Fin 6 → G) (S : Finset (Fin 6)),
        y ∈ V → (∀ i ∈ S, w i ∈ V) → S.card ≤ qMax →
        h + y - ∑ i ∈ S, w i ∈ ballOn P r →
        (∃ a ∈ X, y - a ∈ ballOn (P ∪ D) (2 * r + qMax + 1)) ∨
        (∃ i ∈ S, y - w i ∈ ballOn (P ∪ D) (2 * r + qMax + 1) ∧
          h - ∑ j ∈ S.erase i, w j ∈ ballOn (P ∪ D) (2 * (2 * r + qMax + 1))) ∨
        (∃ S' ⊆ S, S'.card + 2 ≤ S.card ∧
          h - ∑ j ∈ S', w j ∈ ballOn (P ∪ D) (2 * (2 * r + qMax + 1)))) := by
    intro h
    by_cases hh : h ∈ H
    · obtain ⟨Xset, hXc, hXsp⟩ := candidates_of_matches Finset.subset_union_left (hm h hh)
      refine ⟨Xset, ?_, fun _ y w S hy hw hSc heq => ?_⟩
      · simpa [mul_assoc] using hXc
      · rcases hXsp y w S hy hw hSc heq with hleft | ⟨i, hi, hya, hrem⟩ | ⟨S', hS's, hS'c,
          hrem⟩
        · exact Or.inl hleft
        · exact Or.inr (Or.inl ⟨i, hi, hya, ballOn_mono Subset.rfl (by omega) hrem⟩)
        · exact Or.inr (Or.inr ⟨S', hS's, hS'c, ballOn_mono Subset.rfl (by omega) hrem⟩)
    · exact ⟨∅, by simp, fun h' => absurd h' hh⟩
  choose X_st hXc hXs using hex
  exact ⟨X_st, hXc, fun h hh => hXs h hh⟩

/-- Sequential execution of stages 2, 3, 4 on a subset `S ⊆ Fin 6` of size at most `5`. -/
private lemma extend_candidates {P₁ P₂ P₃ F' : Finset G} {r₁ r₂ r₃ r₄ r' : ℕ}
    (hP2F : P₂ ⊆
      F') (hP3F : P₃ ⊆ F') (hr2 : r₂ ≤ r') (hr3 : r₃ ≤ r') (hr4 : r₄ ≤ r')
    {X₂ X₃ X₄ : G → Finset G} {x z₁ y₂ z₂ : G} {w : Fin 6 → G}
    (hno2 : ∀ a ∈ X₂ (x + y₂ + z₂), z₁ - a ∉ ballOn F' r')
    (hno3 : ∀ a ∈ X₃ (x + z₂), y₂ - a ∉ ballOn F' r')
    (hno4 : ∀ a ∈ X₄ x, z₂ - a ∉ ballOn F' r')
    (hX₂s : ∀ (S : Finset (Fin 6)), S.card ≤ 5 →
      (x + y₂ + z₂) + z₁ - ∑ i ∈ S, w i ∈ ballOn P₁ (2 * r₁) →
      (∃ a ∈ X₂ (x + y₂ + z₂), z₁ - a ∈ ballOn P₂ r₂) ∨
      (∃ i ∈ S, z₁ - w i ∈ ballOn P₂ r₂ ∧
        (x + y₂ + z₂) - ∑ j ∈ S.erase i, w j ∈ ballOn P₂ (2 * r₂)) ∨
      (∃ S' ⊆ S, S'.card + 2 ≤ S.card ∧
        (x + y₂ + z₂) - ∑ j ∈ S', w j ∈ ballOn P₂ (2 * r₂)))
    (hX₃s : ∀ (S : Finset (Fin 6)), S.card ≤ 4 →
      (x + z₂) + y₂ - ∑ i ∈ S, w i ∈ ballOn P₂ (2 * r₂) →
      (∃ a ∈ X₃ (x + z₂), y₂ - a ∈ ballOn P₃ r₃) ∨
      (∃ i ∈ S, y₂ - w i ∈ ballOn P₃ r₃ ∧
        (x + z₂) - ∑ j ∈ S.erase i, w j ∈ ballOn P₃ (2 * r₃)) ∨
      (∃ S' ⊆ S, S'.card + 2 ≤ S.card ∧
        (x + z₂) - ∑ j ∈ S', w j ∈ ballOn P₃ (2 * r₃)))
    (hX₄s : ∀ (S : Finset (Fin 6)), S.card ≤ 3 →
      x + z₂ - ∑ i ∈ S, w i ∈ ballOn P₃ (2 * r₃) →
      (∃ a ∈ X₄ x, z₂ - a ∈ ballOn F' r₄) ∨
      (∃ i ∈ S, z₂ - w i ∈ ballOn F' r₄ ∧
        x - ∑ j ∈ S.erase i, w j ∈ ballOn F' r') ∨
      (∃ S' ⊆ S, S'.card + 2 ≤ S.card ∧
        x - ∑ j ∈ S', w j ∈ ballOn F' r'))
    {S : Finset (Fin 6)} (hS5 : S.card ≤ 5)
    (he1 : (x + y₂ + z₂) + z₁ - ∑ j ∈ S, w j ∈ ballOn P₁ (2 * r₁)) :
    (∃ S₄ : Finset (Fin 6), S₄.card + 4 ≤ S.card ∧
      x - ∑ j ∈ S₄, w j ∈ ballOn F' r') ∨
    (∃ i₂ i₃ i₄ : Fin 6, ∃ S₄ : Finset (Fin 6),
      i₂ ∈ S ∧ i₃ ∈ S.erase i₂ ∧ i₄ ∈ (S.erase i₂).erase i₃ ∧
      S₄ = ((S.erase i₂).erase i₃).erase i₄ ∧
      z₁ - w i₂ ∈ ballOn F' r' ∧ y₂ - w i₃ ∈ ballOn F' r' ∧
      z₂ - w i₄ ∈ ballOn F' r' ∧ x - ∑ j ∈ S₄, w j ∈ ballOn F' r') := by
  have hstep34_shrink : ∀ {S₂ : Finset (Fin 6)}, S₂.card ≤ 4 →
      (x + z₂) + y₂ - ∑ j ∈ S₂, w j ∈ ballOn P₂ (2 * r₂) →
      ∃ S₄ : Finset (Fin 6), S₄.card + 2 ≤ S₂.card ∧
        x - ∑ j ∈ S₄, w j ∈ ballOn F' r' := by
    intro S₂ hS2c he2
    rcases hX₃s S₂ hS2c he2 with
      ⟨a, ha, hya⟩ | ⟨i₃, hi₃, _, hr₃'⟩ | ⟨S₃, _, hS3c, hr₃'⟩
    · exact absurd (ballOn_mono hP3F hr3 hya) (hno3 a ha)
    · have hc3 : (S₂.erase i₃).card + 1 = S₂.card := Finset.card_erase_add_one hi₃
      rcases hX₄s (S₂.erase i₃) (by omega) hr₃' with
        ⟨a, ha, hza⟩ | ⟨i₄, hi₄, _, hr₄'⟩ | ⟨S₄, _, hS4c, hr₄'⟩
      · exact absurd (ballOn_mono Subset.rfl hr4 hza) (hno4 a ha)
      · have hc4 : ((S₂.erase i₃).erase i₄).card + 1 = (S₂.erase i₃).card :=
          Finset.card_erase_add_one hi₄
        exact ⟨(S₂.erase i₃).erase i₄, by omega, hr₄'⟩
      · exact ⟨S₄, by omega, hr₄'⟩
    · rcases hX₄s S₃ (by omega) hr₃' with
        ⟨a, ha, hza⟩ | ⟨i₄, hi₄, _, hr₄'⟩ | ⟨S₄, _, hS4c, hr₄'⟩
      · exact absurd (ballOn_mono Subset.rfl hr4 hza) (hno4 a ha)
      · have hc4 : (S₃.erase i₄).card + 1 = S₃.card := Finset.card_erase_add_one hi₄
        exact ⟨S₃.erase i₄, by omega, hr₄'⟩
      · exact ⟨S₄, by omega, hr₄'⟩
  rcases hX₂s S hS5 he1 with
    ⟨a, ha, hza⟩ | ⟨i₂, hi₂, hm₂', hr₂'⟩ | ⟨S₂, _, hS2c, hr₂'⟩
  · exact absurd (ballOn_mono hP2F hr2 hza) (hno2 a ha)
  · have hc2 : (S.erase i₂).card + 1 = S.card := Finset.card_erase_add_one hi₂
    have he2 : (x + z₂) + y₂ - ∑ j ∈ S.erase i₂, w j ∈ ballOn P₂ (2 * r₂) := by
      simpa [show (x + z₂) + y₂ = x + y₂ + z₂ by abel] using hr₂'
    rcases hX₃s (S.erase i₂) (by omega) he2 with
      ⟨a, ha, hya⟩ | ⟨i₃, hi₃, hm₃', hr₃'⟩ | ⟨S₃, _, hS3c, hr₃'⟩
    · exact absurd (ballOn_mono hP3F hr3 hya) (hno3 a ha)
    · have hc3 : ((S.erase i₂).erase i₃).card + 1 = (S.erase i₂).card :=
        Finset.card_erase_add_one hi₃
      rcases hX₄s ((S.erase i₂).erase i₃) (by omega) hr₃' with
        ⟨a, ha, hza⟩ | ⟨i₄, hi₄, hm₄', hr₄'⟩ | ⟨S₄, _, hS4c, hr₄'⟩
      · exact absurd (ballOn_mono Subset.rfl hr4 hza) (hno4 a ha)
      · exact Or.inr ⟨i₂, i₃, i₄, ((S.erase i₂).erase i₃).erase i₄, hi₂, hi₃,
          hi₄, rfl,
          ballOn_mono hP2F hr2 hm₂', ballOn_mono hP3F hr3 hm₃',
          ballOn_mono Subset.rfl hr4 hm₄', hr₄'⟩
      · exact Or.inl ⟨S₄, by omega, hr₄'⟩
    · rcases hX₄s S₃ (by omega) hr₃' with
        ⟨a, ha, hza⟩ | ⟨i₄, hi₄, _, hr₄'⟩ | ⟨S₄, _, hS4c, hr₄'⟩
      · exact absurd (ballOn_mono Subset.rfl hr4 hza) (hno4 a ha)
      · have hc4 : (S₃.erase i₄).card + 1 = S₃.card := Finset.card_erase_add_one hi₄
        exact Or.inl ⟨S₃.erase i₄, by omega, hr₄'⟩
      · exact Or.inl ⟨S₄, by omega, hr₄'⟩
  · have he2 : (x + z₂) + y₂ - ∑ j ∈ S₂, w j ∈ ballOn P₂ (2 * r₂) := by
      simpa [show (x + z₂) + y₂ = x + y₂ + z₂ by abel] using hr₂'
    obtain ⟨S₄, hS4c, hr₄⟩ := hstep34_shrink (by omega) he2
    exact Or.inl ⟨S₄, by omega, hr₄⟩

/-- Four successive `short_sum_matching` calls (`qMax = 6, 5, 4, 3`) on alphabet `V` and shift
families `X + 3•V`, `X + 2•V`, `X + 1•V`, `X`, producing `(F', r')` and four exceptional-set
maps `X₁, X₂, X₃, X₄ : G → Finset G`. -/
lemma four_candidate_sets {X V F_E : Finset G} {r_E c d q : ℕ}
    (h0V : (0 : G) ∈ V) (hrE : 1 ≤ r_E) (hcd : V.card ≤ c * d) (hc : 0 < c) (hd : 0 < d)
    (hq : X.card * V.card ^ 9 * d ^ 7 < 4 ^ q) :
    ∃ (F' : Finset G) (r' : ℕ) (X₁ X₂ X₃ X₄ : G → Finset G),
      F_E ⊆ F' ∧ r_E ≤ r' ∧ r' ≤ 3000 * r_E ∧
      (F' \ F_E).card ≤ 44 * q * c ∧
      (∀ h, (X₁ h).card ≤ 7 * (14 * d ^ 7 + 1) ^ 6) ∧
      (∀ h, (X₂ h).card ≤ 6 * (12 * d ^ 6 + 1) ^ 5) ∧
      (∀ h, (X₃ h).card ≤ 5 * (10 * d ^ 5 + 1) ^ 4) ∧
      (∀ h, (X₄ h).card ≤ 4 * (8 * d ^ 4 + 1) ^ 3) ∧
      ∀ (x y₁ z₁ y₂ z₂ : G) (w : Fin 6 → G),
        x ∈ X → y₁ ∈ V → z₁ ∈ V → y₂ ∈ V → z₂ ∈ V →
          (∀ i : Fin 6, w i ∈ V) →
        x + y₁ + z₁ + y₂ + z₂ - ∑ i : Fin 6, w i ∈ ballOn F_E (6 * r_E) →
        x ∉ (V ∪ {0}) + ballOn F' r' →
        (∀ a ∈ X₁ (x + z₁ + y₂ + z₂), y₁ - a ∉ ballOn F' r') →
        (∀ a ∈ X₂ (x + y₂ + z₂), z₁ - a ∉ ballOn F' r') →
        (∀ a ∈ X₃ (x + z₂), y₂ - a ∉ ballOn F' r') →
        (∀ a ∈ X₄ x, z₂ - a ∉ ballOn F' r') →
        ∃ (i₁ i₂ i₃ i₄ : Fin 6) (S₄ : Finset (Fin 6)),
          S₄.card = 2 ∧
          (i₁ ∉ S₄ ∧ i₂ ∉ S₄ ∧ i₃ ∉ S₄ ∧ i₄ ∉ S₄ ∧
            i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧
              i₂ ≠ i₄ ∧ i₃ ≠ i₄) ∧
          y₁ - w i₁ ∈ ballOn F' r' ∧
          z₁ - w i₂ ∈ ballOn F' r' ∧
          y₂ - w i₃ ∈ ballOn F' r' ∧
          z₂ - w i₄ ∈ ballOn F' r' ∧
          x - ∑ j ∈ S₄, w j ∈ ballOn F' r' := by
  have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨0, h0V⟩
  have hq_ok : ∀ a b : ℕ, a ≤ 3 → b ≤ 6 →
      ((X + a • V) - b • V).card * d ^ (b + 1) < 4 ^ q := by
    intro a b ha hb
    have hcardX_le : ((X + a • V) - b • V).card ≤ X.card * V.card ^ 9 := by
      calc ((X + a • V) - b • V).card
          ≤ (X + a • V).card * (b • V).card := Finset.card_sub_le
        _ ≤ (X.card * (a • V).card) * (b • V).card :=
            Nat.mul_le_mul_right _ Finset.card_add_le
        _ ≤ (X.card * V.card ^ a) * V.card ^ b :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (card_nsmul_le a)) (card_nsmul_le b)
        _ = X.card * V.card ^ (a + b) := by rw [mul_assoc, ← pow_add]
        _ ≤ X.card * V.card ^ 9 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hVpos (by omega))
    exact (Nat.mul_le_mul hcardX_le (Nat.pow_le_pow_right hd (by omega))).trans_lt hq
  obtain ⟨D₁, hD₁, hm₁⟩ :=
      short_sum_matching V (X + 3 • V) F_E 6 (6 * r_E) c d q h0V hcd hc hd
    (hq_ok 3 6 le_rfl le_rfl)
  let P₁ := F_E ∪ D₁
  obtain ⟨r₁, hr₁_def⟩ : ∃ n : ℕ, n = 2 * (6 * r_E) + 6 + 1 := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂, hm₂⟩ :=
      short_sum_matching V (X + 2 • V) P₁ 5 (2 * r₁) c d q h0V hcd hc hd
    (hq_ok 2 5 (by omega) (by omega))
  let P₂ := P₁ ∪ D₂
  obtain ⟨r₂, hr₂_def⟩ : ∃ n : ℕ, n = 2 * (2 * r₁) + 5 + 1 := ⟨_, rfl⟩
  obtain ⟨D₃, hD₃, hm₃⟩ :=
      short_sum_matching V (X + 1 • V) P₂ 4 (2 * r₂) c d q h0V hcd hc hd
    (hq_ok 1 4 (by omega) (by omega))
  let P₃ := P₂ ∪ D₃
  obtain ⟨r₃, hr₃_def⟩ : ∃ n : ℕ, n = 2 * (2 * r₂) + 4 + 1 := ⟨_, rfl⟩
  obtain ⟨D₄, hD₄, hm₄⟩ :=
      short_sum_matching V (X + 0 • V) P₃ 3 (2 * r₃) c d q h0V hcd hc hd
    (hq_ok 0 3 (by omega) (by omega))
  let F' := P₃ ∪ D₄
  obtain ⟨r₄, hr₄_def⟩ : ∃ n : ℕ, n = 2 * (2 * r₃) + 3 + 1 := ⟨_, rfl⟩
  obtain ⟨r', hr'_def⟩ : ∃ n : ℕ, n = 2 * r₄ := ⟨_, rfl⟩
  obtain ⟨X₁, hX₁c, hX₁s⟩ := extract_candidates hm₁
  obtain ⟨X₂, hX₂c, hX₂s⟩ := extract_candidates hm₂
  obtain ⟨X₃, hX₃c, hX₃s⟩ := extract_candidates hm₃
  obtain ⟨X₄, hX₄c, hX₄s⟩ := extract_candidates hm₄
  have hFE_sub : F_E ⊆ F' :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
  have hP1F : P₁ ⊆ F' :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hP2F : P₂ ⊆ F' := Finset.subset_union_left.trans Finset.subset_union_left
  have hP3F : P₃ ⊆ F' := Finset.subset_union_left
  have hr1_le : r₁ ≤ r' := by omega
  have hr2_le : r₂ ≤ r' := by omega
  have hr3_le : r₃ ≤ r' := by omega
  have hr4_le : r₄ ≤ r' := by omega
  have hrE_le : r_E ≤ r' := by omega
  have hr'_le : r' ≤ 3000 * r_E := by omega
  have hX₁s' : ∀ h ∈ X + 3 • V, ∀ (y : G) (w : Fin 6 → G) (S : Finset (Fin 6)),
      y ∈ V → (∀ i ∈ S, w i ∈ V) → S.card ≤ 6 →
      h + y - ∑ i ∈ S, w i ∈ ballOn F_E (6 * r_E) →
      (∃ a ∈ X₁ h, y - a ∈ ballOn P₁ r₁) ∨
      (∃ i ∈ S, y - w i ∈ ballOn P₁ r₁ ∧
        h - ∑ j ∈ S.erase i, w j ∈ ballOn P₁ (2 * r₁)) ∨
      (∃ S' ⊆ S, S'.card + 2 ≤ S.card ∧
        h - ∑ j ∈ S', w j ∈ ballOn P₁ (2 * r₁)) := by
    rw [hr₁_def]; exact hX₁s
  have hX₂s' : ∀ h ∈ X + 2 • V, ∀ (y : G) (w : Fin 6 → G) (S : Finset (Fin 6)),
      y ∈ V → (∀ i ∈ S, w i ∈ V) → S.card ≤ 5 →
      h + y - ∑ i ∈ S, w i ∈ ballOn P₁ (2 * r₁) →
      (∃ a ∈ X₂ h, y - a ∈ ballOn P₂ r₂) ∨
      (∃ i ∈ S, y - w i ∈ ballOn P₂ r₂ ∧
        h - ∑ j ∈ S.erase i, w j ∈ ballOn P₂ (2 * r₂)) ∨
      (∃ S' ⊆ S, S'.card + 2 ≤ S.card ∧
        h - ∑ j ∈ S', w j ∈ ballOn P₂ (2 * r₂)) := by
    rw [hr₂_def]; exact hX₂s
  have hX₃s' : ∀ h ∈ X + 1 • V, ∀ (y : G) (w : Fin 6 → G) (S : Finset (Fin 6)),
      y ∈ V → (∀ i ∈ S, w i ∈ V) → S.card ≤ 4 →
      h + y - ∑ i ∈ S, w i ∈ ballOn P₂ (2 * r₂) →
      (∃ a ∈ X₃ h, y - a ∈ ballOn P₃ r₃) ∨
      (∃ i ∈ S, y - w i ∈ ballOn P₃ r₃ ∧
        h - ∑ j ∈ S.erase i, w j ∈ ballOn P₃ (2 * r₃)) ∨
      (∃ S' ⊆ S, S'.card + 2 ≤ S.card ∧
        h - ∑ j ∈ S', w j ∈ ballOn P₃ (2 * r₃)) := by
    rw [hr₃_def]; exact hX₃s
  have hX₄s' : ∀ h ∈ X + 0 • V, ∀ (y : G) (w : Fin 6 → G) (S : Finset (Fin 6)),
      y ∈ V → (∀ i ∈ S, w i ∈ V) → S.card ≤ 3 →
      h + y - ∑ i ∈ S, w i ∈ ballOn P₃ (2 * r₃) →
      (∃ a ∈ X₄ h, y - a ∈ ballOn F' r₄) ∨
      (∃ i ∈ S, y - w i ∈ ballOn F' r₄ ∧
        h - ∑ j ∈ S.erase i, w j ∈ ballOn F' r') ∨
      (∃ S' ⊆ S, S'.card + 2 ≤ S.card ∧ h - ∑ j ∈ S', w j ∈ ballOn F' r') := by
    rw [hr'_def, hr₄_def]; exact hX₄s
  have hFdiff : (F' \ F_E).card ≤ 44 * q * c := by
    have hsub : F' \ F_E ⊆ D₁ ∪ (D₂ ∪ (D₃ ∪ D₄)) := by
      intro x hx
      obtain ⟨hxF, hxE⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp hxF with hthird | hfourth
      · rcases Finset.mem_union.mp hthird with hright | hthird'
        · rcases Finset.mem_union.mp hright with hcardX_le | hright'
          · exact Finset.mem_union_left _ ((Finset.mem_union.mp hcardX_le).resolve_left hxE)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hright')
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left
            _ hthird'))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ hfourth))
    have hcard' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hright := Finset.card_union_le D₂ (D₃ ∪ D₄)
    have hcard'' := Finset.card_union_le D₃ D₄
    have hsum : D₁.card + D₂.card + D₃.card + D₄.card ≤ 44 * q * c := by
      nlinarith only [hD₁, hD₂, hD₃, hD₄]
    omega
  have hX₁c' : ∀ h, (X₁ h).card ≤ 7 * (14 * d ^ 7 + 1) ^ 6 := fun h => by
    have := hX₁c h; rwa [show 2 * (6 + 1) = 14 by rfl] at this
  have hX₂c' : ∀ h, (X₂ h).card ≤ 6 * (12 * d ^ 6 + 1) ^ 5 := fun h => by
    have := hX₂c h; rwa [show 2 * (5 + 1) = 12 by rfl] at this
  have hX₃c' : ∀ h, (X₃ h).card ≤ 5 * (10 * d ^ 5 + 1) ^ 4 := fun h => by
    have := hX₃c h; rwa [show 2 * (4 + 1) = 10 by rfl] at this
  have hX₄c' : ∀ h, (X₄ h).card ≤ 4 * (8 * d ^ 4 + 1) ^ 3 := fun h => by
    have := hX₄c h; rwa [show 2 * (3 + 1) = 8 by rfl] at this
  refine ⟨F', r', X₁, X₂, X₃, X₄, hFE_sub, hrE_le, hr'_le, hFdiff,
    hX₁c', hX₂c', hX₃c', hX₄c', ?_⟩
  intro x y₁ z₁ y₂ z₂ w hxX hy₁ hz₁ hy₂ hz₂ hwV hsum hxNotSing hno1 hno2 hno3 hno4
  have hh1 : x + z₁ + y₂ + z₂ ∈ X + 3 • V := by
    have hV_mem : z₁ + y₂ + z₂ ∈ 3 • V := by
      rw [show (3 : ℕ) • V = V + V + V by rw [succ_nsmul, succ_nsmul, one_nsmul, add_assoc]]
      exact Finset.add_mem_add (Finset.add_mem_add hz₁ hy₂) hz₂
    rw [show x + z₁ + y₂ + z₂ = x + (z₁ + y₂ + z₂) by abel]
    exact Finset.add_mem_add hxX hV_mem
  have hh2 : x + y₂ + z₂ ∈ X + 2 • V := by
    have hright : y₂ + z₂ ∈ 2 • V := by rw [two_nsmul]; exact Finset.add_mem_add hy₂ hz₂
    rw [show x + y₂ + z₂ = x + (y₂ + z₂) by abel]
    exact Finset.add_mem_add hxX hright
  have hh3 : x + z₂ ∈ X + 1 • V := by rw [one_nsmul]; exact Finset.add_mem_add hxX hz₂
  have hh4 : x ∈ X + 0 • V := by simp [hxX]
  have hno_small : ∀ (S : Finset (Fin 6)), S.card ≤ 1 →
      x - ∑ j ∈ S, w j ∈ ballOn F' r' →
      False := by
    intro S hSc herr
    apply hxNotSing
    have hsumV : (∑ j ∈ S, w j) ∈ V ∪ {0} := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
      · simp
      · have hS1 : S = {j₀} := by
          obtain ⟨a, ha⟩ :=
              Finset.card_eq_one.mp (le_antisymm hSc (Finset.card_pos.mpr ⟨j₀, hj₀⟩))
          subst ha; exact congrArg singleton (Finset.mem_singleton.mp hj₀).symm
        rw [hS1, Finset.sum_singleton]; exact Finset.mem_union_left _ (hwV j₀)
    rw [show x = (∑ j ∈ S, w j) + (x - ∑ j ∈ S, w j) by abel]
    exact Finset.add_mem_add hsumV herr
  have hst1 : (x + z₁ + y₂ + z₂) + y₁ - ∑ i ∈ (Finset.univ : Finset (Fin 6)), w i ∈
      ballOn F_E (6 * r_E) := by
    simpa [show (x + z₁ + y₂ + z₂) + y₁ - ∑ i : Fin 6, w i =
      x + y₁ + z₁ + y₂ + z₂ - ∑ i : Fin 6, w i by abel] using hsum
  have hcard := fun {S : Finset (Fin 6)} (hS5 : S.card ≤ 5)
      (he1 : (x + y₂ + z₂) + z₁ - ∑ j ∈ S, w j ∈ ballOn P₁ (2 * r₁)) =>
    extend_candidates (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) (r' := r')
      hP2F hP3F hr2_le hr3_le hr4_le hno2 hno3 hno4
      (fun S' hSc he => hX₂s' _ hh2 z₁ w S' hz₁ (fun i _ => hwV i) hSc he)
      (fun S' hSc he => hX₃s' _ hh3 y₂ w S' hy₂ (fun i _ => hwV i) hSc he)
      (fun S' hSc he => hX₄s' _ hh4 z₂ w S' hz₂ (fun i _ => hwV i) hSc he) hS5 he1
  rcases hX₁s' _ hh1 y₁ w Finset.univ hy₁ (fun i _ => hwV i) (by simp) hst1 with
    ⟨a, ha, hya⟩ | ⟨i₁, hi₁, hm₁', hr₁'⟩ | ⟨S₁, _, hS1c, hr₁'⟩
  · exact absurd (ballOn_mono hP1F hr1_le hya) (hno1 a ha)
  · have hS1_card : (Finset.univ.erase i₁).card = 5 := by
      rw [Finset.card_erase_of_mem hi₁, Finset.card_univ, Fintype.card_fin]
    have he1 : (x + y₂ + z₂) + z₁ - ∑ j ∈ Finset.univ.erase i₁, w j ∈
        ballOn P₁ (2 * r₁) := by
      simpa [show (x + y₂ + z₂) + z₁ = x + z₁ + y₂ + z₂ by abel] using hr₁'
    rcases hcard (by omega) he1 with ⟨S₄, hS4c, hr₄⟩ |
      ⟨i₂, i₃, i₄, S₄, hi₂, hi₃, hi₄, hS4eq, hm₂', hm₃', hm₄', hr₄⟩
    · exact absurd hr₄ (fun h => hno_small S₄ (by omega) h)
    · have hi12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
      have hi13 : i₁ ≠ i₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₃).2).1.symm
      have hi23 : i₂ ≠ i₃ := (Finset.mem_erase.mp hi₃).1.symm
      have hi14 : i₁ ≠ i₄ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi₄).2).2).1.symm
      have hi24 : i₂ ≠ i₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₄).2).1.symm
      have hi34 : i₃ ≠ i₄ := (Finset.mem_erase.mp hi₄).1.symm
      have hS4_card : S₄.card = 2 := by
        rw [hS4eq, Finset.card_erase_of_mem hi₄, Finset.card_erase_of_mem hi₃,
          Finset.card_erase_of_mem hi₂, hS1_card]
      refine ⟨i₁, i₂, i₃, i₄, S₄, hS4_card,
        ⟨?_, ?_, ?_, ?_, hi12, hi13, hi14, hi23, hi24, hi34⟩,
        ballOn_mono hP1F hr1_le hm₁', hm₂', hm₃', hm₄', hr₄⟩ <;>
        · rw [hS4eq]; simp
  · have hS1_le4 : S₁.card ≤ 4 := by
      have : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
      omega
    have he1 : (x + y₂ + z₂) + z₁ - ∑ j ∈ S₁, w j ∈ ballOn P₁ (2 * r₁) := by
      simpa [show (x + y₂ + z₂) + z₁ = x + z₁ + y₂ + z₂ by abel] using hr₁'
    rcases hcard (by omega) he1 with ⟨S₄, hS4c, hr₄⟩ |
      ⟨i₂, i₃, i₄, S₄, hi₂, hi₃, hi₄, hS4eq, _, _, _, hr₄⟩
    · exact absurd hr₄ (fun h => hno_small S₄ (by omega) h)
    · have hS4_le1 : S₄.card ≤ 1 := by
        rw [hS4eq, Finset.card_erase_of_mem hi₄, Finset.card_erase_of_mem hi₃,
          Finset.card_erase_of_mem hi₂]
        omega
      exact absurd hr₄ (fun h => hno_small S₄ hS4_le1 h)

/-- Heavy-degree and singleton pruning bounds on `T₀ ⊆ X ⊆ R_S` under `PackingHalted`. -/
lemma heavy_and_sing_bounds {R_S X V'_raw F₀ F' : Finset G}
    {r₀ r' M_mark M_rad D_thr : ℕ} {θ : ℝ}
    (hXsub : X ⊆ R_S) (hF0F : F₀ ⊆ F') (hr'1 : 1 ≤ r')
    (hPack : PackingHalted R_S F₀ r₀ M_mark M_rad θ)
    (hFdiff_cap : (F' \ F₀).card + 2 * R_S.card / (D_thr + 1) ≤ M_mark)
    (h10r' : 10 * r' + 2 ≤ M_rad * r₀)
    (leftPoint rightPoint : G → G)
    (hyz : ∀ x ∈ X, leftPoint x ∈ V'_raw ∧ rightPoint x ∈ V'_raw ∧
      x - (leftPoint x + rightPoint x) ∈ ballOn F' r') :
    let T₀ := X.filter fun x => ∀ y ∈ R_S, y ≠ x → x - y ∉ ballOn F' (10 * r')
    let P_of := partnerSet T₀ F' r' leftPoint rightPoint
    let T_clean := T₀.filter fun t =>
      (P_of (leftPoint t)).card ≤ D_thr ∧ (P_of (rightPoint t)).card ≤ D_thr ∧
      t ∉ (V'_raw ∪ {0}) + ballOn F' r'
    ((X \ T₀).card : ℝ) ≤ θ * (R_S.card : ℝ) ∧
    ((T₀ \ T_clean).card : ℝ) ≤ 2 * θ * (R_S.card : ℝ) + 3 * (V'_raw.card : ℝ) + 1 := by
  classical
  intro T₀ P_of T_clean
  have hF_un : F' = F₀ ∪ (F' \ F₀) := (Finset.union_sdiff_of_subset hF0F).symm
  have hXT0 : ((X \ T₀).card : ℝ) ≤ θ * (R_S.card : ℝ) := by
    have hsub : X \ T₀ ⊆ R_S.filter fun x =>
        ∃ y ∈ R_S, y ≠ x ∧ x - y ∈ ballOn (F₀ ∪ (F' \ F₀)) (M_rad * r₀) := by
      intro x hx; obtain ⟨hxX, hnot⟩ := Finset.mem_sdiff.mp hx
      have hex : ∃ y ∈ R_S, y ≠ x ∧ x - y ∈ ballOn F' (10 * r') := by
        by_contra hno; push Not at hno
        exact hnot (Finset.mem_filter.mpr ⟨hxX, hno⟩)
      obtain ⟨y, hyS, hne', hdiff⟩ := hex
      exact Finset.mem_filter.mpr ⟨hXsub hxX, y, hyS, hne',
        ballOn_mono (by rw [← hF_un]) (by omega) hdiff⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((X \ T₀).card : ℝ) ≤ _).trans
      (hPack (F' \ F₀) (Nat.le_trans (Nat.le_add_right _ _) hFdiff_cap))
  have hiso : ∀ a ∈ T₀, ∀ b ∈ T₀, a - b ∈ ballOn F' (10 * r') → a = b := by
    intro a ha b hb hdiff
    by_contra hne
    exact (Finset.mem_filter.mp ha).2 b (hXsub (Finset.mem_filter.mp hb).1) (Ne.symm hne) hdiff
  let Y_heavy := V'_raw.filter fun v => D_thr < (P_of v).card
  let P_sep (S : Finset G) : Prop :=
    S ⊆ Y_heavy ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u - v ∉ ballOn F' (4 * r')
  let cands := Y_heavy.powerset.filter P_sep
  have hc_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _, by simp⟩⟩
  obtain ⟨Y_sep, hYmem, hYmax⟩ := cands.exists_max_image Finset.card hc_ne
  obtain ⟨hYsub, hYsep⟩ := (Finset.mem_filter.mp hYmem).2
  have hYcov : Y_heavy ⊆ Y_sep + ballOn F' (4 * r') := by
    intro v hv
    by_cases hvS : v ∈ Y_sep
    · exact Finset.mem_add.mpr ⟨v, hvS, 0, zero_mem_ballOn _ _, add_zero v⟩
    · by_contra hmiss
      have hP : P_sep (insert v Y_sep) := by
        refine ⟨Finset.insert_subset hv hYsub, fun a ha b hb hab => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · intro hdiff; exact hmiss (Finset.mem_add.mpr ⟨b, hb', a - b, hdiff, by abel⟩)
        · intro hdiff
          exact hmiss (Finset.mem_add.mpr ⟨a, ha', b - a, ballOn_sub_symm hdiff, by abel⟩)
        · exact hYsep a ha' b hb' hab
      have hle :=
          hYmax (insert v Y_sep) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP.1, hP⟩)
      rw [Finset.card_insert_of_notMem hvS] at hle; omega
  have hYsep_card : Y_sep.card ≤ 2 * R_S.card / (D_thr + 1) := by
    let pairs : Finset (Bool × G) := Finset.univ ×ˢ T₀
    let hit (v : G) : Finset (Bool × G) := pairs.filter fun p =>
      (if p.1 then leftPoint p.2 else rightPoint p.2) - v ∈ ballOn F' (2 * r')
    have hdisj : Set.PairwiseDisjoint (Y_sep : Set G) hit := by
      intro u hu v hv huv
      exact disjoint_left.mpr fun p hpu hpv => by
        have hfilter := (Finset.mem_filter.mp hpu).2
        have hfilter' := (Finset.mem_filter.mp hpv).2
        have hdiff := sub_mem_ballOn hfilter' hfilter
        have halg : ((if p.1 then leftPoint p.2 else rightPoint p.2) - v) -
            ((if p.1 then leftPoint p.2 else rightPoint p.2) - u) = u - v := by abel
        rw [halg, show 2 * r' + 2 * r' = 4 * r' by omega] at hdiff
        exact hYsep u hu v hv huv hdiff
    have hhit_ge : ∀ v ∈ Y_sep, D_thr + 1 ≤ (hit v).card := by
      intro v hv
      have hsubP : P_of v ⊆ (hit v).image fun p => if p.1 then rightPoint p.2 else
        leftPoint p.2 := by
        intro w hw
        obtain ⟨a, ha, hwa⟩ := Finset.mem_biUnion.mp hw
        rcases Finset.mem_union.mp hwa with hy | hz
        · split_ifs at hy with hcond
          · rw [Finset.mem_singleton.mp hy]
            exact Finset.mem_image.mpr ⟨(true, a),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ha⟩, hcond⟩,
                rfl⟩
          · exact absurd hy (Finset.notMem_empty _)
        · split_ifs at hz with hcond
          · rw [Finset.mem_singleton.mp hz]
            exact Finset.mem_image.mpr ⟨(false, a),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ha⟩, hcond⟩,
                rfl⟩
          · exact absurd hz (Finset.notMem_empty _)
      have hgt : D_thr < (P_of v).card := (Finset.mem_filter.mp (hYsub hv)).2
      have hle := (Finset.card_le_card hsubP).trans Finset.card_image_le
      omega
    have hmul : Y_sep.card * (D_thr + 1) ≤ 2 * R_S.card := by
      have hcardY_le : Y_sep.card * (D_thr + 1) ≤ (Y_sep.biUnion hit).card := by
        rw [Finset.card_biUnion hdisj]
        calc Y_sep.card * (D_thr + 1) = ∑ _v ∈ Y_sep, (D_thr + 1) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ Y_sep, (hit v).card := Finset.sum_le_sum hhit_ge
      have hcardY_le' : (Y_sep.biUnion hit).card ≤ pairs.card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
      have hcardpairs_le : pairs.card ≤ 2 * R_S.card := by
        dsimp only [pairs]; rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
        exact Nat.mul_le_mul_left 2 (Finset.card_le_card ((Finset.filter_subset _ _).trans hXsub))
      exact hcardY_le.trans (hcardY_le'.trans hcardpairs_le)
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos D_thr)).mpr hmul
  have hH_side : ∀ (sel oth : G → G),
      (∀ t ∈ T₀, sel t ∈ V'_raw ∧ oth t ∈ V'_raw ∧
        t - (sel t + oth t) ∈ ballOn F' r') →
      ((T₀.filter fun t =>
        sel t ∈ Y_heavy).card : ℝ) ≤ θ * (R_S.card : ℝ) + (V'_raw.card : ℝ) := by
    intro sel oth hso
    let H := T₀.filter fun t => sel t ∈ Y_heavy
    let H_dup := H.filter fun t => ∃ t' ∈ H, t' ≠ t ∧ oth t' = oth t
    let H_uniq := H \ H_dup
    have huniq_le : H_uniq.card ≤ V'_raw.card := by
      have hinj : Set.InjOn oth (H_uniq : Set G) := by
        intro t₁ hfst t₂ hsnd heq
        by_contra hne
        exact (Finset.mem_sdiff.mp hfst).2 (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hfst).1, t₂, (Finset.mem_sdiff.mp hsnd).1, Ne.symm hne,
            heq.symm⟩)
      have him : H_uniq.image oth ⊆ V'_raw := fun v hv => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
        exact (hso t (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1).2.1
      calc H_uniq.card = (H_uniq.image oth).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ V'_raw.card := Finset.card_le_card him
    have hdup_le : (H_dup.card : ℝ) ≤ θ * (R_S.card : ℝ) := by
      have hsub : H_dup ⊆ R_S.filter fun x => ∃ y ∈ R_S, y ≠ x ∧
          x - y ∈ ballOn (F₀ ∪ ((F' \ F₀) ∪ Y_sep)) (M_rad * r₀) := by
        intro t ht
        obtain ⟨htH, t', ht'H, hne', hoth⟩ := Finset.mem_filter.mp ht
        obtain ⟨htT, htY⟩ := Finset.mem_filter.mp htH
        obtain ⟨ht'T, ht'Y⟩ := Finset.mem_filter.mp ht'H
        obtain ⟨u, hu, e₁, he₁, hsu⟩ := Finset.mem_add.mp (hYcov htY)
        obtain ⟨v, hv, e₂, he₂, hsv⟩ := Finset.mem_add.mp (hYcov ht'Y)
        have hF_in : F' ⊆ F₀ ∪ ((F' \ F₀) ∪ Y_sep) := by
          intro a ha; by_cases hzero : a ∈ F₀
          · exact Finset.mem_union_left _ hzero
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hzero⟩))
        have hY_in : Y_sep ⊆ F₀ ∪ ((F' \ F₀) ∪ Y_sep) :=
          Finset.subset_union_right.trans Finset.subset_union_right
        have hball1 := sub_mem_ballOn (hso t htT).2.2 (hso t' ht'T).2.2
        have hball2 := sub_mem_ballOn he₁ he₂
        have hball3 :=
            sub_mem_ballOn (mem_ballOn_one (hY_in hu)) (mem_ballOn_one (hY_in hv))
        have hcomb := add_mem_ballOn
          (ballOn_mono hF_in le_rfl (add_mem_ballOn hball1 hball2)) hball3
        have halg : (t - (sel t + oth t) - (t' - (sel t' + oth t')) + (e₁ - e₂)) + (u - v) =
            t - t' := by
          rw [← hsu, ← hsv, hoth]; abel
        rw [halg] at hcomb
        exact Finset.mem_filter.mpr ⟨hXsub (Finset.mem_filter.mp htT).1, t',
          hXsub (Finset.mem_filter.mp ht'T).1, hne',
          ballOn_mono Subset.rfl (by omega) hcomb⟩
      have hcard_mark : ((F' \ F₀) ∪ Y_sep).card ≤ M_mark :=
        (Finset.card_union_le _ _).trans ((Nat.add_le_add_left hYsep_card _).trans hFdiff_cap)
      exact (by exact_mod_cast Finset.card_le_card hsub : (H_dup.card : ℝ) ≤ _).trans
        (hPack ((F' \ F₀) ∪ Y_sep) hcard_mark)
    have hsplit : (H_dup.card : ℝ) + (H_uniq.card : ℝ) = (H.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)] : H_dup.card + H_uniq.card =
          H.card)
    have huniqR : (H_uniq.card : ℝ) ≤ (V'_raw.card : ℝ) := by exact_mod_cast huniq_le
    linarith only [hsplit, hdup_le, huniqR]
  let H_sing := T₀.filter fun t => t ∈ (V'_raw ∪ {0}) + ballOn F' r'
  have hHsing_le : H_sing.card ≤ V'_raw.card + 1 := by
    have hex : ∀ t : ↥H_sing, ∃ v ∈ V'_raw ∪ {0}, t.val - v ∈ ballOn F' r' :=
        fun t => by
      obtain ⟨v, hv, e, he, hsum⟩ := Finset.mem_add.mp (Finset.mem_filter.mp t.prop).2
      exact ⟨v, hv, by rwa [show t.val - v = e by rw [← hsum]; abel]⟩
    choose g hgV hgd using hex
    have hginj : Function.Injective g := by
      intro t₁ t₂ heq
      have hfilter := hgd t₁; have hfilter' := hgd t₂; rw [heq] at hfilter
      have hdiff := sub_mem_ballOn hfilter hfilter'
      rw [show t₁.val - g t₂ - (t₂.val - g t₂) = t₁.val - t₂.val by abel] at hdiff
      exact Subtype.ext (hiso t₁.val (Finset.mem_filter.mp t₁.prop).1
        t₂.val (Finset.mem_filter.mp t₂.prop).1 (ballOn_mono Subset.rfl (by omega) hdiff))
    have him : Finset.univ.image g ⊆ V'_raw ∪ {0} := fun v hv => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv; exact hgV t
    calc H_sing.card = Fintype.card ↥H_sing := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj]; simp
      _ ≤ (V'_raw ∪ {0}).card := Finset.card_le_card him
      _ ≤ V'_raw.card + 1 := (Finset.card_union_le _ _).trans (by simp)
  have hcov_diff : T₀ \ T_clean ⊆
      (T₀.filter fun t => leftPoint t ∈ Y_heavy) ∪
      ((T₀.filter fun t => rightPoint t ∈ Y_heavy) ∪ H_sing) := by
    intro t ht
    obtain ⟨htT, hnot⟩ := Finset.mem_sdiff.mp ht
    have hyzT := hyz t (Finset.mem_filter.mp htT).1
    by_cases hy : (P_of (leftPoint t)).card ≤ D_thr
    · by_cases hz : (P_of (rightPoint t)).card ≤ D_thr
      · refine Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htT, ?_⟩))
        by_contra hns
        exact hnot (Finset.mem_filter.mpr ⟨htT, hy, hz, hns⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨htT,
            Finset.mem_filter.mpr ⟨hyzT.2.1, Nat.lt_of_not_le hz⟩⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨htT, Finset.mem_filter.mpr ⟨hyzT.1, Nat.lt_of_not_le hy⟩⟩)
  have hH1p := hH_side leftPoint rightPoint fun t ht => hyz t (Finset.mem_filter.mp ht).1
  have hH1m := hH_side rightPoint leftPoint fun t ht => by
    have h := hyz t (Finset.mem_filter.mp ht).1
    exact ⟨h.2.1, h.1, by rw [add_comm (rightPoint t) (leftPoint t)]; exact h.2.2⟩
  have hcard_un : ((T₀ \ T_clean).card : ℝ) ≤
      ((T₀.filter fun t => leftPoint t ∈ Y_heavy).card : ℝ) +
      ((T₀.filter fun t => rightPoint t ∈ Y_heavy).card : ℝ) + (H_sing.card : ℝ) := by
    have hcard := (Finset.card_le_card hcov_diff).trans (Finset.card_union_le _ _)
    have hcard' := Finset.card_union_le (T₀.filter fun t => rightPoint t ∈ Y_heavy) H_sing
    have : (T₀ \ T_clean).card ≤ (T₀.filter fun t => leftPoint t ∈ Y_heavy).card +
        (T₀.filter fun t => rightPoint t ∈ Y_heavy).card + H_sing.card := by omega
    exact_mod_cast this
  have hsingR : (H_sing.card : ℝ) ≤ (V'_raw.card : ℝ) + 1 := by exact_mod_cast hHsing_le
  exact ⟨hXT0, by linarith only [hcard_un, hH1p, hH1m, hsingR]⟩

/-- Fiber bound (stages 1 & 3): at most `|V'_raw| * M` elements `t ∈ T_clean` satisfy `∃ a ∈
X_of (rightPoint t), leftPoint t - a ∈ B_{r'}(F')`. -/
private lemma card_filter_y_bad_le {T₀ T_clean V'_raw F' : Finset G} {r' M : ℕ}
    (hTsub : T_clean ⊆ T₀)
    (hiso : ∀ a ∈ T₀, ∀ b ∈ T₀, a - b ∈ ballOn F' (10 * r') → a = b)
    (leftPoint rightPoint : G → G)
    (hyz : ∀ t ∈ T₀, leftPoint t ∈ V'_raw ∧ rightPoint t ∈ V'_raw ∧
      t - (leftPoint t + rightPoint t) ∈ ballOn F' r')
    (X_of : G → Finset G) (hXM : ∀ z, (X_of z).card ≤ M) :
    (T_clean.filter fun t => ∃ a ∈ X_of (rightPoint t), leftPoint t - a ∈
      ballOn F' r').card ≤
      V'_raw.card * M := by
  let S := T_clean.filter fun t => ∃ a ∈ X_of (rightPoint t), leftPoint t - a ∈ ballOn F' r'
  have hfib := Finset.card_eq_sum_card_fiberwise (f := rightPoint) (s := S) (t := V'_raw)
    (fun t ht => (hyz t (hTsub (Finset.mem_filter.mp ht).1)).2.1)
  rw [hfib]
  calc ∑ z₀ ∈ V'_raw, (S.filter fun t => rightPoint t = z₀).card
      ≤ ∑ _z₀ ∈ V'_raw, M := by
        refine Finset.sum_le_sum fun z₀ _ => ?_
        let Fz := S.filter fun t => rightPoint t = z₀
        have hex : ∀ t : ↥Fz, ∃ a ∈ X_of z₀, leftPoint t.val - a ∈ ballOn F' r' :=
            fun t => by
          obtain ⟨htS, htz⟩ := Finset.mem_filter.mp t.prop
          rw [← htz]; exact (Finset.mem_filter.mp htS).2
        choose g hgX hgd using hex
        have hginj : Function.Injective g := by
          intro t₁ t₂ heq
          have hgdSpec := hgd t₁; have hgdSpec' := hgd t₂; rw [heq] at hgdSpec
          have hy_diff := sub_mem_ballOn hgdSpec hgdSpec'
          rw [show leftPoint t₁.val - g t₂ - (leftPoint t₂.val - g t₂) =
            leftPoint t₁.val - leftPoint t₂.val by abel,
            ← two_mul] at hy_diff
          have hz_eq : rightPoint t₁.val - rightPoint t₂.val ∈ ballOn F' (2 * r') := by
            rw [(Finset.mem_filter.mp t₁.prop).2, (Finset.mem_filter.mp t₂.prop).2, sub_self]
            exact zero_mem_ballOn _ _
          have ht₁T := hTsub (Finset.mem_filter.mp (Finset.mem_filter.mp t₁.prop).1).1
          have ht₂T := hTsub (Finset.mem_filter.mp (Finset.mem_filter.mp t₂.prop).1).1
          exact Subtype.ext (eq_of_isolated_pair hiso ht₁T ht₂T
            (hyz _ ht₁T).2.2 (hyz _ ht₂T).2.2 hy_diff hz_eq)
        calc Fz.card = Fintype.card ↥Fz := (Fintype.card_coe _).symm
          _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj]; simp
          _ ≤ (X_of z₀).card := Finset.card_le_card (fun a ha => by
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha; exact hgX t)
          _ ≤ M := hXM z₀
    _ = V'_raw.card * M := by rw [Finset.sum_const, smul_eq_mul]

/-- Fiber bound (stages 2 & 4): at most `D_thr * M` elements `t ∈
  T_clean` satisfy `∃ a ∈ Xset,
rightPoint t - a ∈ B_{r'}(F')`. -/
private lemma card_filter_z_bad_le {T₀ T_clean V'_raw F' : Finset G} {r' D_thr M : ℕ}
    (hTsub : T_clean ⊆ T₀)
    (hiso : ∀ a ∈ T₀, ∀ b ∈ T₀, a - b ∈ ballOn F' (10 * r') → a = b)
    (leftPoint rightPoint : G → G)
    (hyz : ∀ t ∈ T₀, leftPoint t ∈ V'_raw ∧ rightPoint t ∈ V'_raw ∧
      t - (leftPoint t + rightPoint t) ∈ ballOn F' r')
    (hdeg : ∀ t ∈ T_clean, (partnerSet T₀ F' r' leftPoint rightPoint (rightPoint t)).card ≤
      D_thr)
    (Xset : Finset G) (hXM : Xset.card ≤ M) :
    (T_clean.filter fun t => ∃ a ∈ Xset, rightPoint t - a ∈ ballOn F' r').card ≤
      D_thr * M :=
      by
  let S := T_clean.filter fun t => ∃ a ∈ Xset, rightPoint t - a ∈ ballOn F' r'
  have hcov : S ⊆ Xset.biUnion fun a => T_clean.filter fun t => rightPoint t -
    a ∈ ballOn F' r' :=
      by
    intro t ht
    obtain ⟨htC, a, haX, hda⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨a, haX, Finset.mem_filter.mpr ⟨htC, hda⟩⟩
  calc S.card ≤ ∑ a ∈ Xset, (T_clean.filter fun t => rightPoint t - a ∈
    ballOn F' r').card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ Xset, D_thr := by
        refine Finset.sum_le_sum fun a _ => ?_
        let Fa := T_clean.filter fun t => rightPoint t - a ∈ ballOn F' r'
        change Fa.card ≤ D_thr
        rcases Fa.eq_empty_or_nonempty with he | ⟨t₀, ht₀⟩
        · rw [he, Finset.card_empty]; exact Nat.zero_le _
        · have ht₀C := (Finset.mem_filter.mp ht₀).1
          have ht₀d := (Finset.mem_filter.mp ht₀).2
          have hinj : Set.InjOn leftPoint (Fa : Set G) := by
            intro t₁ hfst t₂ hsnd hy_eq
            have h1d := (Finset.mem_filter.mp hfst).2
            have h2d := (Finset.mem_filter.mp hsnd).2
            have hz_diff := sub_mem_ballOn h1d h2d
            rw [show rightPoint t₁ - a - (rightPoint t₂ - a) =
              rightPoint t₁ - rightPoint t₂ by abel, ← two_mul] at hz_diff
            have hy_diff : leftPoint t₁ - leftPoint t₂ ∈ ballOn F' (2 * r') := by
              rw [hy_eq, sub_self]; exact zero_mem_ballOn _ _
            have ht₁T := hTsub (Finset.mem_filter.mp hfst).1
            have ht₂T := hTsub (Finset.mem_filter.mp hsnd).1
            exact eq_of_isolated_pair hiso ht₁T ht₂T
              (hyz _ ht₁T).2.2 (hyz _ ht₂T).2.2 hy_diff hz_diff
          have him : Fa.image leftPoint ⊆ partnerSet T₀ F' r' leftPoint rightPoint
            (rightPoint t₀) := by
            intro y hy
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
            have hzd := sub_mem_ballOn (Finset.mem_filter.mp ht).2 ht₀d
            rw [show rightPoint t - a - (rightPoint t₀ - a) = rightPoint t -
              rightPoint t₀ by abel, ← two_mul] at hzd
            exact Finset.mem_biUnion.mpr ⟨t, hTsub (Finset.mem_filter.mp ht).1,
              Finset.mem_union_right _ (by simp [hzd])⟩
          calc Fa.card = (Fa.image leftPoint).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (partnerSet T₀ F' r' leftPoint rightPoint (rightPoint t₀)).card :=
              Finset.card_le_card him
            _ ≤ D_thr := hdeg t₀ ht₀C
    _ = Xset.card * D_thr := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ D_thr * M := by rw [mul_comm]; exact Nat.mul_le_mul_left D_thr hXM

omit [AddCommGroup G] [DecidableEq G] in
/-- Fiberwise bound on a subset of `T_clean^3` along the middle coordinate. -/
private lemma card_triple_filter_mid_le {T_clean : Finset G} (P : G × G × G → Prop)
    [DecidablePred P] (K : ℕ)
    (hK : ∀ p : G × G, (T_clean.filter fun t₁ => P (p.1, t₁, p.2)).card ≤ K) :
    ((T_clean ×ˢ (T_clean ×ˢ T_clean)).filter P).card ≤ T_clean.card ^ 2 * K := by
  classical
  let Tri := T_clean ×ˢ (T_clean ×ˢ T_clean)
  let B := Tri.filter P
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun ω : G × G × G => (ω.1, ω.2.2))
    (s := B) (t := T_clean ×ˢ T_clean) fun ω hω => by
      have h := Finset.mem_product.mp (Finset.mem_filter.mp hω).1
      exact Finset.mem_product.mpr ⟨h.1, (Finset.mem_product.mp h.2).2⟩
  rw [hfib]
  calc ∑ p ∈ T_clean ×ˢ T_clean, (B.filter fun ω => (ω.1, ω.2.2) = p).card
      ≤ ∑ _p ∈ T_clean ×ˢ T_clean, K := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hinj : Set.InjOn (fun ω : G × G × G => ω.2.1)
            ((B.filter fun ω => (ω.1, ω.2.2) = p) : Set (G × G × G)) :=
          fun ω₁ hfst ω₂ hsnd hreverse => by
            have e1 := Prod.mk.inj (Finset.mem_filter.mp hfst).2
            have e2 := Prod.mk.inj (Finset.mem_filter.mp hsnd).2
            exact Prod.ext (e1.1.trans e2.1.symm) (Prod.ext hreverse (e1.2.trans e2.2.symm))
        have him : (B.filter fun ω => (ω.1, ω.2.2) = p).image (fun ω => ω.2.1) ⊆
            T_clean.filter fun t₁ => P (p.1, t₁, p.2) := by
          intro t₁ ht₁
          obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ht₁
          obtain ⟨hωB, hp⟩ := Finset.mem_filter.mp hω
          obtain ⟨hωTri, hP⟩ := Finset.mem_filter.mp hωB
          have e := Prod.mk.inj hp
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_product.mp (Finset.mem_product.mp hωTri).2).1,
              by rwa [← e.1, ← e.2]⟩
        calc (B.filter fun ω => (ω.1, ω.2.2) = p).card
            = ((B.filter fun ω => (ω.1, ω.2.2) = p).image (fun ω => ω.2.1)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (T_clean.filter fun t₁ => P (p.1, t₁, p.2)).card := Finset.card_le_card him
          _ ≤ K := hK p
    _ = T_clean.card ^ 2 * K := by rw [Finset.sum_const, Finset.card_product, smul_eq_mul, sq]

omit [AddCommGroup G] [DecidableEq G] in
/-- Fiberwise bound on a subset of `T_clean^3` along the last coordinate. -/
private lemma card_triple_filter_last_le {T_clean : Finset G} (P : G × G × G → Prop)
    [DecidablePred P] (K : ℕ)
    (hK : ∀ p : G × G, (T_clean.filter fun t₂ => P (p.1, p.2, t₂)).card ≤ K) :
    ((T_clean ×ˢ (T_clean ×ˢ T_clean)).filter P).card ≤ T_clean.card ^ 2 * K := by
  classical
  let Tri := T_clean ×ˢ (T_clean ×ˢ T_clean)
  let B := Tri.filter P
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun ω : G × G × G => (ω.1, ω.2.1))
    (s := B) (t := T_clean ×ˢ T_clean) fun ω hω => by
      have h := Finset.mem_product.mp (Finset.mem_filter.mp hω).1
      exact Finset.mem_product.mpr ⟨h.1, (Finset.mem_product.mp h.2).1⟩
  rw [hfib]
  calc ∑ p ∈ T_clean ×ˢ T_clean, (B.filter fun ω => (ω.1, ω.2.1) = p).card
      ≤ ∑ _p ∈ T_clean ×ˢ T_clean, K := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hinj : Set.InjOn (fun ω : G × G × G => ω.2.2)
            ((B.filter fun ω => (ω.1, ω.2.1) = p) : Set (G × G × G)) :=
          fun ω₁ hfst ω₂ hsnd hdiagonal => by
            have e1 := Prod.mk.inj (Finset.mem_filter.mp hfst).2
            have e2 := Prod.mk.inj (Finset.mem_filter.mp hsnd).2
            exact Prod.ext (e1.1.trans e2.1.symm) (Prod.ext (e1.2.trans e2.2.symm) hdiagonal)
        have him : (B.filter fun ω => (ω.1, ω.2.1) = p).image (fun ω => ω.2.2) ⊆
            T_clean.filter fun t₂ => P (p.1, p.2, t₂) := by
          intro t₂ ht₂
          obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ht₂
          obtain ⟨hωB, hp⟩ := Finset.mem_filter.mp hω
          obtain ⟨hωTri, hP⟩ := Finset.mem_filter.mp hωB
          have e := Prod.mk.inj hp
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_product.mp (Finset.mem_product.mp hωTri).2).2,
              by rwa [← e.1, ← e.2]⟩
        calc (B.filter fun ω => (ω.1, ω.2.1) = p).card
            = ((B.filter fun ω => (ω.1, ω.2.1) = p).image (fun ω => ω.2.2)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (T_clean.filter fun t₂ => P (p.1, p.2, t₂)).card := Finset.card_le_card him
          _ ≤ K := hK p
    _ = T_clean.card ^ 2 * K := by rw [Finset.sum_const, Finset.card_product, smul_eq_mul, sq]

/-- Upper bound on the number of triples `(x, t₁, t₂) ∈ T_clean^3` hitting any of the four
exceptional sets `X₁, X₂, X₃, X₄`. -/
lemma bad_triples_count_le {T₀ T_clean V'_raw F' : Finset G} {r' D_thr M₁ M₂ M₃ M₄ : ℕ}
    (hTsub : T_clean ⊆ T₀)
    (hiso : ∀ a ∈ T₀, ∀ b ∈ T₀, a - b ∈ ballOn F' (10 * r') → a = b)
    (leftPoint rightPoint : G → G)
    (hyz : ∀ t ∈ T₀, leftPoint t ∈ V'_raw ∧ rightPoint t ∈ V'_raw ∧
      t - (leftPoint t + rightPoint t) ∈ ballOn F' r')
    (hdeg : ∀ t ∈ T_clean, (partnerSet T₀ F' r' leftPoint rightPoint (rightPoint t)).card ≤
      D_thr)
    (X₁ X₂ X₃ X₄ : G → Finset G)
    (hX₁ : ∀ h, (X₁ h).card ≤ M₁) (hX₂ : ∀ h, (X₂ h).card ≤ M₂)
    (hX₃ : ∀ h, (X₃ h).card ≤ M₃) (hX₄ : ∀ h, (X₄ h).card ≤ M₄) :
    ((T_clean ×ˢ (T_clean ×ˢ T_clean)).filter fun ω =>
      (∃ a ∈ X₁ (ω.1 + rightPoint ω.2.1 + leftPoint ω.2.2 + rightPoint ω.2.2),
        leftPoint ω.2.1 - a ∈
        ballOn F' r') ∨
      (∃ a ∈ X₂ (ω.1 + leftPoint ω.2.2 + rightPoint ω.2.2), rightPoint ω.2.1 -
        a ∈ ballOn F' r') ∨
      (∃ a ∈ X₃ (ω.1 + rightPoint ω.2.2), leftPoint ω.2.2 - a ∈ ballOn F' r') ∨
      (∃ a ∈ X₄ ω.1, rightPoint ω.2.2 - a ∈ ballOn F' r')).card ≤
      T_clean.card ^ 2 * (V'_raw.card * (M₁ + M₃) + D_thr * (M₂ + M₄)) := by
  suffices hgen : ∀ B : Finset G, B = ballOn F' r' →
      ((T_clean ×ˢ (T_clean ×ˢ T_clean)).filter fun ω =>
        (∃ a ∈ X₁ (ω.1 + rightPoint ω.2.1 + leftPoint ω.2.2 + rightPoint ω.2.2),
          leftPoint ω.2.1 - a ∈ B) ∨
        (∃ a ∈ X₂ (ω.1 + leftPoint ω.2.2 + rightPoint ω.2.2), rightPoint ω.2.1 -
          a ∈ B) ∨
        (∃ a ∈ X₃ (ω.1 + rightPoint ω.2.2), leftPoint ω.2.2 - a ∈ B) ∨
        (∃ a ∈ X₄ ω.1, rightPoint ω.2.2 - a ∈ B)).card ≤
        T_clean.card ^ 2 * (V'_raw.card * (M₁ + M₃) + D_thr * (M₂ + M₄)) from
    hgen (ballOn F' r') rfl
  intro B hB
  let Tri := T_clean ×ˢ (T_clean ×ˢ T_clean)
  let P₁ : G × G × G → Prop := fun ω =>
    ∃ a ∈ X₁ (ω.1 + rightPoint ω.2.1 + leftPoint ω.2.2 + rightPoint ω.2.2),
      leftPoint ω.2.1 - a ∈ B
  let P₂ : G × G × G → Prop := fun ω =>
    ∃ a ∈ X₂ (ω.1 + leftPoint ω.2.2 + rightPoint ω.2.2), rightPoint ω.2.1 - a ∈ B
  let P₃ : G × G × G → Prop := fun ω =>
    ∃ a ∈ X₃ (ω.1 + rightPoint ω.2.2), leftPoint ω.2.2 - a ∈ B
  let P₄ : G × G × G → Prop := fun ω =>
    ∃ a ∈ X₄ ω.1, rightPoint ω.2.2 - a ∈ B
  let B₁ := Tri.filter P₁
  let B₂ := Tri.filter P₂
  let B₃ := Tri.filter P₃
  let B₄ := Tri.filter P₄
  have hB1 : B₁.card ≤ T_clean.card ^ 2 * (V'_raw.card * M₁) :=
    card_triple_filter_mid_le P₁ _ fun p => by
      dsimp only [P₁]; rw [hB]
      exact card_filter_y_bad_le hTsub hiso leftPoint rightPoint hyz
        (fun z => X₁ (p.1 + z + leftPoint p.2 + rightPoint p.2)) (fun _ => hX₁ _)
  have hB2 : B₂.card ≤ T_clean.card ^ 2 * (D_thr * M₂) :=
    card_triple_filter_mid_le P₂ _ fun p => by
      dsimp only [P₂]; rw [hB]
      exact card_filter_z_bad_le hTsub hiso leftPoint rightPoint hyz hdeg _ (hX₂ _)
  have hB3 : B₃.card ≤ T_clean.card ^ 2 * (V'_raw.card * M₃) :=
    card_triple_filter_last_le P₃ _ fun p => by
      dsimp only [P₃]; rw [hB]
      exact card_filter_y_bad_le hTsub hiso leftPoint rightPoint hyz (fun z => X₃ (p.1 +
        z)) (fun _ => hX₃ _)
  have hB4 : B₄.card ≤ T_clean.card ^ 2 * (D_thr * M₄) :=
    card_triple_filter_last_le P₄ _ fun p => by
      dsimp only [P₄]; rw [hB]
      exact card_filter_z_bad_le hTsub hiso leftPoint rightPoint hyz hdeg _ (hX₄ _)
  have hsub : (Tri.filter fun ω => P₁ ω ∨ P₂ ω ∨ P₃ ω ∨ P₄ ω) ⊆
      B₁ ∪ (B₂ ∪ (B₃ ∪ B₄)) := by
    intro ω hω
    obtain ⟨hTri, hdisj⟩ := Finset.mem_filter.mp hω
    rcases hdisj with hsubSpec | hright | hthird | hfourth
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTri, hsubSpec⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTri, hright⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTri, hthird⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTri, hfourth⟩)))
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hright := Finset.card_union_le B₂ (B₃ ∪ B₄)
  have hcard' := Finset.card_union_le B₃ B₄
  change (Tri.filter fun ω => P₁ ω ∨ P₂ ω ∨ P₃ ω ∨ P₄ ω).card ≤ _
  calc _ ≤ B₁.card + B₂.card + B₃.card + B₄.card := by omega
    _ ≤ T_clean.card ^ 2 * (V'_raw.card * M₁) + T_clean.card ^ 2 * (D_thr * M₂) +
        T_clean.card ^ 2 * (V'_raw.card * M₃) + T_clean.card ^ 2 * (D_thr * M₄) := by omega
    _ = T_clean.card ^ 2 * (V'_raw.card * (M₁ + M₃) + D_thr * (M₂ + M₄)) := by ring

end

end TripleSums
