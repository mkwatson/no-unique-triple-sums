/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Neighbourhoods

/-!
The graph of occupied pairs in Section 5 has a subgraph of large minimum degree. We give the
pruning lemma and describe the four parts used in the two-pivot argument.
-/

@[expose] public section

namespace TripleSums

open Finset

/-! ### Iterative minimum-degree core peeling -/

/-- Iterative `d_cut`-core peeling: deletes vertices whose induced `E`-degree is `≤ d_cut`,
recording every incident removed edge in `Peeled` (`Peeled.card ≤ d_cut * Live.card`). -/
theorem peel_to_min_deg_core {α : Type*}
    (Live : Finset α) (E : α → α → Prop) [DecidableRel E]
    (hEsym : ∀ u ∈ Live, ∀ v ∈ Live, E u v → E v u) (d_cut : ℕ) :
    ∃ (K_core : Finset α) (Peeled : Finset (α × α)),
      K_core ⊆ Live ∧
      Peeled.card ≤ d_cut * Live.card ∧
      (∀ u ∈ K_core, d_cut < (nbhdIn K_core E u).card) ∧
      (∀ u ∈ Live, ∀ v ∈ Live, E u v →
        (u ∈ K_core ∧ v ∈ K_core) ∨ (u, v) ∈ Peeled ∨ (v, u) ∈ Peeled) := by
  classical
  suffices h : ∀ n : ℕ, ∀ S : Finset α, S.card ≤ n →
      (∀ u ∈ S, ∀ v ∈ S, E u v → E v u) →
      ∃ (K_core : Finset α) (Peeled : Finset (α × α)),
        K_core ⊆ S ∧
        Peeled.card ≤ d_cut * S.card ∧
        (∀ u ∈ K_core, d_cut < (nbhdIn K_core E u).card) ∧
        (∀ u ∈ S, ∀ v ∈ S, E u v →
          (u ∈ K_core ∧ v ∈ K_core) ∨ (u, v) ∈ Peeled ∨ (v, u) ∈ Peeled) from
    h Live.card Live le_rfl hEsym
  intro n
  induction n with
  | zero =>
    intro S hS _
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSe
    exact ⟨∅, ∅, Subset.rfl, by simp, fun u hu => (Finset.notMem_empty u hu).elim,
      fun u hu => (Finset.notMem_empty u hu).elim⟩
  | succ n ih =>
    intro S hSn hSsym
    by_cases hlow : ∃ v ∈ S, (nbhdIn S E v).card ≤ d_cut
    · obtain ⟨v, hvS, hvdeg⟩ := hlow
      let S' := S.erase v
      have hS'sub : S' ⊆ S := Finset.erase_subset v S
      have hS'card : S'.card + 1 = S.card := by
        have := Finset.card_erase_add_one hvS; omega
      have hS'le : S'.card ≤ n := by omega
      obtain ⟨K_core, Peeled', hKS', hP'card, hKmin, hScov⟩ :=
        ih S' hS'le (fun u hu w hw => hSsym u (hS'sub hu) w (hS'sub hw))
      let NewE : Finset (α × α) := (nbhdIn S E v).image fun w => (v, w)
      have hNew_card : NewE.card ≤ d_cut := Finset.card_image_le.trans hvdeg
      refine ⟨K_core, Peeled' ∪ NewE, hKS'.trans hS'sub, ?_, hKmin, ?_⟩
      · calc (Peeled' ∪ NewE).card ≤ Peeled'.card + NewE.card := Finset.card_union_le _ _
          _ ≤ d_cut * S'.card + d_cut := Nat.add_le_add hP'card hNew_card
          _ = d_cut * (S'.card + 1) := by ring
          _ = d_cut * S.card := by rw [hS'card]
      · intro u hu w hw huw
        by_cases huv : u = v
        · subst huv
          exact Or.inr (Or.inl (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, rfl⟩)))
        by_cases hwv : w = v
        · subst hwv
          exact Or.inr (Or.inr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu,
              hSsym u hu w hw huw⟩, rfl⟩)))
        have hu' : u ∈ S' := Finset.mem_erase.mpr ⟨huv, hu⟩
        have hw' : w ∈ S' := Finset.mem_erase.mpr ⟨hwv, hw⟩
        rcases hScov u hu' w hw' huw with hK | hleft | hright
        · exact Or.inl hK
        · exact Or.inr (Or.inl (Finset.mem_union_left _ hleft))
        · exact Or.inr (Or.inr (Finset.mem_union_left _ hright))
    · push Not at hlow
      exact ⟨S, ∅, Subset.rfl, by simp, hlow, fun u hu w hw _ => Or.inl ⟨hu, hw⟩⟩

/-! ### Four-part split decomposition on a rigid minimum-degree core -/

/-- A pair in the four-part core either meets `W₁` or lies in `U₂ ∪ I₂` with
at least one endpoint in `U₂`. -/
def IsSplitCorePair {α : Type*} (W₁ U₂ I₂ : Finset α) (u v : α) : Prop :=
  u ∈ W₁ ∨ v ∈ W₁ ∨ ((u ∈ U₂ ∨ v ∈ U₂) ∧ (u ∈ U₂ ∨
    u ∈ I₂) ∧ (v ∈ U₂ ∨ v ∈ I₂))

end TripleSums
