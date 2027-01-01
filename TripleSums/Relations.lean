/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Matching

/-!
We choose disjoint balls and use them to separate the short relations between letters. (Section
5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

/-! ### Signed occurrence bags and opposite-sign cancellation -/

section Bags

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A signed occurrence multiset over `G` (`true` = `+` input, `false` = `-` output). -/
abbrev SignedBag (G : Type*) := Multiset (G × Bool)

/-- Signed sum of a `SignedBag`. -/
def signedSum (m : SignedBag G) : G :=
  (m.map fun p => if p.2 then p.1 else -p.1).sum

/-- Underlying unsigned label support of a `SignedBag`. -/
def supp (m : SignedBag G) : Finset G :=
  (m.map Prod.fst).toFinset

/-- Every label appears in `m` with at most one sign. -/
def SingleSign (m : SignedBag G) : Prop :=
  ∀ x : G, ¬ ((x, true) ∈ m ∧ (x, false) ∈ m)

/-- A cancelling opposite-sign pair `{(x, +), (x, -)}`. -/
def cancelPair (x : G) : SignedBag G :=
  (x, true) ::ₘ ((x, false) ::ₘ 0)

omit [DecidableEq G] in
@[simp] lemma signedSum_zero : signedSum (0 : SignedBag G) = 0 := by simp [signedSum]

omit [DecidableEq G] in
@[simp] lemma signedSum_add (m₁ m₂ : SignedBag G) :
    signedSum (m₁ + m₂) = signedSum m₁ + signedSum m₂ := by
  simp [signedSum]

omit [DecidableEq G] in
@[simp] lemma signedSum_cons (p : G × Bool) (m : SignedBag G) :
    signedSum (p ::ₘ m) = (if p.2 then p.1 else -p.1) + signedSum m := by
  simp [signedSum]

omit [DecidableEq G] in
@[simp] lemma signedSum_cancelPair (x : G) : signedSum (cancelPair x) = 0 := by
  simp [cancelPair, signedSum]

omit [AddCommGroup G] in
lemma mem_supp_iff {m : SignedBag G} {x : G} :
    x ∈ supp m ↔ (x, true) ∈ m ∨ (x, false) ∈ m := by
  simp only [supp, Multiset.mem_toFinset, Multiset.mem_map, Prod.exists, Bool.exists_bool]
  constructor
  · rintro ⟨a, ⟨ha, rfl⟩ | ⟨ha, rfl⟩⟩
    · exact .inr ha
    · exact .inl ha
  · rintro (h | h)
    · exact ⟨x, .inr ⟨h, rfl⟩⟩
    · exact ⟨x, .inl ⟨h, rfl⟩⟩

omit [AddCommGroup G] in
lemma supp_le_of_le {r m : SignedBag G} (h : r ≤ m) : supp r ⊆ supp m := by
  intro x hx
  rcases mem_supp_iff.mp hx with ht | hf
  · exact mem_supp_iff.mpr (.inl (Multiset.mem_of_le h ht))
  · exact mem_supp_iff.mpr (.inr (Multiset.mem_of_le h hf))

omit [AddCommGroup G] in
lemma card_supp_le (m : SignedBag G) : (supp m).card ≤ m.card := by
  unfold supp
  exact (Multiset.toFinset_card_le _).trans (by simp)

omit [AddCommGroup G] in
lemma supp_eq_empty_iff {m : SignedBag G} : supp m = ∅ ↔ m = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨⟨x, b⟩, hmem⟩ := Multiset.exists_mem_of_ne_zero hne
    have hxs : x ∈ supp m := by
      cases b
      · exact mem_supp_iff.mpr (.inr hmem)
      · exact mem_supp_iff.mpr (.inl hmem)
    rw [h] at hxs
    exact notMem_empty x hxs
  · rintro rfl; simp [supp]

omit [AddCommGroup G] [DecidableEq G] in
lemma singleSign_of_le {r m : SignedBag G} (h : r ≤ m) (hm : SingleSign m) : SingleSign r :=
  fun x ⟨ht, hf⟩ => hm x ⟨Multiset.mem_of_le h ht, Multiset.mem_of_le h hf⟩

omit [DecidableEq G] in
/-- Every `SignedBag` splits into a `SingleSign` core plus cancelling opposite-sign pairs. -/
theorem cancel_reduce (m : SignedBag G) :
    ∃ (r : SignedBag G) (P_canc : Multiset (SignedBag G)),
      SingleSign r ∧
      (∀ p ∈ P_canc, ∃ x : G, p = cancelPair x) ∧
      r + P_canc.join = m ∧
      r.card ≤ m.card ∧
      signedSum r = signedSum m := by
  classical
  induction hcard : m.card using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases hss : SingleSign m
    · exact ⟨m, 0, hss, by simp, by simp, hcard.le, rfl⟩
    · unfold SingleSign at hss
      push Not at hss
      obtain ⟨x, ht, hf⟩ := hss
      let m₁ := m.erase (x, true)
      have hm₁_mem : (x, false) ∈ m₁ :=
        (Multiset.mem_erase_of_ne (fun h => by cases (Prod.mk.inj h).2)).mpr hf
      let m₂ := m₁.erase (x, false)
      have hm_eq : cancelPair x + m₂ = m := by
        have hx_eq : (x, true) ::ₘ m₁ = m := Multiset.cons_erase ht
        have hx_eq' : (x, false) ::ₘ m₂ = m₁ := Multiset.cons_erase hm₁_mem
        rw [← hx_eq'] at hx_eq
        simpa [cancelPair, Multiset.cons_add, Multiset.zero_add] using hx_eq
      have hcard₂ : m₂.card < n := by
        have hlt := congrArg Multiset.card hm_eq
        simp [cancelPair] at hlt
        omega
      obtain ⟨r, P_canc, hsr, hPc, hjoin, hrc, hsum⟩ := ih m₂.card hcard₂ m₂ rfl
      refine ⟨r, cancelPair x ::ₘ P_canc, hsr, ?_, ?_, by omega, ?_⟩
      · intro p hp
        rcases Multiset.mem_cons.mp hp with rfl | hp
        · exact ⟨x, rfl⟩
        · exact hPc p hp
      · rw [Multiset.join_cons, ← add_assoc, add_comm r, add_assoc, hjoin, hm_eq]
      · rw [hsum, ← hm_eq, signedSum_add, signedSum_cancelPair, zero_add]

/-- Cost of a signed bag whose support lies inside `P`. -/
lemma cost2_signedSum_of_supp_subset {E₀ P : Finset G} (hE₀_mem : (0 : G) ∈ E₀)
    (hsym : ∀ x ∈ E₀, -x ∈ E₀) {m : SignedBag G} (hsub : supp m ⊆ P) :
    Cost2 E₀ P m.card (signedSum m) := by
  induction m using Multiset.induction_on with
  | empty => simpa using Cost2.zero hE₀_mem P 0
  | @cons p m ih =>
    have hsub' : supp m ⊆ P := (supp_le_of_le (Multiset.le_cons_self m p)).trans hsub
    have hpP : p.1 ∈ P := by
      apply hsub
      rcases p with ⟨x, b⟩
      cases b
      · exact mem_supp_iff.mpr (.inr (Multiset.mem_cons_self _ _))
      · exact mem_supp_iff.mpr (.inl (Multiset.mem_cons_self _ _))
    rw [Multiset.card_cons, signedSum_cons, add_comm m.card 1]
    refine Cost2.plus ?_ (ih hsub')
    cases hp : p.2
    · simpa using (Cost2.unit hE₀_mem hpP).neg hsym
    · simpa using Cost2.unit hE₀_mem hpP

/-- Finite set of all signed bags of cardinality `≤ k` supported on `C`. -/
def bagsLe (C : Finset G) : ℕ → Finset (SignedBag G)
  | 0 => {0}
  | k + 1 =>
    bagsLe C k ∪ ((C ×ˢ (univ : Finset Bool)) ×ˢ bagsLe C k).image fun x => x.1 ::ₘ x.2

omit [AddCommGroup G] in
lemma mem_bagsLe {C : Finset G} {k : ℕ} {m : SignedBag G} :
    m ∈ bagsLe C k ↔ m.card ≤ k ∧ supp m ⊆ C := by
  induction k generalizing m with
  | zero =>
    simp only [bagsLe, mem_singleton, Nat.le_zero, Multiset.card_eq_zero]
    constructor
    · rintro rfl; exact ⟨rfl, by simp [supp]⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ k ih =>
    simp only [bagsLe, mem_union, mem_image, mem_product, mem_univ, and_true, Prod.exists]
    constructor
    · rintro (hm | ⟨x, b, r, ⟨hxC, hr⟩, rfl⟩)
      · obtain ⟨hleft, hright⟩ := ih.mp hm
        exact ⟨by omega, hright⟩
      · obtain ⟨hleft, hright⟩ := ih.mp hr
        refine ⟨by simp; omega, ?_⟩
        intro z hz
        rcases mem_supp_iff.mp hz with ht | hf
        · rcases Multiset.mem_cons.mp ht with heq | ht'
          · exact (Prod.mk.inj heq).1 ▸ hxC
          · exact hright (mem_supp_iff.mpr (.inl ht'))
        · rcases Multiset.mem_cons.mp hf with heq | hf'
          · exact (Prod.mk.inj heq).1 ▸ hxC
          · exact hright (mem_supp_iff.mpr (.inr hf'))
    · rintro ⟨hcard, hsub⟩
      by_cases hk : m.card ≤ k
      · exact .inl (ih.mpr ⟨hk, hsub⟩)
      · right
        obtain ⟨⟨x, b⟩, hmem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < m.card)
        let r := m.erase (x, b)
        have hm_eq : (x, b) ::ₘ r = m := Multiset.cons_erase hmem
        have hrc : r.card ≤ k := by
          have := congrArg Multiset.card hm_eq
          simp at this
          omega
        have hxC : x ∈ C := hsub (by
          cases b
          · exact mem_supp_iff.mpr (.inr hmem)
          · exact mem_supp_iff.mpr (.inl hmem))
        have hrsub : supp r ⊆ C := (supp_le_of_le (hm_eq ▸ Multiset.le_cons_self r (x,
          b))).trans hsub
        exact ⟨x, b, r, ⟨hxC, ih.mpr ⟨hrc, hrsub⟩⟩, hm_eq⟩

omit [AddCommGroup G] in
lemma card_bagsLe (C : Finset G) (k : ℕ) : (bagsLe C k).card ≤ (2 * C.card + 1) ^ k := by
  induction k with
  | zero => simp [bagsLe]
  | succ k ih =>
    have hstep : (bagsLe C (k + 1)).card ≤ (2 * C.card + 1) * (bagsLe C k).card := by
      calc
        (bagsLe C (k + 1)).card
            ≤ (bagsLe C k).card +
                (((C ×ˢ (univ : Finset Bool)) ×ˢ bagsLe C k).image fun x =>
                  x.1 ::ₘ x.2).card :=
          card_union_le _ _
        _ ≤ (bagsLe C k).card + ((C ×ˢ (univ : Finset Bool)) ×ˢ bagsLe C k).card :=
          Nat.add_le_add_left card_image_le _
        _ = (2 * C.card + 1) * (bagsLe C k).card := by
          rw [card_product, card_product, card_univ, Fintype.card_bool]
          ring
    exact hstep.trans (by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih)

end Bags

/-! ### Downward support splitting and bounded co-occurrence degree -/

section DownwardSplit

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Single downward splitting step at level `ℓ ≥ 2` using `supports`: every bag `m ∈ 𝔉` of
cardinality `ℓ` either splits into two strictly smaller bags with controlled cost (into
`𝔉_next`), or stays unsplit in `Unsplit_ℓ` with every proper nonempty sub-bag `r < m` having a
small hitting set `T(r)` of size `≤ (ℓ - 1) * d ^ (ℓ - 1)` hitting `supp (m - r)`. -/
private lemma split_level {C E₀ P : Finset G} (hE₀_mem : (0 : G) ∈ E₀)
    (hsym : ∀ x ∈ E₀, -x ∈ E₀) {L ℓ radius c d q : ℕ}
    (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ ≤ L)
    (𝔉 : Finset (SignedBag G))
    (h𝔉_card : ∀ m ∈ 𝔉, 1 ≤ m.card ∧ m.card ≤ ℓ)
    (h𝔉_ss : ∀ m ∈ 𝔉, SingleSign m)
    (h𝔉_supp : ∀ m ∈ 𝔉, supp m ⊆ C)
    (h𝔉_cost : ∀ m ∈ 𝔉, Cost2 E₀ P radius (signedSum m))
    (hc : C.card ≤ c * d) (pc : 0 < c) (pd : 0 < d)
    (hq : (2 * C.card + 1) ^ L * d ^ L < 4 ^ q) :
    ∃ (P_add : Finset G) (𝔉_next Unsplit_ℓ : Finset (SignedBag G))
      (hitSet : SignedBag G → Finset G),
      P_add.card ≤ (ℓ - 1) * (q * (2 * c)) ∧
      (∀ m ∈ 𝔉_next, 1 ≤ m.card ∧ m.card ≤ ℓ - 1 ∧
        SingleSign m ∧ supp m ⊆ C ∧
        Cost2 E₀ (P ∪ P_add) (2 * radius + ℓ) (signedSum m)) ∧
      Unsplit_ℓ ⊆ 𝔉 ∧
      (∀ m ∈ Unsplit_ℓ, m.card = ℓ) ∧
      (∀ r : SignedBag G, (hitSet r).card ≤ (ℓ - 1) * d ^ (ℓ - 1)) ∧
      (∀ m ∈ Unsplit_ℓ, ∀ r : SignedBag G, r ≤ m → 0 < r.card → r.card < ℓ →
        ∃ z ∈ hitSet r, z ∈ supp (m - r)) ∧
      (∀ m ∈ 𝔉, m ∈ Unsplit_ℓ ∨ m ∈ 𝔉_next ∨
        ∃ m₁ ∈ 𝔉_next, ∃ m₂ ∈ 𝔉_next, m₁ + m₂ = m) := by
  classical
  let 𝔉_top := 𝔉.filter fun m => m.card = ℓ
  let I : Finset (SignedBag G) := bagsLe C (ℓ - 1)
  let R_rel (r : SignedBag G) (S : Finset G) : Prop :=
    ∃ m ∈ 𝔉_top, r ≤ m ∧ 0 < r.card ∧ r.card < ℓ ∧ supp (m - r) = S
  have hI_budget : I.card * d ^ (ℓ - 1) < 4 ^ q := by
    have hcardI_le : I.card ≤ (2 * C.card + 1) ^ (ℓ - 1) := card_bagsLe C (ℓ - 1)
    have hcardC_le : (2 * C.card + 1) ^ (ℓ - 1) ≤ (2 * C.card + 1) ^ L :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hd_le : d ^ (ℓ - 1) ≤ d ^ L := Nat.pow_le_pow_right pd (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul (hcardI_le.trans hcardC_le) hd_le) hq
  obtain ⟨P_add, hP_card, hsup⟩ := supports C I R_rel hc pc pd hI_budget
  -- A sub-bag `r ∈ I` is splittable if `P_add` contains some complementary support `S`.
  let splittable (r : SignedBag G) : Prop := ∃ S ⊆ P_add, R_rel r S
  have hsplit_cost : ∀ r, splittable r →
    Cost2 E₀ (P ∪ P_add) (radius + ℓ) (signedSum r) := by
    rintro r ⟨S, hSP, m, hmtop, hrm, _, hrc_lt, hsupp_eq⟩
    have hm := (mem_filter.mp hmtop).1
    have hmc := (mem_filter.mp hmtop).2
    have hcm : Cost2 E₀ (P ∪ P_add) radius (signedSum m) :=
      (h𝔉_cost m hm).up hE₀_mem subset_union_left le_rfl
    have hsub_rem : supp (m - r) ⊆ P ∪ P_add :=
      (hsupp_eq.symm ▸ hSP).trans subset_union_right
    have hcard_rem : (m - r).card ≤ ℓ := by
      have := Multiset.card_le_card (Multiset.sub_le_self m r)
      omega
    have hcrem : Cost2 E₀ (P ∪ P_add) ℓ (signedSum (m - r)) :=
      (cost2_signedSum_of_supp_subset hE₀_mem hsym hsub_rem).up hE₀_mem Subset.rfl hcard_rem
    have hsum_eq : signedSum m - signedSum (m - r) = signedSum r := by
      have hm_add := congrArg signedSum (Multiset.sub_add_cancel hrm)
      rw [signedSum_add] at hm_add
      rw [← hm_add]
      abel
    rw [← hsum_eq]
    exact hcm.minus hsym hcrem
  -- Extract hitting sets for non-splittable `r ∈ I`.
  have hhit_ex (r : SignedBag G) :
      ∃ T : Finset G, T.card ≤ (ℓ - 1) * d ^ (ℓ - 1) ∧
        (r ∈ I → ¬ splittable r → ∀ S ⊆ C, S.Nonempty →
          S.card ≤ ℓ - 1 → R_rel r S →
          ¬ Disjoint S T) := by
    by_cases hr : r ∈ I
    · rcases hsup r hr with hyes | ⟨T, hTc, hThit⟩
      · exact ⟨∅, by simp, fun _ hno => (hno hyes).elim⟩
      · exact ⟨T, hTc, fun _ _ => hThit⟩
    · exact ⟨∅, by simp, fun h => (hr h).elim⟩
  choose hitSet hhit_card hhit_spec using hhit_ex
  -- Classify each `m ∈ 𝔉_top` as split or unsplit.
  let canSplit (m : SignedBag G) : Prop :=
    ∃ r : SignedBag G, r ≤ m ∧ 0 < r.card ∧ r.card < ℓ ∧ splittable r
  let Unsplit_ℓ := 𝔉_top.filter fun m => ¬ canSplit m
  let Split_ℓ := 𝔉_top.filter fun m => canSplit m
  have hpick_split (m : SignedBag G) (hm : m ∈ Split_ℓ) :
      ∃ r : SignedBag G, r ≤ m ∧ 0 < r.card ∧ r.card < ℓ ∧ splittable r :=
    (mem_filter.mp hm).2
  choose splitLeft hsp_le hsp_pos hsp_lt hsp_ok using hpick_split
  let 𝔉_small := 𝔉.filter fun m => m.card < ℓ
  let 𝔉_splitL := Split_ℓ.attach.image fun m => splitLeft m.1 m.2
  let 𝔉_splitR := Split_ℓ.attach.image fun m => m.1 - splitLeft m.1 m.2
  let 𝔉_next := 𝔉_small ∪ 𝔉_splitL ∪ 𝔉_splitR
  refine ⟨P_add, 𝔉_next, Unsplit_ℓ, hitSet, hP_card, ?_, ?_, ?_, hhit_card, ?_, ?_⟩
  · -- Invariants on `𝔉_next`.
    intro m hm
    simp only [𝔉_next, mem_union] at hm
    rcases hm with (hm | hm) | hm
    · obtain ⟨hm𝔉, hmlt⟩ := mem_filter.mp hm
      exact ⟨(h𝔉_card m hm𝔉).1, by omega, h𝔉_ss m hm𝔉, h𝔉_supp m hm𝔉,
        (h𝔉_cost m hm𝔉).up hE₀_mem subset_union_left (by omega)⟩
    · obtain ⟨⟨m₀, hm₀⟩, _, rfl⟩ := mem_image.mp hm
      have hm₀𝔉 : m₀ ∈ 𝔉 := (mem_filter.mp (mem_filter.mp hm₀).1).1
      have hle := hsp_le m₀ hm₀
      have hpos := hsp_pos m₀ hm₀
      have hlt := hsp_lt m₀ hm₀
      exact ⟨by dsimp only; omega, by dsimp only; omega,
        singleSign_of_le hle (h𝔉_ss m₀ hm₀𝔉),
        (supp_le_of_le hle).trans (h𝔉_supp m₀ hm₀𝔉),
        (hsplit_cost _ (hsp_ok m₀ hm₀)).up hE₀_mem Subset.rfl (by omega)⟩
    · obtain ⟨⟨m₀, hm₀⟩, _, rfl⟩ := mem_image.mp hm
      have hm₀top : m₀ ∈ 𝔉_top := (mem_filter.mp hm₀).1
      have hm₀𝔉 : m₀ ∈ 𝔉 := (mem_filter.mp hm₀top).1
      have hm₀c : m₀.card = ℓ := (mem_filter.mp hm₀top).2
      have hle := hsp_le m₀ hm₀
      have hcard_add : (m₀ - splitLeft m₀ hm₀).card + (splitLeft m₀ hm₀).card = ℓ := by
        rw [← Multiset.card_add, Multiset.sub_add_cancel hle, hm₀c]
      have hpos := hsp_pos m₀ hm₀
      have hlt := hsp_lt m₀ hm₀
      have hcost_m₀ : Cost2 E₀ (P ∪ P_add) radius (signedSum m₀) :=
        (h𝔉_cost m₀ hm₀𝔉).up hE₀_mem subset_union_left le_rfl
      have hcost_L := hsplit_cost _ (hsp_ok m₀ hm₀)
      have hsum_R : signedSum (m₀ - splitLeft m₀ hm₀) =
          signedSum m₀ - signedSum (splitLeft m₀ hm₀) := by
        have := congrArg signedSum (Multiset.sub_add_cancel hle)
        rw [signedSum_add] at this
        exact eq_sub_of_add_eq this
      refine ⟨by dsimp only; omega, by dsimp only; omega,
        singleSign_of_le (Multiset.sub_le_self _ _) (h𝔉_ss m₀ hm₀𝔉),
        (supp_le_of_le (Multiset.sub_le_self _ _)).trans (h𝔉_supp m₀ hm₀𝔉), ?_⟩
      rw [hsum_R]
      exact (hcost_m₀.minus hsym hcost_L).up hE₀_mem Subset.rfl (by omega)
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · intro m hm; exact (mem_filter.mp (mem_filter.mp hm).1).2
  · -- Hitting property on `Unsplit_ℓ`.
    intro m hmU r hrm hrpos hrlt
    have hmtop : m ∈ 𝔉_top := (mem_filter.mp hmU).1
    have hnot_can : ¬ canSplit m := (mem_filter.mp hmU).2
    have hm𝔉 : m ∈ 𝔉 := (mem_filter.mp hmtop).1
    have hmc : m.card = ℓ := (mem_filter.mp hmtop).2
    have hrI : r ∈ I := mem_bagsLe.mpr ⟨by omega,
      (supp_le_of_le hrm).trans (h𝔉_supp m hm𝔉)⟩
    have hr_not_spl : ¬ splittable r := fun h => hnot_can ⟨r, hrm, hrpos, hrlt, h⟩
    have hrem_card : (m - r).card = ℓ - r.card := by
      have := congrArg Multiset.card (Multiset.sub_add_cancel hrm)
      rw [Multiset.card_add, hmc] at this
      omega
    have hrem_ne : (supp (m - r)).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, supp_eq_empty_iff] at hempty
      rw [hempty, Multiset.card_zero] at hrem_card
      omega
    have hrem_sub : supp (m - r) ⊆ C :=
      (supp_le_of_le (Multiset.sub_le_self m r)).trans (h𝔉_supp m hm𝔉)
    have hrem_sz : (supp (m - r)).card ≤ ℓ - 1 :=
      (card_supp_le (m - r)).trans (by omega)
    have hnd := hhit_spec r hrI hr_not_spl (supp (m - r)) hrem_sub hrem_ne hrem_sz
      ⟨m, hmtop, hrm, hrpos, hrlt, rfl⟩
    obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.mp hnd
    exact ⟨z, hz2, hz1⟩
  · -- Decomposition of every `m ∈ 𝔉`.
    intro m hm
    by_cases hlt : m.card < ℓ
    · exact .inr (.inl (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm, hlt⟩))))
    · have hmc : m.card = ℓ := by have := h𝔉_card m hm; omega
      have hmtop : m ∈ 𝔉_top := mem_filter.mpr ⟨hm, hmc⟩
      by_cases hcs : canSplit m
      · right; right
        have hmS : m ∈ Split_ℓ := mem_filter.mpr ⟨hmtop, hcs⟩
        refine ⟨splitLeft m hmS,
          mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨⟨m,
            hmS⟩, mem_attach _ _, rfl⟩)),
          m - splitLeft m hmS,
          mem_union_right _ (mem_image.mpr ⟨⟨m, hmS⟩, mem_attach _ _, rfl⟩), ?_⟩
        rw [add_comm]
        exact Multiset.sub_add_cancel (hsp_le m hmS)
      · exact .inl (mem_filter.mpr ⟨hmtop, hcs⟩)

private def extBags {G : Type*} [DecidableEq G] (hitSet : SignedBag G → Finset G)
    (r : SignedBag G) : Finset (SignedBag G) :=
  (hitSet r ×ˢ (univ : Finset Bool)).image fun p => p ::ₘ r

private def reachBags {G : Type*} [DecidableEq G] (hitSet : SignedBag G → Finset G) :
    ℕ → SignedBag G → Finset (SignedBag G)
  | 0, r => {r}
  | j + 1, r => {r} ∪ (extBags hitSet r).biUnion (reachBags hitSet j)

private lemma card_extBags {G : Type*} [DecidableEq G] {hitSet : SignedBag G →
    Finset G} {M_hit : ℕ}
    (hhit_sz : ∀ r : SignedBag G, (hitSet r).card ≤ M_hit) (r : SignedBag G) :
    (extBags hitSet r).card ≤ 2 * M_hit := by
  calc
    (extBags hitSet r).card ≤ (hitSet r ×ˢ (univ : Finset Bool)).card := card_image_le
    _ = (hitSet r).card * 2 := by rw [card_product, card_univ, Fintype.card_bool]
    _ ≤ M_hit * 2 := Nat.mul_le_mul_right 2 (hhit_sz r)
    _ = 2 * M_hit := mul_comm _ _

private lemma card_reachBags {G : Type*} [DecidableEq G] {hitSet : SignedBag G → Finset G}
    {M_hit : ℕ} (hhit_sz : ∀ r : SignedBag G,
      (hitSet r).card ≤ M_hit) (j : ℕ) (r : SignedBag G) :
    (reachBags hitSet j r).card ≤ (2 * M_hit + 1) ^ j := by
  induction j generalizing r with
  | zero => simp [reachBags]
  | succ j ih =>
    have hpos : 1 ≤ (2 * M_hit + 1) ^ j := Nat.one_le_pow j _ (by omega)
    calc
      (reachBags hitSet (j + 1) r).card
          ≤ ({r} : Finset _).card + ((extBags hitSet r).biUnion (reachBags hitSet j)).card :=
        card_union_le _ _
      _ ≤ 1 + ∑ r' ∈ extBags hitSet r, (reachBags hitSet j r').card := by
        rw [card_singleton]
        exact Nat.add_le_add_left card_biUnion_le 1
      _ ≤ 1 + ∑ _r' ∈ extBags hitSet r, (2 * M_hit + 1) ^ j :=
        Nat.add_le_add_left (sum_le_sum fun r' _ => ih r') 1
      _ = 1 + (extBags hitSet r).card * (2 * M_hit + 1) ^ j := by
        rw [sum_const, smul_eq_mul]
      _ ≤ (2 * M_hit + 1) ^ j + (2 * M_hit) * (2 * M_hit + 1) ^ j :=
        Nat.add_le_add hpos (Nat.mul_le_mul_right _ (card_extBags hhit_sz r))
      _ = (2 * M_hit + 1) ^ (j + 1) := by rw [pow_succ']; ring

private lemma card_le_of_mem_reachBags {G : Type*} [DecidableEq G]
    {hitSet : SignedBag G → Finset G} {j : ℕ} {r m : SignedBag G}
    (hm : m ∈ reachBags hitSet j r) : m.card ≤ r.card + j := by
  induction j generalizing r with
  | zero =>
    simp only [reachBags, mem_singleton] at hm
    subst hm; omega
  | succ j ih =>
    simp only [reachBags, mem_union, mem_singleton, mem_biUnion] at hm
    rcases hm with rfl | ⟨r', hr', hm'⟩
    · omega
    · simp only [extBags, mem_image, mem_product, mem_univ, and_true] at hr'
      obtain ⟨p, _, rfl⟩ := hr'
      have hleft := ih hm'
      simp only [Multiset.card_cons] at hleft
      omega

private lemma mem_reachBags_of_le {G : Type*} [DecidableEq G]
    {Unsplit : Finset (SignedBag G)} {hitSet : SignedBag G → Finset G}
    (hhit : ∀ m ∈ Unsplit, ∀ r : SignedBag G, r ≤ m → 0 < r.card → r.card < m.card →
      ∃ z ∈ hitSet r, z ∈ supp (m - r))
    {m : SignedBag G} (hm : m ∈ Unsplit) :
    ∀ j : ℕ, ∀ r : SignedBag G, r ≤ m → 0 < r.card → m.card - r.card ≤ j →
      m ∈ reachBags hitSet j r := by
  intro j
  induction j with
  | zero =>
    intro r hrm _ hdiff
    have hsub_card : (m - r).card + r.card = m.card := by
      rw [← Multiset.card_add, Multiset.sub_add_cancel hrm]
    have hsub0 : m - r = 0 := Multiset.card_eq_zero.mp (by omega)
    have hmeq : m = r := by
      have := Multiset.sub_add_cancel hrm
      rw [hsub0, zero_add] at this
      exact this.symm
    simp [reachBags, hmeq]
  | succ j ih =>
    intro r hrm hrpos hdiff
    by_cases hcard_eq : r.card = m.card
    · have hsub_card : (m - r).card + r.card = m.card := by
        rw [← Multiset.card_add, Multiset.sub_add_cancel hrm]
      have hsub0 : m - r = 0 := Multiset.card_eq_zero.mp (by omega)
      have hmeq : m = r := by
        have := Multiset.sub_add_cancel hrm
        rw [hsub0, zero_add] at this
        exact this.symm
      simp [reachBags, hmeq]
    · have hrlt : r.card < m.card :=
        lt_of_le_of_ne (Multiset.card_le_card hrm) hcard_eq
      obtain ⟨z, hz_hit, hz_supp⟩ := hhit m hm r hrm hrpos hrlt
      have hb_ex : ∃ b : Bool, (z, b) ∈ m - r := by
        rcases mem_supp_iff.mp hz_supp with ht | hf
        · exact ⟨true, ht⟩
        · exact ⟨false, hf⟩
      obtain ⟨b, hzb⟩ := hb_ex
      let r' : SignedBag G := (z, b) ::ₘ r
      have hr'_ext : r' ∈ extBags hitSet r :=
        mem_image.mpr ⟨(z, b), mem_product.mpr ⟨hz_hit, mem_univ b⟩, rfl⟩
      have hr'_le : r' ≤ m := by
        have hsing : ({(z, b)} : SignedBag G) ≤ m - r := Multiset.singleton_le.mpr hzb
        have hadd : ({(z, b)} : SignedBag G) + r ≤ (m - r) + r :=
          add_le_add_left hsing r
        rw [Multiset.sub_add_cancel hrm, Multiset.singleton_add] at hadd
        exact hadd
      have hr'_pos : 0 < r'.card := by simp [r']
      have hr'_diff : m.card - r'.card ≤ j := by simp [r']; omega
      have hmem := ih r' hr'_le hr'_pos hr'_diff
      exact mem_union_right _ (mem_biUnion.mpr ⟨r', hr'_ext, hmem⟩)

omit [AddCommGroup G] in
/-- Bounded co-occurrence degree on any family `Unsplit` of bags of size `≤ L` satisfying the
proper-sub-bag hitting property with bound `M_hit`. -/
lemma cooccur_degree_bound_level {C : Finset G} {L M_hit : ℕ}
    (Unsplit : Finset (SignedBag G)) (hitSet : SignedBag G → Finset G)
    (hcard : ∀ m ∈ Unsplit, m.card ≤ L)
    (hhit_sz : ∀ r : SignedBag G, (hitSet r).card ≤ M_hit)
    (hhit : ∀ m ∈ Unsplit, ∀ r : SignedBag G, r ≤ m → 0 < r.card → r.card < m.card →
      ∃ z ∈ hitSet r, z ∈ supp (m - r))
    (x : G) :
    (C.filter fun y => ∃ m ∈ Unsplit, x ∈ supp m ∧ y ∈ supp m).card ≤
      2 * L * (2 * M_hit + 1) ^ (L - 1) := by
  classical
  by_cases hL : L = 0
  · subst hL
    have hempty : (C.filter fun y => ∃ m ∈ Unsplit, x ∈ supp m ∧ y ∈ supp m) = ∅ := by
      ext y
      simp only [mem_filter, notMem_empty, iff_false, not_and, not_exists]
      intro _ m hm hx _
      have hm0 : m = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp (hcard m hm))
      rw [hm0] at hx
      simp [supp] at hx
    simp [hempty]
  · have hL1 : 1 ≤ L := by omega
    let S_bags :=
      reachBags hitSet (L - 1) ((x, true) ::ₘ 0) ∪ reachBags hitSet (L - 1) ((x, false) ::ₘ 0)
    have hsub : (C.filter fun y => ∃ m ∈ Unsplit, x ∈ supp m ∧ y ∈ supp m) ⊆
        S_bags.biUnion supp := by
      intro y hy
      obtain ⟨_, m, hmU, hx, hy_supp⟩ := mem_filter.mp hy
      have hmc : m.card ≤ L := hcard m hmU
      rcases mem_supp_iff.mp hx with ht | hf
      · have hle : ((x, true) ::ₘ 0 : SignedBag G) ≤ m := Multiset.singleton_le.mpr ht
        have hm_reach : m ∈ reachBags hitSet (L - 1) ((x, true) ::ₘ 0) :=
          mem_reachBags_of_le hhit hmU (L - 1) _ hle (by simp) (by simp; omega)
        exact mem_biUnion.mpr ⟨m, mem_union_left _ hm_reach, hy_supp⟩
      · have hle : ((x, false) ::ₘ 0 : SignedBag G) ≤ m := Multiset.singleton_le.mpr hf
        have hm_reach : m ∈ reachBags hitSet (L - 1) ((x, false) ::ₘ 0) :=
          mem_reachBags_of_le hhit hmU (L - 1) _ hle (by simp) (by simp; omega)
        exact mem_biUnion.mpr ⟨m, mem_union_right _ hm_reach, hy_supp⟩
    have hsupp_le : ∀ m' ∈ S_bags, (supp m').card ≤ L := by
      intro m' hm'
      have hcardm_le : m'.card ≤ 1 + (L - 1) := by
        rcases mem_union.mp hm' with hcardm_le | hright
        · simpa using card_le_of_mem_reachBags hcardm_le
        · simpa using card_le_of_mem_reachBags hright
      exact (card_supp_le m').trans (by omega)
    have hS_card : S_bags.card ≤ 2 * (2 * M_hit + 1) ^ (L - 1) := by
      calc
        S_bags.card
            ≤ (reachBags hitSet (L - 1) ((x, true) ::ₘ 0)).card +
                (reachBags hitSet (L - 1) ((x, false) ::ₘ 0)).card := card_union_le _ _
        _ ≤ (2 * M_hit + 1) ^ (L - 1) + (2 * M_hit + 1) ^ (L - 1) :=
          Nat.add_le_add (card_reachBags hhit_sz _ _) (card_reachBags hhit_sz _ _)
        _ = 2 * (2 * M_hit + 1) ^ (L - 1) := by ring
    calc
      (C.filter fun y => ∃ m ∈ Unsplit, x ∈ supp m ∧ y ∈ supp m).card
          ≤ (S_bags.biUnion supp).card := card_le_card hsub
      _ ≤ ∑ m' ∈ S_bags, (supp m').card := card_biUnion_le
      _ ≤ ∑ _m' ∈ S_bags, L := sum_le_sum hsupp_le
      _ = S_bags.card * L := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 * (2 * M_hit + 1) ^ (L - 1) * L := Nat.mul_le_mul_right L hS_card
      _ = 2 * L * (2 * M_hit + 1) ^ (L - 1) := by ring

/-- Radius recurrence for `t` downward splitting levels with maximum bag size `L`. -/
def splitRad (L r₀ t : ℕ) : ℕ :=
  (fun r => 2 * r + L)^[t] r₀

lemma splitRad_succ_inner (L r₀ t : ℕ) :
    splitRad L r₀ (t + 1) = splitRad L (2 * r₀ + L) t :=
  Function.iterate_succ_apply (fun r => 2 * r + L) t r₀

lemma splitRad_le_self (L r₀ t : ℕ) : r₀ ≤ splitRad L r₀ t := by
  induction t generalizing r₀ with
  | zero => exact le_rfl
  | succ t ih =>
    rw [splitRad_succ_inner]
    exact le_trans (by omega : r₀ ≤ 2 * r₀ + L) (ih (2 * r₀ + L))

lemma splitRad_le_pow (L r₀ t : ℕ) : splitRad L r₀ t + L ≤ 2 ^ t * (r₀ + L) := by
  induction t with
  | zero => simp [splitRad]
  | succ t ih =>
    rw [splitRad, Function.iterate_succ_apply']
    change (2 * splitRad L r₀ t + L) + L ≤ 2 ^ (t + 1) * (r₀ + L)
    calc
      (2 * splitRad L r₀ t + L) + L = 2 * (splitRad L r₀ t + L) := by ring
      _ ≤ 2 * (2 ^ t * (r₀ + L)) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) * (r₀ + L) := by rw [pow_succ']; ring

/-- Full downward support splitting across all levels `t + 1, t, ..., 2`, returning the added
Pool-1 marks `S_spl` and the family `Pieces` of single-sign pieces with bounded co-occurrence
degree and controlled two-pool cost. -/
theorem downward_split_iter {C E₀ : Finset G} (hE₀_mem : (0 : G) ∈ E₀)
    (hsym : ∀ x ∈ E₀, -x ∈ E₀) {L c d q : ℕ}
    (hc : C.card ≤ c * d) (pc : 0 < c) (pd : 0 < d)
    (hq : (2 * C.card + 1) ^ L * d ^ L < 4 ^ q) :
    ∀ t : ℕ, t + 1 ≤ L → ∀ (P : Finset G) (radius : ℕ) (𝔉 : Finset (SignedBag G)),
      (∀ m ∈ 𝔉, 1 ≤ m.card ∧ m.card ≤ t + 1) →
      (∀ m ∈ 𝔉, SingleSign m) →
      (∀ m ∈ 𝔉, supp m ⊆ C) →
      (∀ m ∈ 𝔉, Cost2 E₀ P radius (signedSum m)) →
      ∃ (S_spl : Finset G) (Pieces : Finset (SignedBag G)),
        S_spl.card ≤ t * L * (q * (2 * c)) ∧
        (∀ p ∈ Pieces, 1 ≤ p.card ∧ p.card ≤ t + 1 ∧ SingleSign p ∧ supp p ⊆ C ∧
          Cost2 E₀ (P ∪ S_spl) (splitRad L radius t) (signedSum p)) ∧
        (∀ m ∈ 𝔉, ∃ Pm : Multiset (SignedBag G),
          (∀ p ∈ Pm, p ∈ Pieces) ∧ Pm.join = m) ∧
        (∀ x : G, (C.filter fun y => ∃ p ∈ Pieces, x ∈ supp p ∧ y ∈ supp p).card ≤
          1 + t * (2 * L * (2 * L * d ^ L + 1) ^ (L - 1))) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _ P radius 𝔉 hcard hss hsupp hcost
    refine ⟨∅, 𝔉, by simp, ?_, ?_, ?_⟩
    · intro p hp
      exact ⟨(hcard p hp).1, (hcard p hp).2, hss p hp, hsupp p hp, by
        simpa [splitRad] using hcost p hp⟩
    · intro m hm
      exact ⟨{m}, fun p hp => (Multiset.mem_singleton.mp hp) ▸ hm, by simp⟩
    · intro x
      have hsub : (C.filter fun y => ∃ p ∈ 𝔉, x ∈ supp p ∧ y ∈ supp p) ⊆ {x} := by
        intro y hy
        obtain ⟨_, p, hp, hx, hy_s⟩ := mem_filter.mp hy
        have hpc : p.card = 1 := by have := hcard p hp; omega
        obtain ⟨⟨z, b⟩, rfl⟩ := Multiset.card_eq_one.mp hpc
        have hxz : x = z := by
          rcases mem_supp_iff.mp hx with h | h <;> exact (Prod.mk.inj
            (Multiset.mem_singleton.mp h)).1
        have hyz : y = z := by
          rcases mem_supp_iff.mp hy_s with h | h <;> exact (Prod.mk.inj
            (Multiset.mem_singleton.mp h)).1
        simp [hxz, hyz]
      simpa using (card_le_card hsub).trans (by simp)
  | succ t ih =>
    intro htL P radius 𝔉 hcard hss hsupp hcost
    let ℓ := t + 2
    obtain ⟨P_add, 𝔉_next, Unsplit_ℓ, hitSet, hP_card, hnext, hU_sub, hU_card,
      hhit_sz, hhit, hdecomp⟩ :=
      split_level hE₀_mem hsym (by omega : 2 ≤ ℓ) (by omega : ℓ ≤
        L) 𝔉 hcard hss hsupp hcost
        hc pc pd hq
    have hnext_card : ∀ m ∈ 𝔉_next, 1 ≤ m.card ∧ m.card ≤ t + 1 := fun m hm =>
      ⟨(hnext m hm).1, by have := (hnext m hm).2.1; omega⟩
    have hnext_ss : ∀ m ∈ 𝔉_next, SingleSign m := fun m hm => (hnext m hm).2.2.1
    have hnext_supp : ∀ m ∈ 𝔉_next, supp m ⊆ C := fun m hm => (hnext m hm).2.2.2.1
    have hnext_cost : ∀ m ∈ 𝔉_next, Cost2 E₀ (P ∪ P_add) (2 *
      radius + L) (signedSum m) := by
      intro m hm
      exact (hnext m hm).2.2.2.2.up hE₀_mem Subset.rfl (by omega)
    obtain ⟨S_rest, Pieces_rest, hS_rest_card, hPR_spec, hPR_dec, hPR_deg⟩ :=
      ih (by omega) (P ∪ P_add) (2 * radius +
        L) 𝔉_next hnext_card hnext_ss hnext_supp hnext_cost
    refine ⟨P_add ∪ S_rest, Unsplit_ℓ ∪ Pieces_rest, ?_, ?_, ?_, ?_⟩
    · have hcardP_le : (P_add ∪ S_rest).card ≤ P_add.card + S_rest.card := card_union_le _ _
      have hq_le : (ℓ - 1) * (q * (2 * c)) ≤ L * (q * (2 * c)) :=
        Nat.mul_le_mul_right _ (by omega)
      calc
        (P_add ∪ S_rest).card ≤ (ℓ - 1) * (q * (2 * c)) + t * L * (q * (2 * c)) :=
          hcardP_le.trans (Nat.add_le_add hP_card hS_rest_card)
        _ ≤ L * (q * (2 * c)) + t * L * (q * (2 * c)) := Nat.add_le_add_right hq_le _
        _ = (t + 1) * L * (q * (2 * c)) := by ring
    · intro p hp
      rcases mem_union.mp hp with hpU | hpR
      · have hp𝔉 : p ∈ 𝔉 := hU_sub hpU
        refine ⟨(hcard p hp𝔉).1, (hcard p hp𝔉).2, hss p hp𝔉, hsupp p hp𝔉, ?_⟩
        exact (hcost p hp𝔉).up hE₀_mem subset_union_left (splitRad_le_self L radius (t + 1))
      · obtain ⟨hcardP_le, hq_le, hthird, hfourth, hfifth⟩ := hPR_spec p hpR
        refine ⟨hcardP_le, by omega, hthird, hfourth, ?_⟩
        rw [splitRad_succ_inner, ← union_assoc]
        exact hfifth
    · intro m hm
      rcases hdecomp m hm with hmU | hmN | ⟨m₁, hm₁, m₂, hm₂, hadd⟩
      · exact ⟨{m}, fun p hp => by
          rw [Multiset.mem_singleton.mp hp]; exact mem_union_left _ hmU, by simp⟩
      · obtain ⟨Pm, hPm, hjoin⟩ := hPR_dec m hmN
        exact ⟨Pm, fun p hp => mem_union_right _ (hPm p hp), hjoin⟩
      · obtain ⟨P₁, hP₁, hj₁⟩ := hPR_dec m₁ hm₁
        obtain ⟨P₂, hP₂, hj₂⟩ := hPR_dec m₂ hm₂
        refine ⟨P₁ + P₂, fun p hp => ?_, by rw [Multiset.join_add, hj₁, hj₂, hadd]⟩
        rcases Multiset.mem_add.mp hp with hp | hp
        · exact mem_union_right _ (hP₁ p hp)
        · exact mem_union_right _ (hP₂ p hp)
    · intro x
      have hsub : (C.filter fun y => ∃ p ∈ Unsplit_ℓ ∪ Pieces_rest,
        x ∈ supp p ∧ y ∈ supp p) ⊆
          (C.filter fun y => ∃ p ∈ Unsplit_ℓ, x ∈ supp p ∧ y ∈ supp p) ∪
          (C.filter fun y => ∃ p ∈ Pieces_rest, x ∈ supp p ∧ y ∈ supp p) := by
        intro y hy
        obtain ⟨hyC, p, hp, hx, hy_s⟩ := mem_filter.mp hy
        rcases mem_union.mp hp with hpU | hpR
        · exact mem_union_left _ (mem_filter.mpr ⟨hyC, p, hpU, hx, hy_s⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hyC, p, hpR, hx, hy_s⟩)
      have hhit_sz_L : ∀ r : SignedBag G, (hitSet r).card ≤ L * d ^ L := by
        intro r
        have hconst_le : ℓ - 1 ≤ L := by omega
        have hd_le : d ^ (ℓ - 1) ≤ d ^ L := Nat.pow_le_pow_right pd (by omega)
        exact (hhit_sz r).trans (Nat.mul_le_mul hconst_le hd_le)
      have hhh : ∀ m ∈ Unsplit_ℓ, ∀ r : SignedBag G, r ≤ m →
        0 < r.card → r.card < m.card →
          ∃ z ∈ hitSet r, z ∈ supp (m - r) := by
        intro m hm r hrm hrpos hrlt
        rw [hU_card m hm] at hrlt
        exact hhit m hm r hrm hrpos hrlt
      have hdegU : (C.filter fun y => ∃ p ∈ Unsplit_ℓ, x ∈ supp p ∧ y ∈ supp p).card ≤
          2 * L * (2 * L * d ^ L + 1) ^ (L - 1) := by
        have h := cooccur_degree_bound_level (C := C) (L := L) (M_hit := L * d ^ L)
          Unsplit_ℓ hitSet (fun m hm => by rw [hU_card m hm]; omega) hhit_sz_L hhh x
        simpa [mul_assoc] using h
      calc
        (C.filter fun y => ∃ p ∈ Unsplit_ℓ ∪ Pieces_rest,
          x ∈ supp p ∧ y ∈ supp p).card
            ≤ (C.filter fun y => ∃ p ∈ Unsplit_ℓ, x ∈ supp p ∧ y ∈ supp p).card +
              (C.filter fun y => ∃ p ∈ Pieces_rest, x ∈ supp p ∧ y ∈ supp p).card :=
          (card_le_card hsub).trans (card_union_le _ _)
        _ ≤ 2 * L * (2 * L * d ^ L + 1) ^ (L - 1) +
            (1 + t * (2 * L * (2 * L * d ^ L + 1) ^ (L - 1))) :=
          Nat.add_le_add hdegU (hPR_deg x)
        _ = 1 + (t + 1) * (2 * L * (2 * L * d ^ L + 1) ^ (L - 1)) := by ring

end DownwardSplit

/-! ### Identification graph, `q_id`-ball marking, live classes, and co-occurrence graph
`Γ` -/

section Identification

variable {G : Type*}

/-- Opposite-sign pair adjacency induced by `Pieces` on alphabet `C`. -/
def idAdj (C : Finset G) (Pieces : Finset (SignedBag G)) (x y : G) : Prop :=
  x ∈ C ∧ y ∈ C ∧
    (((x, true) ::ₘ (y, false) ::ₘ 0) ∈ Pieces ∨ ((y, true) ::ₘ (x,
      false) ::ₘ 0) ∈ Pieces)

lemma idAdj_symm {C : Finset G} {Pieces : Finset (SignedBag G)} {x y : G}
    (h : idAdj C Pieces x y) : idAdj C Pieces y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Bounded-length walks in the identification graph. -/
def idWalkLe (C : Finset G) (Pieces : Finset (SignedBag G)) : ℕ → G → G → Prop
  | 0, x, y => x ∈ C ∧ x = y
  | k + 1, x, y => idWalkLe C Pieces k x y ∨ ∃ z, idWalkLe C Pieces k x z ∧ idAdj C Pieces z y

lemma idWalkLe_refl {C : Finset G} {Pieces : Finset (SignedBag G)} {x : G} (hx : x ∈ C) :
    ∀ k : ℕ, idWalkLe C Pieces k x x
  | 0 => ⟨hx, rfl⟩
  | k + 1 => .inl (idWalkLe_refl hx k)

lemma idWalkLe_right_mem {C : Finset G} {Pieces : Finset (SignedBag G)} {k : ℕ} {x y : G}
    (h : idWalkLe C Pieces k x y) : y ∈ C := by
  induction k generalizing y with
  | zero => exact h.2 ▸ h.1
  | succ k ih =>
    rcases h with h | ⟨_, _, hzy⟩
    · exact ih h
    · exact hzy.2.1

lemma idWalkLe_mono {C : Finset G} {Pieces : Finset (SignedBag G)} {k₁ k₂ :
    ℕ} (hk : k₁ ≤ k₂)
    {x y : G} (h : idWalkLe C Pieces k₁ x y) : idWalkLe C Pieces k₂ x y := by
  induction hk with
  | refl => exact h
  | step _ ih => exact .inl ih

lemma idWalkLe_trans {C : Finset G} {Pieces : Finset (SignedBag G)} {k₁ k₂ : ℕ} {x y z : G}
    (hfst : idWalkLe C Pieces k₁ x y) (hsnd : idWalkLe C Pieces k₂ y z) :
    idWalkLe C Pieces (k₁ + k₂) x z := by
  induction k₂ generalizing z with
  | zero =>
    obtain ⟨_, rfl⟩ := hsnd
    simpa using hfst
  | succ k₂ ih =>
    rw [← add_assoc]
    rcases hsnd with hsnd | ⟨w, hw, hwz⟩
    · exact .inl (ih hsnd)
    · exact .inr ⟨w, ih hw, hwz⟩

lemma idWalkLe_symm {C : Finset G} {Pieces : Finset (SignedBag G)} {k : ℕ} {x y : G}
    (h : idWalkLe C Pieces k x y) : idWalkLe C Pieces k y x := by
  induction k generalizing y with
  | zero =>
    obtain ⟨hx, rfl⟩ := h
    exact ⟨hx, rfl⟩
  | succ k ih =>
    rcases h with h | ⟨z, hz, hzy⟩
    · exact .inl (ih h)
    · have hleft : idWalkLe C Pieces 1 y z :=
        .inr ⟨y, ⟨hzy.2.1, rfl⟩, idAdj_symm hzy⟩
      have hright : idWalkLe C Pieces k z x := ih hz
      simpa [add_comm] using idWalkLe_trans hleft hright

lemma cost2_of_idWalkLe [AddCommGroup G] [DecidableEq G] {C E₀ P :
    Finset G} (hE₀_mem : (0 : G) ∈ E₀) (hsym : ∀ x ∈ E₀,
    -x ∈ E₀)
    {Pieces : Finset (SignedBag G)} {r_spl : ℕ}
    (hcost : ∀ p ∈ Pieces, Cost2 E₀ P r_spl (signedSum p))
    {k : ℕ} {x y : G} (h : idWalkLe C Pieces k x y) :
    Cost2 E₀ P (k * r_spl) (x - y) := by
  induction k generalizing y with
  | zero =>
    obtain ⟨_, rfl⟩ := h
    simpa using Cost2.zero hE₀_mem P 0
  | succ k ih =>
    rcases h with h | ⟨z, hz, hzy⟩
    · exact (ih h).up hE₀_mem Subset.rfl (Nat.mul_le_mul_right r_spl (Nat.le_succ k))
    · have hxz := ih hz
      have hzy_cost : Cost2 E₀ P r_spl (z - y) := by
        rcases hzy.2.2 with hp | hp
        · have hcostSpec := hcost _ hp
          simpa [signedSum, sub_eq_add_neg] using hcostSpec
        · have hcostSpec := (hcost _ hp).neg hsym
          have heq : -signedSum ((y, true) ::ₘ (z, false) ::ₘ 0) = z - y := by
            simp [signedSum]; abel
          rwa [heq] at hcostSpec
      have hsum : x - y = (x - z) + (z - y) := by abel
      rw [hsum, Nat.succ_mul]
      exact hxz.plus hzy_cost

/-- The radius-`k` ball in the identification graph around `x`. -/
noncomputable def idBall (C : Finset G) (Pieces : Finset (SignedBag G)) (k : ℕ) (x : G) :
    Finset G :=
  letI := Classical.decPred (idWalkLe C Pieces k x)
  C.filter (idWalkLe C Pieces k x)

lemma mem_idBall {C : Finset G} {Pieces : Finset (SignedBag G)} {k : ℕ} {x y : G} :
    y ∈ idBall C Pieces k x ↔ idWalkLe C Pieces k x y := by
  classical
  simp only [idBall, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨idWalkLe_right_mem h, h⟩⟩

lemma idBall_mono {C : Finset G} {Pieces : Finset (SignedBag G)} {k₁ k₂ :
    ℕ} (hk : k₁ ≤ k₂)
    (x : G) : idBall C Pieces k₁ x ⊆ idBall C Pieces k₂ x := by
  intro y hy
  exact mem_idBall.mpr (idWalkLe_mono hk (mem_idBall.mp hy))

private lemma idBall_stabilize {C : Finset G} {Pieces : Finset (SignedBag G)} {k : ℕ} {x : G}
    (hstab : idBall C Pieces (k + 1) x = idBall C Pieces k x) :
    ∀ m : ℕ, k ≤ m → idBall C Pieces m x = idBall C Pieces k x := by
  intro m hkm
  induction hkm with
  | refl => rfl
  | @step m hkm ih =>
    apply Subset.antisymm
    · intro y hy
      rcases mem_idBall.mp hy with h | ⟨z, hz, hzy⟩
      · exact ih ▸ mem_idBall.mpr h
      · have hzk : idWalkLe C Pieces k x z := mem_idBall.mp (ih ▸ mem_idBall.mpr hz)
        have hyk1 : y ∈ idBall C Pieces (k + 1) x := mem_idBall.mpr (.inr ⟨z, hzk, hzy⟩)
        rwa [hstab] at hyk1
    · exact idBall_mono (Nat.le_succ_of_le hkm) x

/-- Every `k`-ball around `x ∈ C` either has size `≥ k + 1` or has already stabilized to the
full connected component of `x`. -/
lemma idBall_grow_or_stabilize {C : Finset G} {Pieces : Finset (SignedBag G)} {x : G}
    (hx : x ∈ C) (k : ℕ) :
    k + 1 ≤ (idBall C Pieces k x).card ∨
      ∀ m : ℕ, k ≤ m → idBall C Pieces m x = idBall C Pieces k x := by
  induction k with
  | zero =>
    left
    have hmem : x ∈ idBall C Pieces 0 x := mem_idBall.mpr ⟨hx, rfl⟩
    exact Finset.one_le_card.mpr ⟨x, hmem⟩
  | succ k ih =>
    rcases ih with hgrow | hstab
    · by_cases heq : idBall C Pieces (k + 1) x = idBall C Pieces k x
      · exact .inr (fun m hm => (idBall_stabilize heq m (by omega)).trans heq.symm)
      · left
        have hssub : idBall C Pieces k x ⊂ idBall C Pieces (k + 1) x :=
          Finset.ssubset_iff_subset_ne.mpr ⟨idBall_mono (Nat.le_succ k) x, fun h => heq h.symm⟩
        have hlt := card_lt_card hssub
        omega
    · right
      intro m hm
      rw [hstab m (by omega), hstab (k + 1) (Nat.le_succ k)]

/-- The full connected component of `x` in the identification graph. -/
noncomputable def idComp (C : Finset G) (Pieces : Finset (SignedBag G)) (x : G) : Finset G :=
  idBall C Pieces C.card x

lemma idBall_subset_idComp {C : Finset G} {Pieces : Finset (SignedBag G)} {x : G} (hx : x ∈ C)
    (m : ℕ) : idBall C Pieces m x ⊆ idComp C Pieces x := by
  rcases idBall_grow_or_stabilize (Pieces := Pieces) hx C.card with hbig | hstab
  · have hle : (idBall C Pieces C.card x).card ≤ C.card := by
      classical
      exact card_le_card (filter_subset _ C)
    omega
  · by_cases hm : m ≤ C.card
    · exact idBall_mono hm x
    · rw [idComp, ← hstab m (by omega)]

lemma idComp_eq_of_mem {C : Finset G} {Pieces : Finset (SignedBag G)} {x y : G}
    (hx : x ∈ C) (hy : y ∈ idComp C Pieces x) :
    idComp C Pieces y = idComp C Pieces x := by
  have hyC : y ∈ C := idWalkLe_right_mem (mem_idBall.mp hy)
  have hxy : idWalkLe C Pieces C.card x y := mem_idBall.mp hy
  have hyx : idWalkLe C Pieces C.card y x := idWalkLe_symm hxy
  apply Subset.antisymm
  · intro z hz
    have hyz : idWalkLe C Pieces C.card y z := mem_idBall.mp hz
    exact idBall_subset_idComp hx (C.card + C.card) (mem_idBall.mpr (idWalkLe_trans hxy hyz))
  · intro z hz
    have hxz : idWalkLe C Pieces C.card x z := mem_idBall.mp hz
    exact idBall_subset_idComp hyC (C.card + C.card) (mem_idBall.mpr (idWalkLe_trans hyx hxz))

lemma mem_idComp_self {C : Finset G} {Pieces : Finset (SignedBag G)} {x : G} (hx : x ∈ C) :
    x ∈ idComp C Pieces x :=
  mem_idBall.mpr (idWalkLe_refl hx C.card)

lemma idComp_eq_idBall_of_card_le {C : Finset G} {Pieces : Finset (SignedBag G)} {x : G}
    (hx : x ∈ C) {q_id : ℕ} (hsz : (idComp C Pieces x).card ≤ q_id) :
    idComp C Pieces x = idBall C Pieces q_id x := by
  rcases idBall_grow_or_stabilize (Pieces := Pieces) hx q_id with hbig | hstab
  · have hle : (idBall C Pieces q_id x).card ≤ (idComp C Pieces x).card :=
      card_le_card (idBall_subset_idComp hx q_id)
    omega
  · apply Subset.antisymm
    · exact (idBall_mono (Nat.le_max_left C.card q_id) x).trans
        (by rw [hstab (max C.card q_id) (Nat.le_max_right C.card q_id)])
    · exact idBall_subset_idComp hx q_id

lemma idBall_card_gt_of_large {C : Finset G} {Pieces : Finset (SignedBag G)} {x : G}
    (hx : x ∈ C) {q_id : ℕ} (hlarge : q_id < (idComp C Pieces x).card) :
    q_id + 1 ≤ (idBall C Pieces q_id x).card := by
  rcases idBall_grow_or_stabilize (Pieces := Pieces) hx q_id with hbig | hstab
  · exact hbig
  · have heq : idComp C Pieces x ⊆ idBall C Pieces q_id x :=
      (idBall_mono (Nat.le_max_left C.card q_id) x).trans
        (by rw [hstab (max C.card q_id) (Nat.le_max_right C.card q_id)])
    have hle := card_le_card heq
    have hcard_le : (idBall C Pieces q_id x).card ≤ q_id ∨
      q_id + 1 ≤ (idBall C Pieces q_id x).card := by
      omega
    rcases hcard_le with hcard_le | hcard_le
    · omega
    · exact hcard_le

/-- Maximal pairwise-disjoint ball packing inside `Large ⊆ C`. -/
lemma exists_maximal_disjoint_balls {C Large : Finset G} (B : G → Finset G) {q : ℕ}
    (hB_sub : ∀ x ∈ Large, B x ⊆ C)
    (hB_card : ∀ x ∈ Large, q + 1 ≤ (B x).card) :
    ∃ S_id ⊆ Large,
      S_id.card * (q + 1) ≤ C.card ∧
      ∀ x ∈ Large, ∃ s ∈ S_id, ¬ Disjoint (B x) (B s) := by
  classical
  let valid : Finset (Finset G) :=
    Large.powerset.filter fun S => (S : Set G).PairwiseDisjoint B
  have hne : valid.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨S_id, hS_mem, hS_max⟩ := exists_max_image valid Finset.card hne
  obtain ⟨hS_pow, hS_disj⟩ := mem_filter.mp hS_mem
  have hS_sub : S_id ⊆ Large := mem_powerset.mp hS_pow
  have hS_card : S_id.card * (q + 1) ≤ C.card := by
    calc
      S_id.card * (q + 1) = ∑ _s ∈ S_id, (q + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ S_id, (B s).card := sum_le_sum fun s hs => hB_card s (hS_sub hs)
      _ = (S_id.biUnion B).card := (card_biUnion hS_disj).symm
      _ ≤ C.card := card_le_card (biUnion_subset.mpr fun s hs => hB_sub s (hS_sub hs))
  refine ⟨S_id, hS_sub, hS_card, ?_⟩
  intro x hx
  by_contra hnone
  push Not at hnone
  have hx_not : x ∉ S_id := by
    intro hxS
    have hnd := hnone x hxS
    have hBne : (B x).Nonempty := Finset.card_pos.mp (by have := hB_card x hx; omega)
    exact (Finset.not_disjoint_iff.mpr ⟨hBne.choose, hBne.choose_spec, hBne.choose_spec⟩) hnd
  let S' := insert x S_id
  have hS'_disj : (S' : Set G).PairwiseDisjoint B := by
    intro a ha b hb hab
    simp only [S', coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact hnone b hb
    · exact (hnone a ha).symm
    · exact hS_disj ha hb hab
  have hS'_mem : S' ∈ valid :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx, hS_sub⟩), hS'_disj⟩
  have hle := hS_max S' hS'_mem
  rw [card_insert_of_notMem hx_not] at hle
  omega

variable [AddCommGroup G] [DecidableEq G]

open scoped Classical in
/-- Split a family of short relations into bounded classes with a sparse graph of
co-occurrences, after setting aside the marked letters. -/
theorem split_short_relations {C E₀ P : Finset G} (hE₀_mem : (0 : G) ∈ E₀)
    (hsym : ∀ x ∈ E₀, -x ∈ E₀) {L r₀ c d q q_id : ℕ}
    (hL : 1 ≤ L)
    (𝔉 : Finset (SignedBag G))
    (h𝔉_card : ∀ m ∈ 𝔉, m.card ≤ L)
    (h𝔉_supp : ∀ m ∈ 𝔉, supp m ⊆ C)
    (h𝔉_cost : ∀ m ∈ 𝔉, Cost2 E₀ P r₀ (signedSum m))
    (hc : C.card ≤ c * d) (pc : 0 < c) (pd : 0 < d)
    (hq : (2 * C.card + 1) ^ L * d ^ L < 4 ^ q) :
    ∃ (S_spl S_id SetAside : Finset G)
      (Pieces : Finset (SignedBag G))
      (Live : Finset (Finset G))
      (rep : Finset G → G)
      (ΓAdj : Finset G → Finset G → Prop),
      let r_spl := splitRad L r₀ (L - 1)
      let r_fine := (2 * q_id + 1) * r_spl + 1
      let P_fine := P ∪ S_spl ∪ S_id
      let Δ_piece := 1 + (L - 1) * (2 * L * (2 * L * d ^ L + 1) ^ (L - 1))
      let Δ_Γ := q_id * Δ_piece
      S_spl.card ≤ (L - 1) * L * (q * (2 * c)) ∧
      S_id.card * (q_id + 1) ≤ C.card ∧
      SetAside ⊆ C ∧
      (∀ p ∈ Pieces, 1 ≤ p.card ∧ p.card ≤ L ∧ SingleSign p ∧ supp p ⊆ C ∧
        Cost2 E₀ P_fine r_spl (signedSum p)) ∧
      (∀ m ∈ 𝔉, ∃ (P_canc P_pieces : Multiset (SignedBag G)),
        (∀ p ∈ P_canc, ∃ x : G, p = cancelPair x) ∧
        (∀ p ∈ P_pieces, p ∈ Pieces) ∧
        P_canc.join + P_pieces.join = m) ∧
      (∀ x ∈ SetAside, Cost2 E₀ P_fine r_fine x) ∧
      (∀ K ∈ Live, K ⊆ C \ SetAside ∧ K.Nonempty ∧ K.card ≤ q_id ∧ rep K ∈ K) ∧
      (∀ x ∈ C \ SetAside, ∃! K ∈ Live, x ∈ K) ∧
      (∀ K ∈ Live, ∀ u ∈ K, ∀ v ∈ K, Cost2 E₀ P_fine r_fine (u - v)) ∧
      (∀ K₁ K₂, ΓAdj K₁ K₂ → K₁ ∈ Live ∧ K₂ ∈ Live ∧
        K₁ ≠ K₂ ∧ ΓAdj K₂ K₁) ∧
      (∀ K ∈ Live, (Live.filter (ΓAdj K)).card ≤ Δ_Γ) ∧
      (∀ p ∈ Pieces, ∀ K₁ ∈ Live, ∀ K₂ ∈ Live, ∀ u ∈ K₁, ∀ v ∈ K₂,
        u ∈ supp p → v ∈ supp p → K₁ = K₂ ∨ ΓAdj K₁ K₂) ∧
      (∀ p ∈ Pieces, ∀ K ∈ Live, ∀ x ∈ K,
        p.filter (fun t => t.2 = true) = (x, true) ::ₘ 0 →
        (∃ y : G, (y, false) ∈ p) ∧
        (∀ y : G, p = (x, true) ::ₘ (y, false) ::ₘ 0 → y ∈ K)) ∧
      (∃ NonEdgeCenters : Finset G,
        NonEdgeCenters.card ≤ 1 + Live.card + Live.card * (1 + Δ_Γ + Δ_Γ ^ 2) ∧
        ∀ c₁ ∈ C, ∀ c₂ ∈ C,
          (∃ K₁ ∈ Live, ∃ K₂ ∈ Live, c₁ ∈ K₁ ∧ c₂ ∈ K₂ ∧
            K₁ ≠ K₂ ∧ ¬ ΓAdj K₁ K₂ ∧ ¬ ∃ K₃ ∈ Live,
              ΓAdj K₁ K₃ ∧ ΓAdj K₃ K₂) ∨
          (∃ ctr ∈ NonEdgeCenters, Cost2 E₀ P_fine (2 * r_fine) (c₁ + c₂ - ctr))) := by
  classical
  -- cancel opposite-sign pairs in every `m ∈ 𝔉` to get a `SingleSign` family `𝔉_core`.
  have hcr (m : SignedBag G) :
      ∃ (r : SignedBag G) (P_canc : Multiset (SignedBag G)),
        SingleSign r ∧ (∀ p ∈ P_canc, ∃ x : G, p = cancelPair x) ∧
        r + P_canc.join = m ∧ r.card ≤ m.card ∧ signedSum r = signedSum m :=
    cancel_reduce m
  choose coreOf cancOf hcore_ss hcanc_spec hcore_join hcore_card hcore_sum using hcr
  let 𝔉_core : Finset (SignedBag G) := (𝔉.image coreOf).filter fun r => 1 ≤ r.card
  have h𝔉c_card : ∀ r ∈ 𝔉_core, 1 ≤ r.card ∧ r.card ≤ (L - 1) + 1 := by
    intro r hr
    obtain ⟨hr_im, hr1⟩ := mem_filter.mp hr
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hr_im
    exact ⟨hr1, (hcore_card m).trans (by have := h𝔉_card m hm; omega)⟩
  have h𝔉c_ss : ∀ r ∈ 𝔉_core, SingleSign r := by
    intro r hr
    obtain ⟨m, _, rfl⟩ := mem_image.mp (mem_filter.mp hr).1
    exact hcore_ss m
  have h𝔉c_supp : ∀ r ∈ 𝔉_core, supp r ⊆ C := by
    intro r hr
    obtain ⟨m, hm, rfl⟩ := mem_image.mp (mem_filter.mp hr).1
    have hle : coreOf m ≤ m := by
      conv_rhs => rw [← hcore_join m]
      exact Multiset.le_add_right _ _
    exact (supp_le_of_le hle).trans (h𝔉_supp m hm)
  have h𝔉c_cost : ∀ r ∈ 𝔉_core, Cost2 E₀ P r₀ (signedSum r) := by
    intro r hr
    obtain ⟨m, hm, rfl⟩ := mem_image.mp (mem_filter.mp hr).1
    rw [hcore_sum m]
    exact h𝔉_cost m hm
  -- run downward support splitting on `𝔉_core`.
  obtain ⟨S_spl, Pieces, hS_spl_card, hPieces_spec, hPieces_dec, hPieces_deg⟩ :=
    downward_split_iter hE₀_mem hsym hc pc pd hq (L - 1) (by omega) P r₀ 𝔉_core
      h𝔉c_card h𝔉c_ss h𝔉c_supp h𝔉c_cost
  let r_spl := splitRad L r₀ (L - 1)
  let r_fine := (2 * q_id + 1) * r_spl + 1
  -- identification components, set-aside vertices, and maximal `q_id`-ball packing.
  let Large := C.filter fun x => q_id < (idComp C Pieces x).card
  let HasSingle := C.filter fun x =>
    ∃ z ∈ idComp C Pieces x, ((z, true) ::ₘ 0) ∈ Pieces ∨ ((z, false) ::ₘ 0) ∈ Pieces
  let SetAside := Large ∪ HasSingle
  have hSA_sub : SetAside ⊆ C := union_subset (filter_subset _ C) (filter_subset _ C)
  obtain ⟨S_id, hS_id_sub, hS_id_card, hS_id_max⟩ :=
    exists_maximal_disjoint_balls (C := C) (Large := Large) (B := idBall C Pieces q_id) (q := q_id)
      (fun x _ => by classical exact filter_subset _ C)
      (fun x hx => idBall_card_gt_of_large (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  let P_fine := P ∪ S_spl ∪ S_id
  have hPieces_cost_spl : ∀ p ∈ Pieces, Cost2 E₀ (P ∪ S_spl) r_spl (signedSum p) :=
    fun p hp => (hPieces_spec p hp).2.2.2.2
  -- Live classes = components of `C \ SetAside`.
  let Live : Finset (Finset G) := (C \ SetAside).image (idComp C Pieces)
  have hLive_ne : ∀ K ∈ Live, K.Nonempty := by
    intro K hK
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hK
    exact ⟨x, mem_idComp_self (mem_sdiff.mp hx).1⟩
  have hrep_ex (K : Finset G) : ∃ x : G, K ∈ Live → x ∈ K := by
    by_cases hK : K ∈ Live
    · exact ⟨(hLive_ne K hK).choose, fun _ => (hLive_ne K hK).choose_spec⟩
    · exact ⟨0, fun h => (hK h).elim⟩
  choose rep hrep using hrep_ex
  -- Components are invariant across `SetAside` (if one vertex is in `SetAside`, the whole component
  -- is in `SetAside`).
  have hComp_SA : ∀ x ∈ C, ∀ y ∈ idComp C Pieces x, x ∈ SetAside ↔ y ∈ SetAside := by
    intro x hx y hy
    have hyC : y ∈ C := idWalkLe_right_mem (mem_idBall.mp hy)
    have hEq : idComp C Pieces y = idComp C Pieces x := idComp_eq_of_mem hx hy
    simp only [SetAside, Large, HasSingle, mem_union, mem_filter, hEq, hx, hyC, true_and]
  have hLive_props : ∀ K ∈ Live, K ⊆ C \ SetAside ∧ K.Nonempty ∧
    K.card ≤ q_id ∧ rep K ∈ K := by
    intro K hK
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hK
    obtain ⟨hxC, hxNotSA⟩ := mem_sdiff.mp hx
    have hsub : idComp C Pieces x ⊆ C \ SetAside := by
      intro y hy
      have hyC : y ∈ C := idWalkLe_right_mem (mem_idBall.mp hy)
      exact mem_sdiff.mpr ⟨hyC, fun hySA => hxNotSA ((hComp_SA x hxC y hy).mpr hySA)⟩
    have hsz : (idComp C Pieces x).card ≤ q_id := by
      by_contra hgt
      apply hxNotSA
      exact mem_union_left _ (mem_filter.mpr ⟨hxC, by omega⟩)
    exact ⟨hsub, hLive_ne _ hK, hsz, hrep _ hK⟩
  -- Co-occurrence graph `Γ`.
  let ΓAdj : Finset G → Finset G → Prop := fun K₁ K₂ =>
    K₁ ∈ Live ∧ K₂ ∈ Live ∧ K₁ ≠ K₂ ∧
      ∃ p ∈ Pieces, ∃ u ∈ K₁, ∃ v ∈ K₂, u ∈ supp p ∧ v ∈ supp p
  have largeCost (x : G) (hxL : x ∈ Large) : Cost2 E₀ P_fine r_fine x := by
    obtain ⟨s, hs_id, hnd⟩ := hS_id_max x hxL
    obtain ⟨w, hwx, hws⟩ := not_disjoint_iff.mp hnd
    have hxw : idWalkLe C Pieces q_id x w := mem_idBall.mp hwx
    have hws' : idWalkLe C Pieces q_id w s := idWalkLe_symm (mem_idBall.mp hws)
    have hxs : idWalkLe C Pieces (q_id + q_id) x s := idWalkLe_trans hxw hws'
    have hdiff : Cost2 E₀ P_fine (2 * q_id * r_spl) (x - s) := by
      have hsymSpec := cost2_of_idWalkLe hE₀_mem hsym hPieces_cost_spl hxs
      have hq_eq : (q_id + q_id) * r_spl = 2 * q_id * r_spl := by ring
      rw [hq_eq] at hsymSpec
      exact hsymSpec.up hE₀_mem subset_union_left le_rfl
    have hs_unit : Cost2 E₀ P_fine 1 s :=
      Cost2.unit hE₀_mem (mem_union_right _ hs_id)
    have heq : x = (x - s) + s := by abel
    rw [heq]
    exact (hdiff.plus hs_unit).up hE₀_mem Subset.rfl
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
  have setAsideCost (x : G) (hxSA : x ∈ SetAside) : Cost2 E₀ P_fine r_fine x := by
    by_cases hxL : x ∈ Large
    · exact largeCost x hxL
    have hxS := (mem_union.mp hxSA).resolve_left hxL
    obtain ⟨hxC, z, hz_comp, hz_piece⟩ := mem_filter.mp hxS
    have hsz : (idComp C Pieces x).card ≤ q_id := by
      by_contra hgt; exact hxL (mem_filter.mpr ⟨hxC, by omega⟩)
    have hxz : idWalkLe C Pieces q_id x z := by
      rw [idComp_eq_idBall_of_card_le hxC hsz] at hz_comp
      exact mem_idBall.mp hz_comp
    have hdiff : Cost2 E₀ P_fine (q_id * r_spl) (x - z) :=
      (cost2_of_idWalkLe hE₀_mem hsym hPieces_cost_spl hxz).up hE₀_mem subset_union_left le_rfl
    have hz_cost : Cost2 E₀ P_fine r_spl z := by
      rcases hz_piece with hp | hp
      · have hsymSpec := hPieces_cost_spl _ hp
        have hpos : signedSum ((z, true) ::ₘ 0) = z := by simp [signedSum]
        rw [hpos] at hsymSpec
        exact hsymSpec.up hE₀_mem subset_union_left le_rfl
      · have hsymSpec := (hPieces_cost_spl _ hp).neg hsym
        have hneg : -signedSum ((z, false) ::ₘ 0) = z := by simp [signedSum]
        rw [hneg] at hsymSpec
        exact hsymSpec.up hE₀_mem subset_union_left le_rfl
    have heq : x = (x - z) + z := by abel
    rw [heq]
    exact (hdiff.plus hz_cost).up hE₀_mem Subset.rfl
      (Nat.le_succ_of_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)))
  let Δ_Γ := q_id * (1 + (L - 1) * (2 * L * (2 * L * d ^ L + 1) ^ (L - 1)))
  have coverClosePairs :
    (∃ NonEdgeCenters : Finset G,
      NonEdgeCenters.card ≤ 1 + Live.card + Live.card * (1 + Δ_Γ + Δ_Γ ^ 2) ∧
      ∀ c₁ ∈ C, ∀ c₂ ∈ C,
        (∃ K₁ ∈ Live, ∃ K₂ ∈ Live, c₁ ∈ K₁ ∧ c₂ ∈ K₂ ∧
          K₁ ≠ K₂ ∧ ¬ ΓAdj K₁ K₂ ∧ ¬ ∃ K₃ ∈ Live,
            ΓAdj K₁ K₃ ∧ ΓAdj K₃ K₂) ∨
        (∃ ctr ∈ NonEdgeCenters, Cost2 E₀ P_fine (2 * r_fine) (c₁ + c₂ - ctr))) := by
    let ball2 (K : Finset G) : Finset (Finset G) :=
      {K} ∪ Live.filter (ΓAdj K) ∪ (Live.filter (ΓAdj K)).biUnion (fun K' =>
        Live.filter (ΓAdj K'))
    have hball2_card : ∀ K ∈ Live, (ball2 K).card ≤ 1 + Δ_Γ + Δ_Γ ^ 2 := by
      intro K hK
      have hdeg (K' : Finset G) (hK' : K' ∈ Live) : (Live.filter (ΓAdj K')).card ≤ Δ_Γ := by
        let neighC (u : G) : Finset G :=
          C.filter fun v => ∃ p ∈ Pieces, u ∈ supp p ∧ v ∈ supp p
        have hsub : Live.filter (ΓAdj K') ⊆ (K'.biUnion neighC).image (idComp C Pieces) := by
          intro K'' hK''
          obtain ⟨hK''L, _, _, _, p, hp, u, hu, v, hv, hup, hvp⟩ := mem_filter.mp hK''
          have hvC : v ∈ C := (mem_sdiff.mp ((hLive_props K'' hK''L).1 hv)).1
          have hv_in : v ∈ K'.biUnion neighC :=
            mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hvC, p, hp, hup, hvp⟩⟩
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hK''L
          exact mem_image.mpr ⟨v, hv_in, idComp_eq_of_mem (mem_sdiff.mp hy).1 hv⟩
        calc
          (Live.filter (ΓAdj K')).card
              ≤ (K'.biUnion neighC).card := (card_le_card hsub).trans card_image_le
          _ ≤ ∑ u ∈ K', (neighC u).card := card_biUnion_le
          _ ≤ K'.card * (1 + (L - 1) * (2 * L * (2 * L * d ^ L + 1) ^ (L - 1))) := by
            simpa [sum_const, smul_eq_mul] using
              sum_le_sum (s := K') fun u _ => hPieces_deg u
          _ ≤ Δ_Γ := Nat.mul_le_mul_right _ (hLive_props K' hK').2.2.1
      have heq_right : ((Live.filter (ΓAdj K)).biUnion (fun K' =>
        Live.filter (ΓAdj K'))).card ≤ Δ_Γ ^ 2 := by
        calc
          ((Live.filter (ΓAdj K)).biUnion (fun K' => Live.filter (ΓAdj K'))).card
              ≤ ∑ K' ∈ Live.filter (ΓAdj K), (Live.filter (ΓAdj K')).card := card_biUnion_le
          _ ≤ ∑ _K' ∈ Live.filter (ΓAdj K), Δ_Γ :=
            sum_le_sum fun K' hK' => hdeg K' (mem_filter.mp hK').1
          _ = (Live.filter (ΓAdj K)).card * Δ_Γ := by rw [sum_const, smul_eq_mul]
          _ ≤ Δ_Γ * Δ_Γ := Nat.mul_le_mul_right Δ_Γ (hdeg K hK)
          _ = Δ_Γ ^ 2 := (sq Δ_Γ).symm
      calc
        (ball2 K).card
            ≤ ({K} ∪ Live.filter (ΓAdj K)).card +
                ((Live.filter (ΓAdj K)).biUnion (fun K' => Live.filter (ΓAdj K'))).card :=
          card_union_le _ _
        _ ≤ ({K} : Finset _).card + (Live.filter (ΓAdj K)).card + Δ_Γ ^ 2 :=
          Nat.add_le_add (card_union_le _ _) heq_right
        _ ≤ 1 + Δ_Γ + Δ_Γ ^ 2 := by
          rw [card_singleton]
          exact Nat.add_le_add_right (Nat.add_le_add_left (hdeg K hK) 1) _
    let NonEdgePairs : Finset (Finset G × Finset G) :=
      Live.biUnion fun K₁ => (ball2 K₁).image fun K₂ => (K₁, K₂)
    let NonEdgeCenters : Finset G :=
      {0} ∪ Live.image rep ∪ NonEdgePairs.image fun p => rep p.1 + rep p.2
    have hNEC_card : NonEdgeCenters.card ≤ 1 + Live.card + Live.card *
      (1 + Δ_Γ + Δ_Γ ^ 2) := by
      have hNEP : NonEdgePairs.card ≤ Live.card * (1 + Δ_Γ + Δ_Γ ^ 2) := by
        calc
          NonEdgePairs.card
              ≤ ∑ K₁ ∈ Live, ((ball2 K₁).image fun K₂ => (K₁,
                K₂)).card := card_biUnion_le
          _ ≤ ∑ K₁ ∈ Live, (ball2 K₁).card := sum_le_sum fun _ _ => card_image_le
          _ ≤ ∑ _K₁ ∈ Live, (1 + Δ_Γ + Δ_Γ ^ 2) := sum_le_sum hball2_card
          _ = Live.card * (1 + Δ_Γ + Δ_Γ ^ 2) := by rw [sum_const, smul_eq_mul]
      calc
        NonEdgeCenters.card
            ≤ ({0} ∪ Live.image rep).card + (NonEdgePairs.image fun p =>
              rep p.1 + rep p.2).card :=
          card_union_le _ _
        _ ≤ ({0} : Finset G).card + (Live.image rep).card + NonEdgePairs.card :=
          Nat.add_le_add (card_union_le _ _) card_image_le
        _ ≤ 1 + Live.card + Live.card * (1 + Δ_Γ + Δ_Γ ^ 2) := by
          rw [card_singleton]
          exact Nat.add_le_add (Nat.add_le_add_left card_image_le 1) hNEP
    refine ⟨NonEdgeCenters, hNEC_card, ?_⟩
    have hLive_diff : ∀ K ∈ Live, ∀ u ∈ K, Cost2 E₀ P_fine r_fine (u - rep K) := by
      intro K hK u hu
      obtain ⟨hK_sub, _, hK_sz, hrepK⟩ := hLive_props K hK
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hK
      have huC : u ∈ C := (mem_sdiff.mp (hK_sub hu)).1
      have hEq : idComp C Pieces u = idComp C Pieces x := idComp_eq_of_mem (mem_sdiff.mp hx).1 hu
      have hrep' : rep (idComp C Pieces x) ∈ idComp C Pieces u := hEq.symm ▸ hrepK
      have huv : idWalkLe C Pieces q_id u (rep (idComp C Pieces x)) := by
        rw [idComp_eq_idBall_of_card_le huC (hEq.symm ▸ hK_sz)] at hrep'
        exact mem_idBall.mp hrep'
      exact (cost2_of_idWalkLe hE₀_mem hsym hPieces_cost_spl huv).up hE₀_mem subset_union_left
        (Nat.le_succ_of_le (Nat.mul_le_mul_right _ (by omega)))
    intro c₁ hc₁ c₂ hc₂
    by_cases hsymSpec : c₁ ∈ SetAside <;> by_cases heq_right : c₂ ∈ SetAside
    · right
      refine ⟨0, mem_union_left _ (mem_union_left _ (mem_singleton_self 0)), ?_⟩
      rw [sub_zero, two_mul]
      exact (setAsideCost c₁ hsymSpec).plus (setAsideCost c₂ heq_right)
    · right
      let K₂ := idComp C Pieces c₂
      have hK₂ : K₂ ∈ Live := mem_image.mpr ⟨c₂, mem_sdiff.mpr ⟨hc₂,
        heq_right⟩, rfl⟩
      refine ⟨rep K₂, mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨K₂,
        hK₂, rfl⟩)), ?_⟩
      have heq : c₁ + c₂ - rep K₂ = c₁ + (c₂ - rep K₂) := by abel
      rw [heq, two_mul]
      exact (setAsideCost c₁ hsymSpec).plus (hLive_diff K₂ hK₂ c₂ (mem_idComp_self hc₂))
    · right
      let K₁ := idComp C Pieces c₁
      have hK₁ : K₁ ∈ Live := mem_image.mpr ⟨c₁, mem_sdiff.mpr ⟨hc₁,
        hsymSpec⟩, rfl⟩
      refine ⟨rep K₁, mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨K₁,
        hK₁, rfl⟩)), ?_⟩
      have heq : c₁ + c₂ - rep K₁ = (c₁ - rep K₁) + c₂ := by abel
      rw [heq, two_mul]
      exact (hLive_diff K₁ hK₁ c₁ (mem_idComp_self hc₁)).plus (setAsideCost c₂ heq_right)
    · let K₁ := idComp C Pieces c₁
      let K₂ := idComp C Pieces c₂
      have hK₁ : K₁ ∈ Live := mem_image.mpr ⟨c₁, mem_sdiff.mpr ⟨hc₁,
        hsymSpec⟩, rfl⟩
      have hK₂ : K₂ ∈ Live := mem_image.mpr ⟨c₂, mem_sdiff.mpr ⟨hc₂,
        heq_right⟩, rfl⟩
      by_cases hclose : K₁ = K₂ ∨ ΓAdj K₁ K₂ ∨ ∃ K₃ ∈ Live,
        ΓAdj K₁ K₃ ∧ ΓAdj K₃ K₂
      · right
        have hK₂_b : K₂ ∈ ball2 K₁ := by
          rcases hclose with h12eq | hfirstPair | ⟨K₃, hK₃, houterPair, hlastMiddle⟩
          · rw [← h12eq]; exact mem_union_left _ (mem_union_left _ (mem_singleton_self _))
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hK₂, hfirstPair⟩))
          · exact mem_union_right _ (mem_biUnion.mpr
              ⟨K₃, mem_filter.mpr ⟨hK₃, houterPair⟩, mem_filter.mpr ⟨hK₂,
                hlastMiddle⟩⟩)
        have hpair : (K₁, K₂) ∈ NonEdgePairs :=
          mem_biUnion.mpr ⟨K₁, hK₁, mem_image.mpr ⟨K₂, hK₂_b, rfl⟩⟩
        refine ⟨rep K₁ + rep K₂,
          mem_union_right _ (mem_image.mpr ⟨(K₁, K₂), hpair, rfl⟩), ?_⟩
        have heq : c₁ + c₂ - (rep K₁ + rep K₂) = (c₁ - rep K₁) +
          (c₂ - rep K₂) := by abel
        rw [heq, two_mul]
        exact (hLive_diff K₁ hK₁ c₁ (mem_idComp_self hc₁)).plus
          (hLive_diff K₂ hK₂ c₂ (mem_idComp_self hc₂))
      · left
        push Not at hclose
        exact ⟨K₁, hK₁, K₂, hK₂, mem_idComp_self hc₁, mem_idComp_self hc₂,
          hclose.1, hclose.2.1, fun ⟨K₃, hK₃, houterPair, hlastMiddle⟩ => hclose.2.2
            K₃ hK₃ houterPair hlastMiddle⟩
  refine ⟨S_spl, S_id, SetAside, Pieces, Live, rep, ΓAdj,
    hS_spl_card, hS_id_card, hSA_sub, ?_, ?_, setAsideCost, hLive_props,
    ?_, ?_, ?_, ?_, ?_, ?_, coverClosePairs⟩
  · -- Piece invariants in `P_fine`.
    intro p hp
    obtain ⟨hsymSpec, heq_right, hthird, hfourth, hfifth⟩ := hPieces_spec p hp
    exact ⟨hsymSpec, by omega, hthird, hfourth, hfifth.up hE₀_mem subset_union_left le_rfl⟩
  · -- Decomposition of every `m ∈ 𝔉`.
    intro m hm
    by_cases hc0 : (coreOf m).card = 0
    · have hr0 : coreOf m = 0 := Multiset.card_eq_zero.mp hc0
      refine ⟨cancOf m, 0, hcanc_spec m, by simp, ?_⟩
      simpa [hr0] using hcore_join m
    · have hrc : coreOf m ∈ 𝔉_core :=
        mem_filter.mpr ⟨mem_image.mpr ⟨m, hm, rfl⟩, by omega⟩
      obtain ⟨P_pieces, hPp, hjoin⟩ := hPieces_dec (coreOf m) hrc
      refine ⟨cancOf m, P_pieces, hcanc_spec m, hPp, ?_⟩
      rw [hjoin, add_comm, hcore_join m]
  · -- Live classes partition `C \ SetAside`.
    intro x hx
    refine ⟨idComp C Pieces x, ⟨mem_image.mpr ⟨x, hx, rfl⟩,
      mem_idComp_self (mem_sdiff.mp hx).1⟩, ?_⟩
    rintro K ⟨hK, hxK⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hK
    exact (idComp_eq_of_mem (mem_sdiff.mp hy).1 hxK).symm
  · -- Pairwise differences within a live class lie in `Cost2 E₀ P_fine r_fine`.
    intro K hK u hu v hv
    obtain ⟨hK_sub, _, hK_sz, _⟩ := hLive_props K hK
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hK
    have huC : u ∈ C := (mem_sdiff.mp (hK_sub hu)).1
    have hEq : idComp C Pieces u = idComp C Pieces x := idComp_eq_of_mem (mem_sdiff.mp hx).1 hu
    have hv' : v ∈ idComp C Pieces u := hEq.symm ▸ hv
    have huv : idWalkLe C Pieces q_id u v := by
      rw [idComp_eq_idBall_of_card_le huC (hEq.symm ▸ hK_sz)] at hv'
      exact mem_idBall.mp hv'
    exact (cost2_of_idWalkLe hE₀_mem hsym hPieces_cost_spl huv).up hE₀_mem subset_union_left
      (Nat.le_succ_of_le (Nat.mul_le_mul_right _ (by omega)))
  · -- Symmetry and irreflexivity of `ΓAdj`.
    intro K₁ K₂ h
    obtain ⟨hsymSpec, heq_right, hne, p, hp, u, hu, v, hv, hup, hvp⟩ := h
    exact ⟨hsymSpec, heq_right, hne, heq_right, hsymSpec, hne.symm, p, hp,
      v, hv, u, hu, hvp, hup⟩
  · -- Degree bound on `Γ`.
    intro K hK
    let neighC (u : G) : Finset G :=
      C.filter fun v => ∃ p ∈ Pieces, u ∈ supp p ∧ v ∈ supp p
    have hsub : Live.filter (ΓAdj K) ⊆ (K.biUnion neighC).image (idComp C Pieces) := by
      intro K' hK'
      obtain ⟨hK'L, _, _, _, p, hp, u, hu, v, hv, hup, hvp⟩ := mem_filter.mp hK'
      obtain ⟨hK'_sub, _, _, _⟩ := hLive_props K' hK'L
      have hvC : v ∈ C := (mem_sdiff.mp (hK'_sub hv)).1
      have hv_in : v ∈ K.biUnion neighC :=
        mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hvC, p, hp, hup, hvp⟩⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hK'L
      exact mem_image.mpr ⟨v, hv_in, idComp_eq_of_mem (mem_sdiff.mp hy).1 hv⟩
    have hdeg_le : ((K.biUnion neighC).image (idComp C Pieces)).card ≤
        q_id * (1 + (L - 1) * (2 * L * (2 * L * d ^ L + 1) ^ (L - 1))) := by
      calc
        ((K.biUnion neighC).image (idComp C Pieces)).card ≤ (K.biUnion neighC).card :=
          card_image_le
        _ ≤ ∑ u ∈ K, (neighC u).card := card_biUnion_le
        _ ≤ ∑ _u ∈ K, (1 + (L - 1) * (2 * L * (2 * L * d ^ L + 1) ^ (L - 1))) :=
          sum_le_sum fun u _ => hPieces_deg u
        _ = K.card * (1 + (L - 1) * (2 * L * (2 * L * d ^ L + 1) ^ (L - 1))) := by
          rw [sum_const, smul_eq_mul]
        _ ≤ q_id * (1 + (L - 1) * (2 * L * (2 * L * d ^ L + 1) ^ (L - 1))) :=
          Nat.mul_le_mul_right _ (hLive_props K hK).2.2.1
    refine le_trans ?_ hdeg_le
    convert card_le_card hsub
  · -- Property (P1).
    intro p hp K₁ hK₁ K₂ hK₂ u hu v hv hup hvp
    by_cases heq : K₁ = K₂
    · exact .inl heq
    · exact .inr ⟨hK₁, hK₂, heq, p, hp, u, hu, v, hv, hup, hvp⟩
  · -- Property (P2).
    intro p hp K hK x hx hfilt
    have hx_sub : x ∈ C \ SetAside := (hLive_props K hK).1 hx
    obtain ⟨hxC, hxNotSA⟩ := mem_sdiff.mp hx_sub
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hK
    have hK_eq : idComp C Pieces x = idComp C Pieces x₀ :=
      idComp_eq_of_mem (mem_sdiff.mp hx₀).1 hx
    constructor
    · by_contra hno_out
      push Not at hno_out
      have hp_eq : p = (x, true) ::ₘ 0 := by
        have hpart := Multiset.filter_add_not (fun t : G × Bool => t.2 = true) p
        have hfalse0 : p.filter (fun t : G × Bool => ¬ (t.2 = true)) = 0 := by
          rw [Multiset.filter_eq_nil]
          rintro ⟨y, b⟩ hmem hb
          cases b
          · exact hno_out y hmem
          · exact hb rfl
        rw [hfilt, hfalse0, add_zero] at hpart
        exact hpart.symm
      rw [hp_eq] at hp
      apply hxNotSA
      exact mem_union_right _ (mem_filter.mpr ⟨hxC, x, mem_idComp_self hxC, .inl hp⟩)
    · intro y hp_eq
      have hyC : y ∈ C := by
        apply (hPieces_spec p hp).2.2.2.1
        rw [hp_eq]
        exact mem_supp_iff.mpr (.inr (by simp))
      have hadj : idAdj C Pieces x y := ⟨hxC, hyC, .inl (hp_eq ▸ hp)⟩
      have hwalk : idWalkLe C Pieces 1 x y := .inr ⟨x, ⟨hxC, rfl⟩, hadj⟩
      have hy_in : y ∈ idComp C Pieces x := idBall_subset_idComp hxC 1 (mem_idBall.mpr hwalk)
      rwa [hK_eq] at hy_in

end Identification

end TripleSums
