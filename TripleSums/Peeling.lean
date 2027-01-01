/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Degrees

/-!
We apply short-sum matching successively to the remaining letters and obtain a dichotomy for
the local radix. (Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section

/-! ### Three-level nested short-sums suite on `5 • V` -/

/-- Radius schedule for the 3-level nested short-sums suite starting from input radius `r₀`. -/
def r1 (r₀ : ℕ) : ℕ := 2 * r₀ + 7

/-- Input radius for the second matching step. -/
def r1In (r₀ : ℕ) : ℕ := r₀ + r1 r₀

/-- Output radius of the second matching step. -/
def r2 (r₀ : ℕ) : ℕ := 2 * r1In r₀ + 7

/-- Input radius for the third matching step. -/
def r2In (r₀ : ℕ) : ℕ := r1In r₀ + r2 r₀

/-- Output radius of the third matching step. -/
def r3 (r₀ : ℕ) : ℕ := 2 * r2In r₀ + 7

lemma r1_eq (r₀ : ℕ) : r1 r₀ = 2 * r₀ + 7 := rfl
lemma r1In_eq (r₀ : ℕ) : r1In r₀ = r₀ + r1 r₀ := rfl
lemma r2_eq (r₀ : ℕ) : r2 r₀ = 2 * r1In r₀ + 7 := rfl
lemma r2In_eq (r₀ : ℕ) : r2In r₀ = r1In r₀ + r2 r₀ := rfl
lemma r3_eq (r₀ : ℕ) : r3 r₀ = 2 * r2In r₀ + 7 := rfl

lemma r_chain_mono (r₀ : ℕ) :
    r₀ ≤ r1 r₀ ∧ r1 r₀ ≤ r1In r₀ ∧ r1In r₀ ≤ r2 r₀ ∧
      r2 r₀ ≤ r2In r₀ ∧
    r2In r₀ ≤ r3 r₀ ∧ r2In r₀ + r3 r₀ ≤ 2 * r3 r₀ ∧ r3 r₀ = 18 * r₀ + 63 := by
  unfold r3 r2In r2 r1In r1
  omega

attribute [irreducible] r1 r1In r2 r2In r3

/-- Three nested short-sum matchings on `V` covering all shifts in `5 • V`. -/
structure NestedMatchings {G : Type*} [AddCommGroup G] [DecidableEq G]
    (V E₀ P : Finset G) (r₀ m : ℕ) where
  /-- Marks for the first matching step. -/
  P₁ : Finset G
  /-- Marks for ordinary and coefficient-two matching at the second step. -/
  P₂ : Finset G
  /-- Marks for the last matching step. -/
  P₃ : Finset G
  hsub01 : P ⊆ P₁
  hsub12 : P₁ ⊆ P₂
  hsub23 : P₂ ⊆ P₃
  hM1 : ∀ h ∈ (5 : ℕ) • V, ∀ n ≤ 6, Matches 6 V E₀ P P₁ r₀ m n h
  hM2 : ∀ h ∈ (5 : ℕ) • V, ∀ n ≤ 6, Matches 6 V E₀ P₁ P₂ (r1In r₀) m n h
  hC2 : ∀ h ∈ (5 : ℕ) • V, ∀ n ≤ 5, MatchesCoeff2 5 V E₀ P₁ P₂ (r1In r₀) m n h
  hM3 : ∀ h ∈ (5 : ℕ) • V, ∀ n ≤ 6, Matches 6 V E₀ P₂ P₃ (r2In r₀) m n h

lemma card_sumset_le_pow {G : Type*} [AddCommGroup G] [DecidableEq G]
    (V : Finset G) (k : ℕ) : (k • V).card ≤ V.card ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, pow_succ]
    exact card_add_le.trans (Nat.mul_le_mul_right V.card ih)

/-- The nested matchings need at most `28 * q * (2 * c)` additional marks in the first pool. -/
theorem exists_nested_matchings {G : Type*} [AddCommGroup G] [DecidableEq G]
    (V E₀ P : Finset G) (h0E : (0 : G) ∈ E₀) (hsymE : ∀ x ∈ E₀,
      -x ∈ E₀) (h0V : (0 : G) ∈ V)
    {r₀ c d q : ℕ} (hc : V.card ≤ c * d) (pc : 0 < c) (pd : 0 < d)
    (hq : V.card ^ 11 * d ^ 7 < 4 ^ q) :
    ∃ S : NestedMatchings V E₀ P r₀ (7 * d ^ 7),
      S.P₃.card ≤ P.card + 28 * (q * (2 * c)) := by
  have hH6 : ((5 : ℕ) • V - (6 : ℕ) • V).card * d ^ 7 < 4 ^ q := by
    have hcardV_le : ((5 : ℕ) • V - (6 : ℕ) • V).card ≤ V.card ^ 11 := by
      calc ((5 : ℕ) • V - (6 : ℕ) • V).card
          ≤ ((5 : ℕ) • V).card * ((6 : ℕ) • V).card := card_sub_le
        _ ≤ V.card ^ 5 * V.card ^ 6 :=
          Nat.mul_le_mul (card_sumset_le_pow V 5) (card_sumset_le_pow V 6)
        _ = V.card ^ 11 := by rw [← pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hcardV_le) hq
  have hH5 : ((5 : ℕ) • V - (5 : ℕ) • V).card * d ^ 6 < 4 ^ q := by
    have hsub : (5 : ℕ) • V - (5 : ℕ) • V ⊆ (5 : ℕ) • V - (6 : ℕ) • V :=
      sub_subset_sub Subset.rfl (nsmul_subset_nsmul_of_zero h0V (by decide))
    have hdp : d ^ 6 ≤ d ^ 7 := Nat.pow_le_pow_right pd (by decide)
    exact lt_of_le_of_lt (Nat.mul_le_mul (card_le_card hsub) hdp) hH6
  obtain ⟨D₁, hD₁, hM1⟩ := matching 6 V ((5 : ℕ) • V) E₀ P h0E hsymE h0V hc pc pd hH6
  let P₁ := P ∪ D₁
  obtain ⟨D₂a, hD₂a, hM2a⟩ :=
    matching 6 V ((5 : ℕ) • V) E₀ P₁ h0E hsymE h0V hc pc pd hH6
  obtain ⟨D₂b, hD₂b, hC2b⟩ :=
    matching_coeff2 5 V ((5 : ℕ) • V) E₀ P₁ h0E hsymE h0V hc pc pd hH5
  let P₂ := P₁ ∪ D₂a ∪ D₂b
  obtain ⟨D₃, hD₃, hM3⟩ :=
    matching 6 V ((5 : ℕ) • V) E₀ P₂ h0E hsymE h0V hc pc pd hH6
  let P₃ := P₂ ∪ D₃
  have hP12a : P₁ ∪ D₂a ⊆ P₂ := subset_union_left
  have hP12b : P₁ ∪ D₂b ⊆ P₂ :=
    union_subset (subset_union_left.trans subset_union_left) subset_union_right
  refine ⟨⟨P₁, P₂, P₃, subset_union_left, subset_union_left.trans subset_union_left,
    subset_union_left,
    hM1, ?_, ?_, hM3⟩, ?_⟩
  · intro h hh n hn
    obtain ⟨X, hXc, hXu⟩ := hM2a h hh n hn
    refine ⟨X, hXc, fun y hy s hsc hs he => ?_⟩
    rcases hXu y hy s hsc hs he with ⟨x, hx, hc⟩ | ⟨a, ha, hc⟩ | ⟨w, hw, hwc, hc⟩
    · exact .inl ⟨x, hx, hc.up h0E hP12a le_rfl⟩
    · exact .inr (.inl ⟨a, ha, hc.up h0E hP12a le_rfl⟩)
    · exact .inr (.inr ⟨w, hw, hwc, hc.up h0E hP12a le_rfl⟩)
  · intro h hh n hn
    obtain ⟨X, hXc, hXu⟩ := hC2b h hh n hn
    have hm_le : (5 + 1) * d ^ (5 + 1) ≤ 7 * d ^ 7 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pd (by decide))
    refine ⟨X, hXc.trans (Nat.pow_le_pow_left (by omega) n), fun y hy s hsc hs he => ?_⟩
    rcases hXu y hy s hsc hs he with ⟨x, hx, hc⟩ | ⟨w, hw, hwc, hc⟩ | ⟨w, hw, hwc, hc⟩
    · exact .inl ⟨x, hx, hc.up h0E hP12b le_rfl⟩
    · exact .inr (.inl ⟨w, hw, hwc, hc.up h0E hP12b le_rfl⟩)
    · exact .inr (.inr ⟨w, hw, hwc, hc.up h0E hP12b le_rfl⟩)
  · have hcardP₁_le : P₁.card ≤ P.card + D₁.card := card_union_le P D₁
    have hcardP₂_le : P₂.card ≤ P₁.card + D₂a.card + D₂b.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have hcardP₃_le : P₃.card ≤ P₂.card + D₃.card := card_union_le P₂ D₃
    dsimp only
    omega

/-! ### `HasNo3Tuple` (`B₄`) and the unified 3-step & coeff-2 peeling engines -/

/-- No changed 3-tuple for `3 • b` in `V` within `Cost2 E₀ Q R`. -/
def HasNo3Tuple {G : Type*} [AddCommGroup G] [DecidableEq G]
    (V E₀ Q : Finset G) (R : ℕ) (b : G) : Prop :=
  ∀ u₁ ∈ V, ∀ u₂ ∈ V, ∀ u₃ ∈ V,
    Cost2 E₀ Q R ((3 : ℕ) • b - (u₁ + u₂ + u₃)) → u₁ = b ∧ u₂ = b ∧ u₃ = b

lemma multiset_card3_eq_of_hasNo3Tuple {G : Type*} [AddCommGroup G] [DecidableEq G]
    {V E₀ Q : Finset G} {R : ℕ} {b : G} (hb : HasNo3Tuple V E₀ Q R b)
    {s : Multiset G} (hc : s.card = 3) (hV : ∀ x ∈ s, x ∈ V)
    (he : Cost2 E₀ Q R ((3 : ℕ) • b - s.sum)) :
    s = b ::ₘ b ::ₘ b ::ₘ 0 := by
  obtain ⟨u₁, hu₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
  let s₁ := s.erase u₁
  have hs₁c : s₁.card = 2 := by rw [Multiset.card_erase_of_mem hu₁, hc]; rfl
  obtain ⟨u₂, hu₂⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s₁.card)
  let s₂ := s₁.erase u₂
  have hs₂c : s₂.card = 1 := by rw [Multiset.card_erase_of_mem hu₂, hs₁c]; rfl
  obtain ⟨u₃, hu₃⟩ := Multiset.card_eq_one.mp hs₂c
  have hs_eq : s = u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0 := by
    have hcons_erase_left := Multiset.cons_erase hu₁
    have hcons_erase_right := Multiset.cons_erase hu₂
    rw [show s₁.erase u₂ = s₂ from rfl, hu₃] at hcons_erase_right
    rw [show s.erase u₁ = s₁ from rfl, ← hcons_erase_right] at hcons_erase_left
    exact hcons_erase_left.symm
  have hsum : s.sum = u₁ + u₂ + u₃ := by rw [hs_eq]; simp [add_assoc]
  rw [hsum] at he
  have h1V : u₁ ∈ V := hV u₁ (by rw [hs_eq]; simp)
  have h2V : u₂ ∈ V := hV u₂ (by rw [hs_eq]; simp)
  have h3V : u₃ ∈ V := hV u₃ (by rw [hs_eq]; simp)
  obtain ⟨rfl, rfl, rfl⟩ := hb u₁ h1V u₂ h2V u₃ h3V he
  exact hs_eq

lemma hasNo3Tuple_forbid_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    {V E₀ Q : Finset G} {R : ℕ} {b : G} (hb : HasNo3Tuple V E₀ Q R b) (hb0 : b ≠ 0)
    {s : Multiset G} (hc : s.card = 3) (hV : ∀ x ∈ s, x ∈ V) (h0s : (0 : G) ∈ s)
    (he : Cost2 E₀ Q R ((3 : ℕ) • b - s.sum)) : False := by
  have heq := multiset_card3_eq_of_hasNo3Tuple hb hc hV he
  rw [heq] at h0s
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h0s
  rcases h0s with h | h | h <;> exact hb0 h.symm

/-- Pad a multiset `w` (`w.card ≤ n`) with `0`s up to cardinality `n`. -/
private def padZero {G : Type*} [Zero G] (n : ℕ) (w : Multiset G) : Multiset G :=
  w + Multiset.replicate (n - w.card) 0

private lemma card_padZero {G : Type*} [Zero G] {n : ℕ} {w : Multiset G} (h : w.card ≤ n) :
    (padZero n w).card = n := by
  simp [padZero]; omega

private lemma sum_padZero {G : Type*} [AddCommMonoid G] (n : ℕ) (w : Multiset G) :
    (padZero n w).sum = w.sum := by
  simp [padZero]

private lemma zero_mem_padZero {G : Type*} [Zero G] {n : ℕ} {w : Multiset G} (h : w.card < n) :
    (0 : G) ∈ padZero n w := by
  refine Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))

private lemma mem_padZero_V {G : Type*} [Zero G] {V : Finset G} (h0V : (0 : G) ∈ V)
    {n : ℕ} {w : Multiset G} (hw : ∀ x ∈ w, x ∈ V) : ∀ x ∈ padZero n w, x ∈ V := by
  intro x hx
  rcases Multiset.mem_add.mp hx with h | h
  · exact hw x h
  · rw [Multiset.eq_of_mem_replicate h]; exact h0V

/-- Extract the 3-step exceptional sets for `triple_peel_from_B4` and prove the unified 3-step
peeling theorem for any `b ∈ B₄` (`HasNo3Tuple V E₀ S.P₃ (2 * r3 r₀) b`). -/
theorem triple_peel_from_B4 {G : Type*} [AddCommGroup G] [DecidableEq G]
    {V E₀ P : Finset G} {r₀ m : ℕ} (S : NestedMatchings V E₀ P r₀ m)
    (h0E : (0 : G) ∈ E₀) (hsymE : ∀ x ∈ E₀, -x ∈ E₀) (h0V : (0 : G) ∈ V)
    {b v₁ v₂ v₃ : G} (hb0 : b ≠ 0)
    (hv₁V : v₁ ∈ V) (hv₂V : v₂ ∈ V) (hv₃V : v₃ ∈ V)
    (hB4 : HasNo3Tuple V E₀ S.P₃ (2 * r3 r₀) b)
    (hv₁_nz : ¬ Cost2 E₀ S.P₃ (r3 r₀) v₁) (hv₂_nz :
      ¬ Cost2 E₀ S.P₃ (r3 r₀) v₂)
    (X₃ : Finset G)
    (hX₃_use : ∀ y ∈ V, ∀ s : Multiset G, s.card = 4 → (∀ a ∈ s, a ∈ V) →
      Cost2 E₀ S.P₂ (r2In r₀) ((3 : ℕ) • b + y - s.sum) →
      (∃ x ∈ X₃, Cost2 E₀ S.P₃ (r3 r₀) (y - x)) ∨
      (∃ a ∈ s, Cost2 E₀ S.P₃ (r3 r₀) (y - a)) ∨
      (∃ w ≤ s, w.card + 2 ≤ 4 ∧ Cost2 E₀ S.P₃ (r3 r₀) ((3 : ℕ) • b - w.sum)))
    (X₂ : Finset G)
    (hX₂_use : ∀ y ∈ V, ∀ s : Multiset G, s.card = 5 → (∀ a ∈ s, a ∈ V) →
      Cost2 E₀ S.P₁ (r1In r₀) (((3 : ℕ) • b + v₁) + y - s.sum) →
      (∃ x ∈ X₂, Cost2 E₀ S.P₂ (r2 r₀) (y - x)) ∨
      (∃ a ∈ s, Cost2 E₀ S.P₂ (r2 r₀) (y - a)) ∨
      (∃ w ≤ s, w.card + 2 ≤ 5 ∧ Cost2 E₀ S.P₂ (r2 r₀) (((3 :
        ℕ) • b + v₁) - w.sum)))
    (X₁ : Finset G)
    (hX₁_use : ∀ y ∈ V, ∀ s : Multiset G, s.card = 6 → (∀ a ∈ s, a ∈ V) →
      Cost2 E₀ P r₀ (((3 : ℕ) • b + v₁ + v₂) + y - s.sum) →
      (∃ x ∈ X₁, Cost2 E₀ S.P₁ (r1 r₀) (y - x)) ∨
      (∃ a ∈ s, Cost2 E₀ S.P₁ (r1 r₀) (y - a)) ∨
      (∃ w ≤ s, w.card + 2 ≤ 6 ∧ Cost2 E₀ S.P₁ (r1 r₀) (((3 :
        ℕ) • b + v₁ + v₂) - w.sum)))
    (hav₁ : ∀ x ∈ X₃, ¬ Cost2 E₀ S.P₃ (r3 r₀) (v₁ - x))
    (hav₂ : ∀ x ∈ X₂, ¬ Cost2 E₀ S.P₂ (r2 r₀) (v₂ - x))
    (hav₃ : ∀ x ∈ X₁, ¬ Cost2 E₀ S.P₁ (r1 r₀) (v₃ - x))
    {s : Multiset G} (hsc : s.card = 6) (hsV : ∀ a ∈ s, a ∈ V)
    (hrel : Cost2 E₀ P r₀ ((3 : ℕ) • b + v₁ + v₂ + v₃ - s.sum)) :
    ∃ a₁ ∈ V, ∃ a₂ ∈ V, ∃ a₃ ∈ V,
      s = b ::ₘ b ::ₘ b ::ₘ a₁ ::ₘ a₂ ::ₘ a₃ ::ₘ 0 ∧
      Cost2 E₀ S.P₃ (r3 r₀) (v₁ - a₁) ∧
      Cost2 E₀ S.P₃ (r3 r₀) (v₂ - a₂) ∧
      Cost2 E₀ S.P₃ (r3 r₀) (v₃ - a₃) := by
  have hm := r_chain_mono r₀
  have hsub03 : P ⊆ S.P₃ := S.hsub01.trans (S.hsub12.trans S.hsub23)
  have hsub13 : S.P₁ ⊆ S.P₃ := S.hsub12.trans S.hsub23
  -- Helper 1: no 4-multiset `s₄` containing `0` can satisfy `3 b + v₁ ≈ s₄.sum` at
  -- `(P₂, r2In r₀)`.
  have hs₄_mem : ∀ s₄ : Multiset G, s₄.card = 4 → (∀ a ∈ s₄,
    a ∈ V) → (0 : G) ∈ s₄ →
      ¬ Cost2 E₀ S.P₂ (r2In r₀) ((3 : ℕ) • b + v₁ - s₄.sum) := by
    intro s₄ hc₄ hV₄ hzeroMem he₄
    rcases hX₃_use v₁ hv₁V s₄ hc₄ hV₄ he₄ with ⟨x, hx,
      hxc⟩ | ⟨a, ha, hac⟩ | ⟨w, hw, hwc, hwc_e⟩
    · exact hav₁ x hx hxc
    · have ha0 : a ≠ 0 := fun h => hv₁_nz (by simpa [h] using hac)
      have h0_er : (0 : G) ∈ s₄.erase a :=
        (Multiset.mem_erase_of_ne (Ne.symm ha0)).mpr hzeroMem
      have her_c : (s₄.erase a).card = 3 := by
        rw [Multiset.card_erase_of_mem ha, hc₄]; rfl
      have her_e : Cost2 E₀ S.P₃ (2 * r3 r₀) ((3 : ℕ) • b - (s₄.erase a).sum) := by
        have hminus_left := (he₄.up h0E S.hsub23 le_rfl).minus hsymE hac
        have hsum : a + (s₄.erase a).sum = s₄.sum := by
          rw [← Multiset.sum_cons, Multiset.cons_erase ha]
        rw [show (3 : ℕ) • b + v₁ - s₄.sum - (v₁ - a) = (3 :
          ℕ) • b - (s₄.erase a).sum by
          rw [← hsum]; abel] at hminus_left
        exact hminus_left.up h0E Subset.rfl hm.2.2.2.2.2.1
      exact hasNo3Tuple_forbid_zero hB4 hb0 her_c
        (fun z hz => hV₄ z (Multiset.mem_of_mem_erase hz)) h0_er her_e
    · let w₃ := padZero 3 w
      exact hasNo3Tuple_forbid_zero hB4 hb0 (card_padZero (by omega))
        (mem_padZero_V h0V fun z hz => hV₄ z (Multiset.mem_of_le hw hz))
        (zero_mem_padZero (by omega))
        (by rw [sum_padZero]; exact hwc_e.up h0E Subset.rfl (by omega))
  -- Helper 2: no 5-multiset `s₅` containing `0` can satisfy `3 b + v₁ + v₂ ≈ s₅.sum`
  -- at `(P₁, r1In r₀)`.
  have hs₅_mem : ∀ s₅ : Multiset G, s₅.card = 5 → (∀ a ∈ s₅,
    a ∈ V) → (0 : G) ∈ s₅ →
      ¬ Cost2 E₀ S.P₁ (r1In r₀) (((3 : ℕ) • b + v₁) + v₂ - s₅.sum) := by
    intro s₅ hc₅ hV₅ hzeroRem he₅
    rcases hX₂_use v₂ hv₂V s₅ hc₅ hV₅ he₅ with ⟨x, hx,
      hxc⟩ | ⟨a, ha, hac⟩ | ⟨w, hw, hwc, hwc_e⟩
    · exact hav₂ x hx hxc
    · have ha0 : a ≠ 0 := fun h => hv₂_nz (by simpa [h] using hac.up h0E S.hsub23 (by omega))
      have h0_er : (0 : G) ∈ s₅.erase a :=
        (Multiset.mem_erase_of_ne (Ne.symm ha0)).mpr hzeroRem
      have her_c : (s₅.erase a).card = 4 := by
        rw [Multiset.card_erase_of_mem ha, hc₅]; rfl
      have her_e : Cost2 E₀ S.P₂ (r2In r₀) ((3 : ℕ) • b + v₁ - (s₅.erase a).sum) := by
        have hminus_left := (he₅.up h0E S.hsub12 le_rfl).minus hsymE hac
        have hsum : a + (s₅.erase a).sum = s₅.sum := by
          rw [← Multiset.sum_cons, Multiset.cons_erase ha]
        rw [show (3 : ℕ) • b + v₁ + v₂ - s₅.sum - (v₂ - a) =
          (3 : ℕ) • b + v₁ - (s₅.erase a).sum by
          rw [← hsum]; abel] at hminus_left
        rw [← r2In_eq] at hminus_left
        exact hminus_left
      exact hs₄_mem (s₅.erase a) her_c
        (fun z hz => hV₅ z (Multiset.mem_of_mem_erase hz)) h0_er her_e
    · let w₄ := padZero 4 w
      exact hs₄_mem w₄ (card_padZero (by omega))
        (mem_padZero_V h0V fun z hz => hV₅ z (Multiset.mem_of_le hw hz))
        (zero_mem_padZero (by omega))
        (by rw [sum_padZero]; exact hwc_e.up h0E Subset.rfl hm.2.2.2.1)
  -- Peel `v₃` at Level 1.
  rcases hX₁_use v₃ hv₃V s hsc hsV hrel with ⟨x, hx, hxc⟩ | ⟨a₃,
    ha₃, ha₃c⟩ | ⟨w, hw, hwc, hwc_e⟩
  · exact (hav₃ x hx hxc).elim
  · let s₅ := s.erase a₃
    have hs₅c : s₅.card = 5 := by rw [Multiset.card_erase_of_mem ha₃, hsc]; rfl
    have hs₅V : ∀ a ∈ s₅, a ∈ V := fun a ha => hsV a (Multiset.mem_of_mem_erase ha)
    have hs₅e : Cost2 E₀ S.P₁ (r1In r₀) (((3 : ℕ) • b + v₁) + v₂ - s₅.sum) := by
      have hminus_left := (hrel.up h0E S.hsub01 le_rfl).minus hsymE ha₃c
      have hsum : a₃ + s₅.sum = s.sum := by
        rw [← Multiset.sum_cons, Multiset.cons_erase ha₃]
      rw [show (3 : ℕ) • b + v₁ + v₂ + v₃ - s.sum - (v₃ - a₃) =
          (3 : ℕ) • b + v₁ + v₂ - s₅.sum by rw [← hsum]; abel] at hminus_left
      rw [← r1In_eq] at hminus_left
      exact hminus_left
    -- Peel `v₂` at Level 2.
    rcases hX₂_use v₂ hv₂V s₅ hs₅c hs₅V hs₅e with ⟨x, hx,
      hxc⟩ | ⟨a₂, ha₂, ha₂c⟩ | ⟨w, hw, hwc, hwc_e⟩
    · exact (hav₂ x hx hxc).elim
    · let s₄ := s₅.erase a₂
      have hs₄c : s₄.card = 4 := by rw [Multiset.card_erase_of_mem ha₂, hs₅c]; rfl
      have hs₄V : ∀ a ∈ s₄, a ∈ V := fun a ha => hs₅V a (Multiset.mem_of_mem_erase ha)
      have hs₄e : Cost2 E₀ S.P₂ (r2In r₀) ((3 : ℕ) • b + v₁ - s₄.sum) := by
        have hminus_left := (hs₅e.up h0E S.hsub12 le_rfl).minus hsymE ha₂c
        have hsum : a₂ + s₄.sum = s₅.sum := by
          rw [← Multiset.sum_cons, Multiset.cons_erase ha₂]
        rw [show (3 : ℕ) • b + v₁ + v₂ - s₅.sum - (v₂ - a₂) =
            (3 : ℕ) • b + v₁ - s₄.sum by rw [← hsum]; abel] at hminus_left
        rw [← r2In_eq] at hminus_left
        exact hminus_left
      -- Peel `v₁` at Level 3.
      rcases hX₃_use v₁ hv₁V s₄ hs₄c hs₄V hs₄e with ⟨x,
        hx, hxc⟩ | ⟨a₁, ha₁, ha₁c⟩ | ⟨w, hw, hwc, hwc_e⟩
      · exact (hav₁ x hx hxc).elim
      · let s₃ := s₄.erase a₁
        have hs₃c : s₃.card = 3 := by rw [Multiset.card_erase_of_mem ha₁, hs₄c]; rfl
        have hs₃V : ∀ a ∈ s₃, a ∈ V := fun a ha => hs₄V a (Multiset.mem_of_mem_erase ha)
        have hs₃e : Cost2 E₀ S.P₃ (2 * r3 r₀) ((3 : ℕ) • b - s₃.sum) := by
          have hminus_left := (hs₄e.up h0E S.hsub23 le_rfl).minus hsymE ha₁c
          have hsum : a₁ + s₃.sum = s₄.sum := by
            rw [← Multiset.sum_cons, Multiset.cons_erase ha₁]
          rw [show (3 : ℕ) • b + v₁ - s₄.sum - (v₁ - a₁) =
              (3 : ℕ) • b - s₃.sum by rw [← hsum]; abel] at hminus_left
          exact hminus_left.up h0E Subset.rfl hm.2.2.2.2.2.1
        have hs₃_eq : s₃ = b ::ₘ b ::ₘ b ::ₘ 0 :=
          multiset_card3_eq_of_hasNo3Tuple hB4 hs₃c hs₃V hs₃e
        have hs_eq : s = b ::ₘ b ::ₘ b ::ₘ a₁ ::ₘ a₂ ::ₘ a₃ ::ₘ 0 := by
          have e1 : a₃ ::ₘ s₅ = s := Multiset.cons_erase ha₃
          have e2 : a₂ ::ₘ s₄ = s₅ := Multiset.cons_erase ha₂
          have e3 : a₁ ::ₘ s₃ = s₄ := Multiset.cons_erase ha₁
          rw [← e1, ← e2, ← e3, hs₃_eq]
          have hadd : a₃ ::ₘ a₂ ::ₘ a₁ ::ₘ b ::ₘ b ::ₘ b ::ₘ 0 =
              (a₃ ::ₘ a₂ ::ₘ a₁ ::ₘ 0) + (b ::ₘ b ::ₘ b ::ₘ 0) := by
            simp only [Multiset.cons_add, Multiset.zero_add]
          rw [hadd, add_comm]
          simp only [Multiset.cons_add, Multiset.zero_add]
          rw [Multiset.cons_swap a₃ a₂, Multiset.cons_swap a₃ a₁,
            Multiset.cons_swap a₂ a₁]
        refine ⟨a₁, hs₄V a₁ ha₁, a₂, hs₅V a₂ ha₂, a₃,
          hsV a₃ ha₃, hs_eq, ha₁c,
          ha₂c.up h0E S.hsub23 (by omega), ha₃c.up h0E hsub13 (by omega)⟩
      · exfalso
        let w₃ := padZero 3 w
        exact hasNo3Tuple_forbid_zero hB4 hb0 (card_padZero (by omega))
          (mem_padZero_V h0V fun z hz => hs₄V z (Multiset.mem_of_le hw hz))
          (zero_mem_padZero (by omega))
          (by rw [sum_padZero]; exact hwc_e.up h0E Subset.rfl (by omega))
    · exfalso
      let w₄ := padZero 4 w
      exact hs₄_mem w₄ (card_padZero (by omega))
        (mem_padZero_V h0V fun z hz => hs₅V z (Multiset.mem_of_le hw hz))
        (zero_mem_padZero (by omega))
        (by rw [sum_padZero]; exact hwc_e.up h0E Subset.rfl hm.2.2.2.1)
  · exfalso
    let w₅ := padZero 5 w
    exact hs₅_mem w₅ (card_padZero (by omega))
      (mem_padZero_V h0V fun z hz => hsV z (Multiset.mem_of_le hw hz))
      (zero_mem_padZero (by omega))
      (by rw [sum_padZero]; exact hwc_e.up h0E Subset.rfl hm.2.1)

/-- Coefficient-`2` peeling theorem for `b₁, b₂ ∈ B₄`: if `3 b₁ + 2 b₂ +
  v₃ ≈ s.sum` and `v₃`,
`2 b₂` avoid the Level-1 and Level-2 exceptional sets, then `s = {b₁, b₁,
  b₁, b₂, b₂, a₃}` with
`v₃ - a₃ ∈ Cost2 E₀ S.P₃ (r3 r₀)`. -/
theorem coeff2_peel_from_B4 {G : Type*} [AddCommGroup G] [DecidableEq G]
    {V E₀ P : Finset G} {r₀ m : ℕ} (S : NestedMatchings V E₀ P r₀ m)
    (h0E : (0 : G) ∈ E₀) (hsymE : ∀ x ∈ E₀, -x ∈ E₀) (h0V : (0 : G) ∈ V)
    {b₁ b₂ v₃ : G} (hb₁0 : b₁ ≠ 0) (hb₂V :
      b₂ ∈ V) (hb₂0 : b₂ ≠ 0)
    (hv₃V : v₃ ∈ V)
    (hB4₁ : HasNo3Tuple V E₀ S.P₃ (2 * r3 r₀) b₁)
    (hB4₂ : HasNo3Tuple V E₀ S.P₃ (2 * r3 r₀) b₂)
    (X_c2 : Finset G)
    (hXc2_use : ∀ y ∈ V, ∀ s : Multiset G, s.card = 5 → (∀ a ∈ s, a ∈ V) →
      Cost2 E₀ S.P₁ (r1In r₀) ((3 : ℕ) • b₁ + (2 : ℕ) • y - s.sum) →
      (∃ x ∈ X_c2, Cost2 E₀ S.P₂ (r2 r₀) ((2 : ℕ) • y - x)) ∨
      (∃ w ≤ s, w.card ≤ 2 ∧ Cost2 E₀ S.P₂ (r2 r₀) ((2 : ℕ) • y - w.sum)) ∨
      (∃ w ≤ s, w.card + 3 ≤ 5 ∧ Cost2 E₀ S.P₂ (r2 r₀) ((3 : ℕ) • b₁ - w.sum)))
    (X₁ : Finset G)
    (hX₁_use : ∀ y ∈ V, ∀ s : Multiset G, s.card = 6 → (∀ a ∈ s, a ∈ V) →
      Cost2 E₀ P r₀ (((3 : ℕ) • b₁ + (2 : ℕ) • b₂) + y - s.sum) →
      (∃ x ∈ X₁, Cost2 E₀ S.P₁ (r1 r₀) (y - x)) ∨
      (∃ a ∈ s, Cost2 E₀ S.P₁ (r1 r₀) (y - a)) ∨
      (∃ w ≤ s, w.card + 2 ≤ 6 ∧ Cost2 E₀ S.P₁ (r1 r₀) (((3 :
        ℕ) • b₁ + (2 : ℕ) • b₂) - w.sum)))
    (hav₂ : ∀ x ∈ X_c2, ¬ Cost2 E₀ S.P₂ (r2 r₀) ((2 : ℕ) • b₂ - x))
    (hav₃ : ∀ x ∈ X₁, ¬ Cost2 E₀ S.P₁ (r1 r₀) (v₃ - x))
    {s : Multiset G} (hsc : s.card = 6) (hsV : ∀ a ∈ s, a ∈ V)
    (hrel : Cost2 E₀ P r₀ ((3 : ℕ) • b₁ + (2 : ℕ) • b₂ + v₃ - s.sum)) :
    ∃ a₃ ∈ V,
      s = b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ b₂ ::ₘ a₃ ::ₘ 0 ∧
      Cost2 E₀ S.P₃ (r3 r₀) (v₃ - a₃) := by
  have hm := r_chain_mono r₀
  have hsub13 : S.P₁ ⊆ S.P₃ := S.hsub12.trans S.hsub23
  -- any `w` with `w.card ≤ 2`, `w ⊆ V`, and `2 b₂ - w.sum ∈ Cost2 E₀ P₂ (r2
  -- r₀)` must be `{b₂, b₂}`.
  have h2b2_eq : ∀ w : Multiset G, w.card ≤ 2 → (∀ x ∈ w, x ∈ V) →
      Cost2 E₀ S.P₂ (r2 r₀) ((2 : ℕ) • b₂ - w.sum) → w = b₂ ::ₘ b₂ ::ₘ 0 := by
    intro w hwc hwV hwe
    let w3 : Multiset G := b₂ ::ₘ padZero 2 w
    have hw3c : w3.card = 3 := by simp [w3, card_padZero hwc]
    have hw3V : ∀ x ∈ w3, x ∈ V := fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hb₂V
      · exact mem_padZero_V h0V hwV x hx
    have hw3e : Cost2 E₀ S.P₃ (2 * r3 r₀) ((3 : ℕ) • b₂ - w3.sum) := by
      have hsum : (3 : ℕ) • b₂ - w3.sum = (2 : ℕ) • b₂ - w.sum := by
        simp only [w3, Multiset.sum_cons, sum_padZero]
        rw [show (3 : ℕ) • b₂ = b₂ + (2 : ℕ) • b₂ by rw [succ_nsmul, add_comm]]
        abel
      rw [hsum]
      exact hwe.up h0E S.hsub23 (by omega)
    have h3eq := multiset_card3_eq_of_hasNo3Tuple hB4₂ hw3c hw3V hw3e
    have hpad_eq : padZero 2 w = b₂ ::ₘ b₂ ::ₘ 0 := (Multiset.cons_inj_right b₂).mp h3eq
    by_cases hlt : w.card < 2
    · exfalso
      have h0in : (0 : G) ∈ padZero 2 w := zero_mem_padZero hlt
      rw [hpad_eq] at h0in
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h0in
      rcases h0in with h | h <;> exact hb₂0 h.symm
    · have hcardw_eq : w.card = 2 := by omega
      simpa [padZero, hcardw_eq] using hpad_eq
  -- any 5-multiset `s₅` in `V` with `3 b₁ + 2 b₂ ≈ s₅.sum` must be `{b₁,
  -- b₁, b₁, b₂, b₂}`.
  have hs5_eq : ∀ s₅ : Multiset G, s₅.card = 5 → (∀ a ∈ s₅, a ∈ V) →
      Cost2 E₀ S.P₁ (r1In r₀) ((3 : ℕ) • b₁ + (2 : ℕ) • b₂ - s₅.sum) →
      s₅ = b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ b₂ ::ₘ 0 := by
    intro s₅ hc₅ hV₅ he₅
    rcases hXc2_use b₂ hb₂V s₅ hc₅ hV₅ he₅ with ⟨x, hx,
      hxc⟩ | ⟨w, hw, hwc, hwe⟩ | ⟨w, hw, hwc, hwe⟩
    · exact (hav₂ x hx hxc).elim
    · have hw_eq : w = b₂ ::ₘ b₂ ::ₘ 0 :=
        h2b2_eq w hwc (fun z hz => hV₅ z (Multiset.mem_of_le hw hz)) hwe
      let s₃ := s₅ - w
      have hs₃_add : w + s₃ = s₅ := add_tsub_cancel_of_le hw
      have hs₃c : s₃.card = 3 := by
        have := congrArg Multiset.card hs₃_add
        rw [Multiset.card_add, hw_eq] at this
        simp at this; omega
      have hs₃V : ∀ z ∈ s₃, z ∈ V := fun z hz =>
        hV₅ z (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz)
      have hs₃e : Cost2 E₀ S.P₃ (2 * r3 r₀) ((3 : ℕ) • b₁ - s₃.sum) := by
        have hminus_left := (he₅.up h0E S.hsub12 le_rfl).minus hsymE hwe
        have hsum : w.sum + s₃.sum = s₅.sum := by rw [← Multiset.sum_add, hs₃_add]
        rw [show (3 : ℕ) • b₁ + (2 : ℕ) • b₂ - s₅.sum - ((2 : ℕ) • b₂ - w.sum) =
            (3 : ℕ) • b₁ - s₃.sum by rw [← hsum]; abel] at hminus_left
        exact hminus_left.up h0E S.hsub23 (by omega)
      have hs₃_eq := multiset_card3_eq_of_hasNo3Tuple hB4₁ hs₃c hs₃V hs₃e
      rw [← hs₃_add, hw_eq, hs₃_eq, add_comm]
      simp only [Multiset.cons_add, Multiset.zero_add]
    · exfalso
      let w₃ := padZero 3 w
      exact hasNo3Tuple_forbid_zero hB4₁ hb₁0 (card_padZero (by omega))
        (mem_padZero_V h0V fun z hz => hV₅ z (Multiset.mem_of_le hw hz))
        (zero_mem_padZero (by omega))
        (by rw [sum_padZero]; exact hwe.up h0E S.hsub23 (by omega))
  -- Peel `v₃` at Level 1.
  rcases hX₁_use v₃ hv₃V s hsc hsV hrel with ⟨x, hx, hxc⟩ | ⟨a₃,
    ha₃, ha₃c⟩ | ⟨w, hw, hwc, hwc_e⟩
  · exact (hav₃ x hx hxc).elim
  · let s₅ := s.erase a₃
    have hs₅c : s₅.card = 5 := by rw [Multiset.card_erase_of_mem ha₃, hsc]; rfl
    have hs₅V : ∀ a ∈ s₅, a ∈ V := fun a ha => hsV a (Multiset.mem_of_mem_erase ha)
    have hs₅e : Cost2 E₀ S.P₁ (r1In r₀) ((3 : ℕ) • b₁ + (2 :
      ℕ) • b₂ - s₅.sum) := by
      have hminus_left := (hrel.up h0E S.hsub01 le_rfl).minus hsymE ha₃c
      have hsum : a₃ + s₅.sum = s.sum := by
        rw [← Multiset.sum_cons, Multiset.cons_erase ha₃]
      rw [show (3 : ℕ) • b₁ + (2 : ℕ) • b₂ + v₃ - s.sum - (v₃ - a₃) =
          (3 : ℕ) • b₁ + (2 : ℕ) • b₂ - s₅.sum by rw [← hsum]; abel] at hminus_left
      rw [← r1In_eq] at hminus_left
      exact hminus_left
    have hfifth := hs5_eq s₅ hs₅c hs₅V hs₅e
    have hs_eq : s = b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ b₂ ::ₘ a₃ ::ₘ 0 := by
      have e1 : a₃ ::ₘ s₅ = s := Multiset.cons_erase ha₃
      rw [← e1, hfifth]
      rw [Multiset.cons_swap a₃ b₁, Multiset.cons_swap a₃ b₁, Multiset.cons_swap a₃ b₁,
        Multiset.cons_swap a₃ b₂, Multiset.cons_swap a₃ b₂]
    exact ⟨a₃, hsV a₃ ha₃, hs_eq, ha₃c.up h0E hsub13 (by omega)⟩
  · exfalso
    let w₅ := padZero 5 w
    have hcard := hs5_eq w₅ (card_padZero (by omega))
      (mem_padZero_V h0V fun z hz => hsV z (Multiset.mem_of_le hw hz))
      (by rw [sum_padZero]; exact hwc_e.up h0E Subset.rfl hm.2.1)
    have h0in : (0 : G) ∈ w₅ := zero_mem_padZero (by omega)
    rw [hcard] at h0in
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h0in
    rcases h0in with h | h | h | h | h
    · exact hb₁0 h.symm
    · exact hb₁0 h.symm
    · exact hb₁0 h.symm
    · exact hb₂0 h.symm
    · exact hb₂0 h.symm

/-! ### Combinatorial matching helper for 3 pairs + Local Radix Dichotomy -/

/-- If three pairs `(c₁, d₁), (c₂, d₂), (c₃, d₃)` have multiset union `{y,
  y, y, a₁, a₂, a₃}`,
then EITHER some pair equals `{y, y}`, OR the three pairs match `{a₁, a₂,
  a₃}` with `y` in some
order (i.e., there is a permutation `σ : Equiv.Perm (Fin 3)` such that pair `r` is `{y, a_{σ
r}}`). -/
lemma three_pairs_loop_or_match {α : Type*}
    {y a₁ a₂ a₃ : α} {p : Fin 3 → α × α}
    (hun : (p 0).1 ::ₘ (p 0).2 ::ₘ (p 1).1 ::ₘ (p 1).2 ::ₘ (p 2).1 ::ₘ (p 2).2 ::ₘ 0 =
      y ::ₘ y ::ₘ y ::ₘ a₁ ::ₘ a₂ ::ₘ a₃ ::ₘ 0) :
    (∃ i : Fin 3, (p i).1 = y ∧ (p i).2 = y) ∨
    (∃ q : Fin 3 → α,
      (∀ i : Fin 3, ((p i).1 = y ∧ (p i).2 = q i) ∨ ((p i).1 = q i ∧ (p i).2 = y)) ∧
      (q 0 ::ₘ q 1 ::ₘ q 2 ::ₘ 0 = a₁ ::ₘ a₂ ::ₘ a₃ ::ₘ 0)) := by
  classical
  by_cases hloop : ∃ i : Fin 3, (p i).1 = y ∧ (p i).2 = y
  · exact .inl hloop
  right
  push Not at hloop
  have hsplit : (p 0).1 ::ₘ (p 0).2 ::ₘ (p 1).1 ::ₘ (p 1).2 ::ₘ
    (p 2).1 ::ₘ (p 2).2 ::ₘ 0 =
      ((p 0).1 ::ₘ (p 0).2 ::ₘ 0) + ((p 1).1 ::ₘ (p 1).2 ::ₘ 0) +
        ((p 2).1 ::ₘ (p 2).2 ::ₘ 0) := by
    simp only [Multiset.cons_add, Multiset.zero_add]
  have hcnt_le (i : Fin 3) : (((p i).1 ::ₘ (p i).2 ::ₘ 0 : Multiset α).count y) ≤ 1 := by
    by_cases hp_eq : (p i).1 = y
    · have hp_ne : (p i).2 ≠ y := hloop i hp_eq
      simp [hp_eq, Ne.symm hp_ne]
    · by_cases hp_ne : (p i).2 = y
      · simp [Ne.symm hp_eq, hp_ne]
      · simp [Ne.symm hp_eq, Ne.symm hp_ne]
  have hcnt_sum :
      (((p 0).1 ::ₘ (p 0).2 ::ₘ 0 : Multiset α).count y) +
      (((p 1).1 ::ₘ (p 1).2 ::ₘ 0 : Multiset α).count y) +
      (((p 2).1 ::ₘ (p 2).2 ::ₘ 0 : Multiset α).count y) ≥ 3 := by
    have h := congrArg (Multiset.count y) (hsplit.symm.trans hun)
    simp only [Multiset.count_add, Multiset.count_cons_self] at h
    omega
  have hhas_y (i : Fin 3) : (p i).1 = y ∨ (p i).2 = y := by
    have hci : 1 ≤ (((p i).1 ::ₘ (p i).2 ::ₘ 0 : Multiset α).count y) := by
      have hcntSpec := hcnt_le 0; have hp_eq := hcnt_le 1; have hp_ne := hcnt_le 2
      fin_cases i
      · change 1 ≤ (((p 0).1 ::ₘ (p 0).2 ::ₘ 0 : Multiset α).count y); omega
      · change 1 ≤ (((p 1).1 ::ₘ (p 1).2 ::ₘ 0 : Multiset α).count y); omega
      · change 1 ≤ (((p 2).1 ::ₘ (p 2).2 ::ₘ 0 : Multiset α).count y); omega
    by_contra hno
    push Not at hno
    simp [Ne.symm hno.1, Ne.symm hno.2] at hci
  let q (i : Fin 3) : α := if (p i).1 = y then (p i).2 else (p i).1
  have hpair_eq (i : Fin 3) : (p i).1 ::ₘ (p i).2 ::ₘ 0 = y ::ₘ q i ::ₘ 0 := by
    rcases hhas_y i with hp_eq | hp_ne
    · simp [q, hp_eq]
    · by_cases hp_eq : (p i).1 = y
      · exact (hloop i hp_eq hp_ne).elim
      · calc (p i).1 ::ₘ (p i).2 ::ₘ 0 = (p i).2 ::ₘ (p i).1 ::ₘ 0 :=
          Multiset.cons_swap _ _ _
          _ = y ::ₘ q i ::ₘ 0 := by simp [q, hp_eq, hp_ne]
  refine ⟨q, fun i => ?_, ?_⟩
  · rcases hhas_y i with hp_eq | hp_ne
    · left; simp [q, hp_eq]
    · by_cases hp_eq : (p i).1 = y
      · exact (hloop i hp_eq hp_ne).elim
      · right; simp [q, hp_eq, hp_ne]
  · have hrew : (p 0).1 ::ₘ (p 0).2 ::ₘ (p 1).1 ::ₘ (p 1).2 ::ₘ
      (p 2).1 ::ₘ (p 2).2 ::ₘ 0 =
        y ::ₘ y ::ₘ y ::ₘ q 0 ::ₘ q 1 ::ₘ q 2 ::ₘ 0 := by
      rw [hsplit, hpair_eq 0, hpair_eq 1, hpair_eq 2]
      simp only [Multiset.cons_add, Multiset.zero_add]
      rw [Multiset.cons_swap (q 0) y, Multiset.cons_swap (q 1) y,
        Multiset.cons_swap (q 0) y]
    rw [hrew] at hun
    exact (Multiset.cons_inj_right y).mp ((Multiset.cons_inj_right y).mp
      ((Multiset.cons_inj_right y).mp hun))

/-- If six slots `(p₁.1, p₁.2, p₂.1, p₂.2, p₃.1, p₃.2)` form the multiset `{a,
  y, y, y, y, y}`,
then one pair is `{a, y}` (in either order) and the other two pairs are `{y, y}`. -/
private lemma three_pairs_five_y {α : Type*} {y a : α} {p₁ p₂ p₃ : α × α}
    (hs : p₁.1 ::ₘ p₁.2 ::ₘ p₂.1 ::ₘ p₂.2 ::ₘ p₃.1 ::ₘ p₃.2 ::ₘ 0 =
      a ::ₘ y ::ₘ y ::ₘ y ::ₘ y ::ₘ y ::ₘ 0) :
    ((p₁.1 = a ∧ p₁.2 = y ∨ p₁.1 = y ∧ p₁.2 = a) ∧ (p₂.1 = y ∧ p₂.2 = y) ∧
      (p₃.1 = y ∧ p₃.2 = y)) ∨
    ((p₂.1 = a ∧ p₂.2 = y ∨ p₂.1 = y ∧ p₂.2 = a) ∧ (p₁.1 = y ∧ p₁.2 = y) ∧
      (p₃.1 = y ∧ p₃.2 = y)) ∨
    ((p₃.1 = a ∧ p₃.2 = y ∨ p₃.1 = y ∧ p₃.2 = a) ∧ (p₁.1 = y ∧ p₁.2 = y) ∧
      (p₂.1 = y ∧ p₂.2 = y)) := by
  have hall5 : ∀ u₁ u₂ u₃ u₄ u₅ : α,
      u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ u₄ ::ₘ u₅ ::ₘ 0 =
        y ::ₘ y ::ₘ y ::ₘ y ::ₘ y ::ₘ 0 →
      u₁ = y ∧ u₂ = y ∧ u₃ = y ∧ u₄ = y ∧ u₅ = y := by
    intro u₁ u₂ u₃ u₄ u₅ h
    have hm : ∀ z ∈ (u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ u₄ ::ₘ u₅ ::ₘ 0 : Multiset α),
      z = y := by
      intro z hz; rw [h] at hz
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact ⟨hm _ (by simp), hm _ (by simp), hm _ (by simp), hm _ (by simp), hm _ (by simp)⟩
  have ha_mem : a ∈ (p₁.1 ::ₘ p₁.2 ::ₘ p₂.1 ::ₘ p₂.2 ::ₘ
    p₃.1 ::ₘ p₃.2 ::ₘ 0 : Multiset α) := by
    rw [hs]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha_mem
  rcases ha_mem with h | h | h | h | h | h
  · rw [← h] at hs
    have ⟨e2, e3, e4, e5, e6⟩ := hall5 _ _ _ _ _ ((Multiset.cons_inj_right _).mp hs)
    exact .inl ⟨.inl ⟨h.symm, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩⟩
  · rw [← h, Multiset.cons_swap p₁.1 a] at hs
    have ⟨e1, e3, e4, e5, e6⟩ := hall5 _ _ _ _ _ ((Multiset.cons_inj_right _).mp hs)
    exact .inl ⟨.inr ⟨e1, h.symm⟩, ⟨e3, e4⟩, ⟨e5, e6⟩⟩
  · rw [← h, Multiset.cons_swap p₁.2 a, Multiset.cons_swap p₁.1 a] at hs
    have ⟨e1, e2, e4, e5, e6⟩ := hall5 _ _ _ _ _ ((Multiset.cons_inj_right _).mp hs)
    exact .inr (.inl ⟨.inl ⟨h.symm, e4⟩, ⟨e1, e2⟩, ⟨e5, e6⟩⟩)
  · rw [← h, Multiset.cons_swap p₂.1 a, Multiset.cons_swap p₁.2 a,
      Multiset.cons_swap p₁.1 a] at hs
    have ⟨e1, e2, e3, e5, e6⟩ := hall5 _ _ _ _ _ ((Multiset.cons_inj_right _).mp hs)
    exact .inr (.inl ⟨.inr ⟨e3, h.symm⟩, ⟨e1, e2⟩, ⟨e5, e6⟩⟩)
  · rw [← h, Multiset.cons_swap p₂.2 a, Multiset.cons_swap p₂.1 a,
      Multiset.cons_swap p₁.2 a, Multiset.cons_swap p₁.1 a] at hs
    have ⟨e1, e2, e3, e4, e6⟩ := hall5 _ _ _ _ _ ((Multiset.cons_inj_right _).mp hs)
    exact .inr (.inr ⟨.inl ⟨h.symm, e6⟩, ⟨e1, e2⟩, ⟨e3, e4⟩⟩)
  · rw [← h, Multiset.cons_swap p₃.1 a, Multiset.cons_swap p₂.2 a,
      Multiset.cons_swap p₂.1 a, Multiset.cons_swap p₁.2 a,
      Multiset.cons_swap p₁.1 a] at hs
    have ⟨e1, e2, e3, e4, e5⟩ := hall5 _ _ _ _ _ ((Multiset.cons_inj_right _).mp hs)
    exact .inr (.inr ⟨.inr ⟨e5, h.symm⟩, ⟨e1, e2⟩, ⟨e3, e4⟩⟩)

/-- `local_radix_dichotomy`.
Let `y ∈ Y'` (`y ≠ 0`, `0 ∈ V`) have a set `partners` of size `> 3 * (2 * m + 1) ^ 6 + 4`
whose
stabilized cluster representatives `ṽ : ↥partners → G` (`ṽ b ∈ V`) are pairwise
separated at
`2 * r3 r₀` and satisfy stabilized cluster exits `ã : ↥partners → G` (`ã b ∈ A ∩ (y
+ ṽ
b + E)`),
together with simultaneous triple exits on `{Ũ_{y, b} : b ∈ partners}` and on `{U_{y, y}} ∪
{Ũ_{y, b}}`
whenever `(A ∩ (y + y + E)).Nonempty`.
Then EITHER `¬ HasNo3Tuple V E₀ S.P₃ (2 * r3 r₀) y` (so `y` has a changed 3-tuple in `V`),
OR BOTH:
1. `(A ∩ (E.image fun e => y + y + e)).Nonempty` (occupied loop `2 y`), AND
2. `∃ u₁ ∈ V, ∃ u₂ ∈ V, ∃ u₃ ∈ V, ∃ u₄ ∈ V, ∃ u₅ ∈ V, ¬ (u₁ = y
∧ u₂ = y ∧ u₃ = y ∧ u₄ = y ∧ u₅ = y) ∧ Cost2 E₀ S.P₃ (2 * r3 r₀) ((5 :
ℕ) • y - (u₁ + u₂ + u₃ + u₄ + u₅))` (changed 5-tuple!). -/
theorem local_radix_dichotomy {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A V E₀ P : Finset G} {r_E r₀ m : ℕ}
    (S : NestedMatchings V E₀ P r₀ m)
    (h0E : (0 : G) ∈ E₀) (hsymE : ∀ x ∈ E₀, -x ∈ E₀) (h0V : (0 : G) ∈ V)
    (h6rE : 6 * r_E ≤ r₀)
    (hcov : A ⊆ (V + V) + (r_E • E₀ + signedBall r_E P))
    {y : G} (hyV : y ∈ V) (hy0 : y ≠ 0)
    (Z : Finset G) (hZ_big : 3 * (2 * m + 1) ^ 6 + 4 < Z.card)
    (vtilde : G → G) (hv_mem : ∀ b ∈ Z, vtilde b ∈ V)
    (hv_sep : ∀ b₁ ∈ Z, ∀ b₂ ∈ Z, b₁ ≠ b₂ →
      ¬ Cost2 E₀ S.P₃ (2 * r3 r₀) (vtilde b₁ - vtilde b₂))
    (atilde : G → G) (ha_mem : ∀ b ∈ Z, atilde b ∈ A ∧
      atilde b - (y + vtilde b) ∈ r_E • E₀ + signedBall r_E P)
    -- Cluster stabilization: any `a ∈ V` within `r3 r₀` of `vtilde b` lands in `Ũ_{y, b}`
    -- (represented abstractly as `Cluster b`).
    (Cluster : G → Finset G)
    (hCl_stab : ∀ b ∈ Z, ∀ a ∈ V, Cost2 E₀ S.P₃ (r3 r₀) (vtilde b - a) →
      ∀ x ∈ A, x - (y + a) ∈ r_E • E₀ + signedBall r_E P → x ∈ Cluster b)
    (hexit3 : ∀ b₁ ∈ Z, ∀ b₂ ∈ Z, ∀ b₃ ∈ Z,
      ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A,
        x₁ + x₂ + x₃ = atilde b₁ + atilde b₂ + atilde b₃ ∧
        ¬ (∃ (σ : Equiv.Perm (Fin 3)),
          let xs : Fin 3 → G := ![x₁, x₂, x₃]
          let bs : Fin 3 → G := ![b₁, b₂, b₃]
          ∀ i : Fin 3, xs i ∈ Cluster (bs (σ i))))
    (hexit_loop : ∀ a2y ∈ A, a2y - (y + y) ∈ r_E • E₀ + signedBall r_E P →
      ∃ a_loop ∈ A, a_loop - (y + y) ∈ r_E • E₀ + signedBall r_E P ∧
      ∀ b ∈ Z, ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A,
        x₁ + x₂ + x₃ = a_loop + a_loop + atilde b ∧
        ¬ (∃ i : Fin 3,
          let xs : Fin 3 → G := ![x₁, x₂, x₃]
          xs i ∈ Cluster b ∧ ∀ j : Fin 3, j ≠ i →
            xs j - (y + y) ∈ r_E • E₀ + signedBall r_E P)) :
    ¬ HasNo3Tuple V E₀ S.P₃ (2 * r3 r₀) y ∨
    ((A ∩ ((r_E • E₀ + signedBall r_E P).image fun e => y + y + e)).Nonempty ∧
      ∃ u₁ ∈ V, ∃ u₂ ∈ V, ∃ u₃ ∈ V, ∃ u₄ ∈ V, ∃ u₅ ∈ V,
        ¬ (u₁ = y ∧ u₂ = y ∧ u₃ = y ∧ u₄ = y ∧ u₅ = y) ∧
        Cost2 E₀ S.P₃ (2 * r3 r₀) ((5 : ℕ) • y - (u₁ + u₂ +
          u₃ + u₄ + u₅))) := by
  classical
  by_cases hB4 : HasNo3Tuple V E₀ S.P₃ (2 * r3 r₀) y
  swap
  · exact .inl hB4
  right
  let E := r_E • E₀ + signedBall r_E P
  have hm := r_chain_mono r₀
  have hsub13 : S.P₁ ⊆ S.P₃ := S.hsub12.trans S.hsub23
  -- any finite set `X` catches at most `X.card` elements of `Z` at radius `r3 r₀`.
  have hcatch_le (X : Finset G) :
      (Z.filter fun b => ∃ x ∈ X, Cost2 E₀ S.P₃ (r3 r₀) (vtilde b -
        x)).card ≤ X.card := by
    let nearby := Z.filter fun b => ∃ x ∈ X, Cost2 E₀ S.P₃ (r3 r₀) (vtilde b - x)
    have hex (b : G) : ∃ x : G, b ∈ nearby → x ∈ X ∧
      Cost2 E₀ S.P₃ (r3 r₀) (vtilde b - x) := by
      by_cases hb : b ∈ nearby
      · obtain ⟨x, hxX, hc⟩ := (mem_filter.mp hb).2; exact ⟨x, fun _ => ⟨hxX, hc⟩⟩
      · exact ⟨0, fun h => (hb h).elim⟩
    choose f hf using hex
    have hinj : Set.InjOn f (↑nearby : Set G) := by
      intro b₁ hb₁ b₂ hb₂ he
      rw [mem_coe] at hb₁ hb₂
      by_contra hne
      have hleft := (hf b₁ hb₁).2
      have hright := (hf b₂ hb₂).2
      rw [← he] at hright
      have hdiff : Cost2 E₀ S.P₃ (2 * r3 r₀) (vtilde b₁ - vtilde b₂) := by
        have h := hleft.minus hsymE hright
        rw [show r3 r₀ + r3 r₀ = 2 * r3 r₀ by omega,
          show (vtilde b₁ - f b₁) - (vtilde b₂ - f b₁) = vtilde b₁ -
            vtilde b₂ by abel] at h
        exact h
      exact hv_sep b₁ (mem_filter.mp hb₁).1 b₂ (mem_filter.mp hb₂).1 hne hdiff
    calc nearby.card = (nearby.image f).card := (card_image_of_injOn hinj).symm
      _ ≤ X.card := card_le_card (image_subset_iff.mpr fun b hb => (hf b hb).1)
  -- `3 • y`, `3 • y + v`, `3 • y + v₁ + v₂`, `5 • y` all lie in `5 • V`.
  have h5V_mem (u₁ u₂ u₃ u₄ u₅ : G) (hleft : u₁ ∈ V) (hright :
    u₂ ∈ V) (hV_mem'' : u₃ ∈ V) (hV_mem' : u₄ ∈ V)
      (hV_mem : u₅ ∈ V) : u₁ + u₂ + u₃ + u₄ + u₅ ∈ (5 : ℕ) • V := by
    have := multiset_sum_mem_nsmul (A := V) (h := 5) (v :=
      u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ u₄ ::ₘ u₅ ::ₘ 0)
      (by simp) (fun x hx => by
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    simpa [add_assoc] using this
  have h3y_5V : (3 : ℕ) • y ∈ (5 : ℕ) • V := by
    have h := h5V_mem y y y 0 0 hyV hyV hyV h0V h0V
    simpa [show (3 : ℕ) • y = y + y + y by rw [succ_nsmul, two_nsmul]] using h
  have h5y_5V : (5 : ℕ) • y ∈ (5 : ℕ) • V := by
    have h := h5V_mem y y y y y hyV hyV hyV hyV hyV
    simpa [show (5 : ℕ) • y = y + y + y + y + y by
      rw [show (5 : ℕ) = 4 + 1 from rfl, succ_nsmul, show (4 : ℕ) = 3 + 1 from rfl, succ_nsmul,
        show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]] using h
  -- Exclude at most 1 element of `Z` with `Cost2 E₀ S.P₃ (r3 r₀) (vtilde b)`.
  let Z_zero := Z.filter fun b => ∃ x ∈ ({0} : Finset G),
    Cost2 E₀ S.P₃ (r3 r₀) (vtilde b - x)
  have hZz_le : Z_zero.card ≤ 1 := (hcatch_le {0}).trans (by simp)
  -- pick `(b₁, b₂, b₃) ∈ Z^3` sequentially avoiding `Z_zero` and the three exceptional
  -- sets.
  obtain ⟨X₃, hX₃c, hX₃u⟩ := S.hM3 ((3 : ℕ) • y) h3y_5V 4 (by decide)
  rw [← r3_eq] at hX₃u
  let Bad₁ := Z_zero ∪ Z.filter fun b => ∃ x ∈ X₃,
    Cost2 E₀ S.P₃ (r3 r₀) (vtilde b - x)
  have hBad₁_le : Bad₁.card ≤ 1 + (2 * m + 1) ^ 4 :=
    (card_union_le _ _).trans (Nat.add_le_add hZz_le ((hcatch_le X₃).trans hX₃c))
  have hpow4_le : (2 * m + 1) ^ 4 ≤ (2 * m + 1) ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have hex_b₁ : (Z \ Bad₁).Nonempty := card_pos.mp (by
    have := card_sdiff_add_card_inter Z Bad₁
    have hi : (Z ∩ Bad₁).card ≤ Bad₁.card := card_le_card inter_subset_right
    omega)
  obtain ⟨b₁, hb₁_sd⟩ := hex_b₁
  have hb₁Z : b₁ ∈ Z := (mem_sdiff.mp hb₁_sd).1
  have hb₁_not : b₁ ∉ Bad₁ := (mem_sdiff.mp hb₁_sd).2
  have h3yv1_5V : (3 : ℕ) • y + vtilde b₁ ∈ (5 : ℕ) • V := by
    have h := h5V_mem y y y (vtilde b₁) 0 hyV hyV hyV (hv_mem b₁ hb₁Z) h0V
    simpa [show (3 : ℕ) • y = y + y + y by rw [succ_nsmul, two_nsmul]] using h
  obtain ⟨X₂, hX₂c, hX₂u⟩ := S.hM2 ((3 : ℕ) • y + vtilde b₁) h3yv1_5V 5 (by decide)
  rw [← r2_eq] at hX₂u
  let Bad₂ := Z_zero ∪ Z.filter fun b => ∃ x ∈ X₂,
    Cost2 E₀ S.P₃ (r3 r₀) (vtilde b - x)
  have hBad₂_le : Bad₂.card ≤ 1 + (2 * m + 1) ^ 5 :=
    (card_union_le _ _).trans (Nat.add_le_add hZz_le ((hcatch_le X₂).trans hX₂c))
  have hpow5_le : (2 * m + 1) ^ 5 ≤ (2 * m + 1) ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have hex_b₂ : (Z \ Bad₂).Nonempty := card_pos.mp (by
    have := card_sdiff_add_card_inter Z Bad₂
    have hi : (Z ∩ Bad₂).card ≤ Bad₂.card := card_le_card inter_subset_right
    omega)
  obtain ⟨b₂, hb₂_sd⟩ := hex_b₂
  have hb₂Z : b₂ ∈ Z := (mem_sdiff.mp hb₂_sd).1
  have hb₂_not : b₂ ∉ Bad₂ := (mem_sdiff.mp hb₂_sd).2
  have h3yv12_5V : (3 : ℕ) • y + vtilde b₁ + vtilde b₂ ∈ (5 : ℕ) • V := by
    have h := h5V_mem y y y (vtilde b₁) (vtilde b₂) hyV hyV hyV
      (hv_mem b₁ hb₁Z) (hv_mem b₂ hb₂Z)
    simpa [show (3 : ℕ) • y = y + y + y by rw [succ_nsmul, two_nsmul]] using h
  obtain ⟨X₁, hX₁c, hX₁u⟩ := S.hM1 ((3 : ℕ) • y + vtilde b₁ +
    vtilde b₂) h3yv12_5V 6 (by decide)
  rw [← r1_eq] at hX₁u
  let Bad₃ := Z.filter fun b => ∃ x ∈ X₁, Cost2 E₀ S.P₃ (r3 r₀) (vtilde b - x)
  have hBad₃_le : Bad₃.card ≤ (2 * m + 1) ^ 6 := (hcatch_le X₁).trans hX₁c
  have hex_b₃ : (Z \ Bad₃).Nonempty := card_pos.mp (by
    have := card_sdiff_add_card_inter Z Bad₃
    have hi : (Z ∩ Bad₃).card ≤ Bad₃.card := card_le_card inter_subset_right
    omega)
  obtain ⟨b₃, hb₃_sd⟩ := hex_b₃
  have hb₃Z : b₃ ∈ Z := (mem_sdiff.mp hb₃_sd).1
  have hb₃_not : b₃ ∉ Bad₃ := (mem_sdiff.mp hb₃_sd).2
  -- Extract the occupied loop `2 y` from `hexit3 b₁ b₂ b₃` + `triple_peel_from_B4`.
  have hloop_ex : (A ∩ (E.image fun e => y + y + e)).Nonempty := by
    obtain ⟨x₁, hx₁A, x₂, hx₂A, x₃, hx₃A, hsum_x, hno_match⟩ :=
      hexit3 b₁ hb₁Z b₂ hb₂Z b₃ hb₃Z
    have hdec (x : G) (hx : x ∈ A) : ∃ p : G × G, p.1 ∈ V ∧
      p.2 ∈ V ∧ x - (p.1 + p.2) ∈ E := by
      obtain ⟨u, hu, e, he, hx_eq⟩ := mem_add.mp (hcov hx)
      obtain ⟨c, hcV, d, hdV, rfl⟩ := mem_add.mp hu
      exact ⟨(c, d), hcV, hdV, by rw [← hx_eq,
        show c + d + e - (c + d) = e by abel]; exact he⟩
    obtain ⟨p₁, hp₁1, hp₁2, he₁⟩ := hdec x₁ hx₁A
    obtain ⟨p₂, hp₂1, hp₂2, he₂⟩ := hdec x₂ hx₂A
    obtain ⟨p₃, hp₃1, hp₃2, he₃⟩ := hdec x₃ hx₃A
    let s : Multiset G :=
      p₁.1 ::ₘ p₁.2 ::ₘ p₂.1 ::ₘ p₂.2 ::ₘ p₃.1 ::ₘ p₃.2 ::ₘ 0
    have hrel : Cost2 E₀ P r₀ ((3 : ℕ) • y + vtilde b₁ +
      vtilde b₂ + vtilde b₃ - s.sum) := by
      have ha1 : Cost2 E₀ P r_E (atilde b₁ - (y + vtilde b₁)) := (ha_mem b₁ hb₁Z).2
      have ha2 : Cost2 E₀ P r_E (atilde b₂ - (y + vtilde b₂)) := (ha_mem b₂ hb₂Z).2
      have ha3 : Cost2 E₀ P r_E (atilde b₃ - (y + vtilde b₃)) := (ha_mem b₃ hb₃Z).2
      have he₁' : Cost2 E₀ P r_E (x₁ - (p₁.1 + p₁.2)) := he₁
      have he₂' : Cost2 E₀ P r_E (x₂ - (p₂.1 + p₂.2)) := he₂
      have he₃' : Cost2 E₀ P r_E (x₃ - (p₃.1 + p₃.2)) := he₃
      have hdiff : Cost2 E₀ P (6 * r_E)
          ((x₁ - (p₁.1 + p₁.2)) + (x₂ - (p₂.1 + p₂.2)) + (x₃ - (p₃.1 + p₃.2)) -
            ((atilde b₁ - (y + vtilde b₁)) + (atilde b₂ - (y + vtilde b₂)) +
              (atilde b₃ - (y + vtilde b₃)))) := by
        have hpos : Cost2 E₀ P (3 * r_E)
            ((x₁ - (p₁.1 + p₁.2)) + (x₂ - (p₂.1 + p₂.2)) +
              (x₃ - (p₃.1 + p₃.2))) := by
          have := (he₁'.plus he₂').plus he₃'
          rwa [show r_E + r_E + r_E = 3 * r_E by omega] at this
        have hneg : Cost2 E₀ P (3 * r_E)
            ((atilde b₁ - (y + vtilde b₁)) + (atilde b₂ - (y + vtilde b₂)) +
              (atilde b₃ - (y + vtilde b₃))) := by
          have := (ha1.plus ha2).plus ha3
          rwa [show r_E + r_E + r_E = 3 * r_E by omega] at this
        have := hpos.minus hsymE hneg
        rwa [show 3 * r_E + 3 * r_E = 6 * r_E by omega] at this
      have hid : (x₁ - (p₁.1 + p₁.2)) + (x₂ - (p₂.1 + p₂.2)) +
        (x₃ - (p₃.1 + p₃.2)) -
          ((atilde b₁ - (y + vtilde b₁)) + (atilde b₂ - (y + vtilde b₂)) +
            (atilde b₃ - (y + vtilde b₃))) =
          (3 : ℕ) • y + vtilde b₁ + vtilde b₂ + vtilde b₃ - s.sum := by
        have hx₁_eq : x₁ + x₂ + x₃ - (atilde b₁ + atilde b₂ + atilde b₃) = 0 :=
          sub_eq_zero.mpr hsum_x
        calc
          (x₁ - (p₁.1 + p₁.2)) + (x₂ - (p₂.1 + p₂.2)) + (x₃ - (p₃.1 + p₃.2)) -
              ((atilde b₁ - (y + vtilde b₁)) + (atilde b₂ - (y + vtilde b₂)) +
                (atilde b₃ - (y + vtilde b₃)))
              = (x₁ + x₂ + x₃ - (atilde b₁ + atilde b₂ + atilde b₃)) +
                ((3 : ℕ) • y + vtilde b₁ + vtilde b₂ + vtilde b₃ - s.sum) := by
            simp only [s, Multiset.sum_cons, Multiset.sum_zero, add_zero]
            rw [show (3 : ℕ) • y = y + y + y by rw [succ_nsmul, two_nsmul]]
            abel
          _ = (3 : ℕ) • y + vtilde b₁ + vtilde b₂ + vtilde b₃ - s.sum := by
            rw [hx₁_eq, zero_add]
      rw [hid] at hdiff
      exact hdiff.up h0E Subset.rfl h6rE
    have hv1_nz : ¬ Cost2 E₀ S.P₃ (r3 r₀) (vtilde b₁) := fun h =>
      hb₁_not (mem_union_left _ (mem_filter.mpr ⟨hb₁Z, 0,
        mem_singleton_self 0, by simpa using h⟩))
    have hv2_nz : ¬ Cost2 E₀ S.P₃ (r3 r₀) (vtilde b₂) := fun h =>
      hb₂_not (mem_union_left _ (mem_filter.mpr ⟨hb₂Z, 0,
        mem_singleton_self 0, by simpa using h⟩))
    obtain ⟨a₁, ha₁V, a₂, ha₂V, a₃, ha₃V, hs_eq, hc₁, hc₂, hc₃⟩ :=
      triple_peel_from_B4 S h0E hsymE h0V hy0 (hv_mem b₁ hb₁Z) (hv_mem b₂ hb₂Z)
        (hv_mem b₃ hb₃Z) hB4 hv1_nz hv2_nz
        X₃ hX₃u X₂ hX₂u X₁ hX₁u
        (fun x hx hc => hb₁_not (mem_union_right _ (mem_filter.mpr ⟨hb₁Z, x, hx, hc⟩)))
        (fun x hx hc => hb₂_not (mem_union_right _ (mem_filter.mpr ⟨hb₂Z,
          x, hx, hc.up h0E S.hsub23 (by omega)⟩)))
        (fun x hx hc => hb₃_not (mem_filter.mpr ⟨hb₃Z, x, hx, hc.up h0E hsub13 (by omega)⟩))
        (by simp [s])
        (fun a ha => by
          simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        hrel
    let ps : Fin 3 → G × G := ![p₁, p₂, p₃]
    let xs : Fin 3 → G := ![x₁, x₂, x₃]
    let bs : Fin 3 → G := ![b₁, b₂, b₃]
    let as_ : Fin 3 → G := ![a₁, a₂, a₃]
    have hps_x (i : Fin 3) : xs i ∈ A ∧ xs i - ((ps i).1 + (ps i).2) ∈ E := by
      fin_cases i
      · exact ⟨hx₁A, he₁⟩
      · exact ⟨hx₂A, he₂⟩
      · exact ⟨hx₃A, he₃⟩
    rcases three_pairs_loop_or_match (p := ps) hs_eq with ⟨i, hi1,
      hi2⟩ | ⟨q, hq_pair, hq_bag⟩
    · refine ⟨xs i, mem_inter.mpr ⟨(hps_x i).1, mem_image.mpr ⟨xs i - (y + y),
        ?_, by abel⟩⟩⟩
      simpa [hi1, hi2] using (hps_x i).2
    · -- Every `xs i` lies in `Cluster (bs (σ i))` for a permutation `σ`, contradicting
      -- `hno_match`.
      exfalso
      -- Convert `q 0 ::ₘ q 1 ::ₘ q 2 ::ₘ 0 = a₁ ::ₘ a₂ ::ₘ a₃ ::ₘ 0` into a
      -- permutation `σ : Equiv.Perm (Fin 3)`
      -- with `q i = as_ (σ i)`.
      obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, q i = as_ (σ i) := by
        have hperm_cases :
            (q 0 = a₁ ∧ q 1 = a₂ ∧ q 2 = a₃) ∨ (q 0 = a₁ ∧
              q 1 = a₃ ∧ q 2 = a₂) ∨
            (q 0 = a₂ ∧ q 1 = a₁ ∧ q 2 = a₃) ∨ (q 0 = a₂ ∧
              q 1 = a₃ ∧ q 2 = a₁) ∨
            (q 0 = a₃ ∧ q 1 = a₁ ∧ q 2 = a₂) ∨ (q 0 = a₃ ∧
              q 1 = a₂ ∧ q 2 = a₁) := by
          have hmem0 : q 0 ∈ (a₁ ::ₘ a₂ ::ₘ a₃ ::ₘ 0 : Multiset G) := by
            rw [← hq_bag]; simp
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem0
          rcases hmem0 with hx₁_eq | hx₁_eq | hx₁_eq
          · rw [hx₁_eq] at hq_bag
            have hright := (Multiset.cons_inj_right a₁).mp hq_bag
            have hm1 : q 1 ∈ (a₂ ::ₘ a₃ ::ₘ 0 : Multiset G) := by rw [← hright]; simp
            simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm1
            rcases hm1 with hleft | hleft
            · rw [hleft] at hright
              have hV_mem'' := (Multiset.cons_inj_left (0 :
                Multiset G)).mp ((Multiset.cons_inj_right a₂).mp hright)
              exact .inl ⟨hx₁_eq, hleft, hV_mem''⟩
            · rw [hleft, Multiset.cons_swap a₂ a₃] at hright
              have hV_mem'' := (Multiset.cons_inj_left (0 :
                Multiset G)).mp ((Multiset.cons_inj_right a₃).mp hright)
              exact .inr (.inl ⟨hx₁_eq, hleft, hV_mem''⟩)
          · rw [hx₁_eq, Multiset.cons_swap a₁ a₂] at hq_bag
            have hright := (Multiset.cons_inj_right a₂).mp hq_bag
            have hm1 : q 1 ∈ (a₁ ::ₘ a₃ ::ₘ 0 : Multiset G) := by rw [← hright]; simp
            simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm1
            rcases hm1 with hleft | hleft
            · rw [hleft] at hright
              have hV_mem'' := (Multiset.cons_inj_left (0 :
                Multiset G)).mp ((Multiset.cons_inj_right a₁).mp hright)
              exact .inr (.inr (.inl ⟨hx₁_eq, hleft, hV_mem''⟩))
            · rw [hleft, Multiset.cons_swap a₁ a₃] at hright
              have hV_mem'' := (Multiset.cons_inj_left (0 :
                Multiset G)).mp ((Multiset.cons_inj_right a₃).mp hright)
              exact .inr (.inr (.inr (.inl ⟨hx₁_eq, hleft, hV_mem''⟩)))
          · rw [hx₁_eq, show a₁ ::ₘ a₂ ::ₘ a₃ ::ₘ 0 =
              a₃ ::ₘ a₁ ::ₘ a₂ ::ₘ 0 by
              rw [Multiset.cons_swap a₂ a₃, Multiset.cons_swap a₁ a₃]] at hq_bag
            have hright := (Multiset.cons_inj_right a₃).mp hq_bag
            have hm1 : q 1 ∈ (a₁ ::ₘ a₂ ::ₘ 0 : Multiset G) := by rw [← hright]; simp
            simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm1
            rcases hm1 with hleft | hleft
            · rw [hleft] at hright
              have hV_mem'' := (Multiset.cons_inj_left (0 :
                Multiset G)).mp ((Multiset.cons_inj_right a₁).mp hright)
              exact .inr (.inr (.inr (.inr (.inl ⟨hx₁_eq, hleft, hV_mem''⟩))))
            · rw [hleft, Multiset.cons_swap a₁ a₂] at hright
              have hV_mem'' := (Multiset.cons_inj_left (0 :
                Multiset G)).mp ((Multiset.cons_inj_right a₂).mp hright)
              exact .inr (.inr (.inr (.inr (.inr ⟨hx₁_eq, hleft, hV_mem''⟩))))
        rcases hperm_cases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ |
            ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
        · exact ⟨Equiv.refl _, fun i => by fin_cases i <;> simp [as_, e0, e1, e2]⟩
        · exact ⟨Equiv.swap 1 2, fun i => by fin_cases i <;> simp [as_,
            e0, e1, e2, Equiv.swap_apply_def]⟩
        · exact ⟨Equiv.swap 0 1, fun i => by fin_cases i <;> simp [as_,
            e0, e1, e2, Equiv.swap_apply_def]⟩
        · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun i => by
            fin_cases i <;> simp [as_, e0, e1, e2, Equiv.swap_apply_def]⟩
        · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, fun i => by
            fin_cases i <;> simp [as_, e0, e1, e2, Equiv.swap_apply_def]⟩
        · exact ⟨Equiv.swap 0 2, fun i => by fin_cases i <;> simp [as_,
            e0, e1, e2, Equiv.swap_apply_def]⟩
      apply hno_match
      refine ⟨σ, fun i => ?_⟩
      have hxs_err : xs i - (y + q i) ∈ E := by
        rcases hq_pair i with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
        · simpa [hleft, hright] using (hps_x i).2
        · simpa [hleft, hright, add_comm] using (hps_x i).2
      rw [hσ i] at hxs_err
      have ha_ok : ∀ k : Fin 3, bs k ∈ Z ∧ as_ k ∈ V ∧
        Cost2 E₀ S.P₃ (r3 r₀) (vtilde (bs k) - as_ k) := by
        intro k; fin_cases k
        · exact ⟨hb₁Z, ha₁V, hc₁⟩
        · exact ⟨hb₂Z, ha₂V, hc₂⟩
        · exact ⟨hb₃Z, ha₃V, hc₃⟩
      exact hCl_stab (bs (σ i)) (ha_ok (σ i)).1 (as_ (σ i)) (ha_ok (σ i)).2.1 (ha_ok (σ i)).2.2
        (xs i) (hps_x i).1 hxs_err
  have changedFive :
    ∃ u₁ ∈ V, ∃ u₂ ∈ V, ∃ u₃ ∈ V, ∃ u₄ ∈ V, ∃ u₅ ∈ V,
      ¬ (u₁ = y ∧ u₂ = y ∧ u₃ = y ∧ u₄ = y ∧ u₅ = y) ∧
      Cost2 E₀ S.P₃ (2 * r3 r₀) ((5 : ℕ) • y - (u₁ + u₂ +
        u₃ + u₄ + u₅)) := by
    obtain ⟨a2y, ha2y_mem⟩ := hloop_ex
    obtain ⟨ha2yA, ha2yE⟩ := mem_inter.mp ha2y_mem
    obtain ⟨e_l, he_l, ha2y_eq⟩ := mem_image.mp ha2yE
    obtain ⟨a_loop, ha_loopA, ha_loopE, hexit5⟩ :=
      hexit_loop a2y ha2yA (by
        rw [← ha2y_eq, show y + y + e_l - (y + y) = e_l by abel]
        exact he_l)
    obtain ⟨X5, hX5c, hX5u⟩ := S.hM1 ((5 : ℕ) • y) h5y_5V 6 (by decide)
    rw [← r1_eq] at hX5u
    let Bad5 := Z.filter fun b => ∃ x ∈ X5, Cost2 E₀ S.P₃ (r3 r₀) (vtilde b - x)
    have hBad5_le : Bad5.card ≤ (2 * m + 1) ^ 6 := (hcatch_le X5).trans hX5c
    have hex_b5 : (Z \ Bad5).Nonempty := card_pos.mp (by
      have := card_sdiff_add_card_inter Z Bad5
      have hi : (Z ∩ Bad5).card ≤ Bad5.card := card_le_card inter_subset_right
      omega)
    obtain ⟨b, hb_sd⟩ := hex_b5
    have hbZ : b ∈ Z := (mem_sdiff.mp hb_sd).1
    have hb_not : b ∉ Bad5 := (mem_sdiff.mp hb_sd).2
    obtain ⟨x₁, hx₁A, x₂, hx₂A, x₃, hx₃A, hsum_x, hno_loop_match⟩ := hexit5 b hbZ
    have hdec (x : G) (hx : x ∈ A) : ∃ p : G × G, p.1 ∈ V ∧
      p.2 ∈ V ∧ x - (p.1 + p.2) ∈ E := by
      obtain ⟨u, hu, e, he, hx_eq⟩ := mem_add.mp (hcov hx)
      obtain ⟨c, hcV, d, hdV, rfl⟩ := mem_add.mp hu
      refine ⟨(c, d), hcV, hdV, ?_⟩
      rw [← hx_eq, show c + d + e - (c + d) = e by abel]
      exact he
    obtain ⟨p₁, hp₁1, hp₁2, he₁⟩ := hdec x₁ hx₁A
    obtain ⟨p₂, hp₂1, hp₂2, he₂⟩ := hdec x₂ hx₂A
    obtain ⟨p₃, hp₃1, hp₃2, he₃⟩ := hdec x₃ hx₃A
    let s : Multiset G :=
      p₁.1 ::ₘ p₁.2 ::ₘ p₂.1 ::ₘ p₂.2 ::ₘ p₃.1 ::ₘ p₃.2 ::ₘ 0
    have hrel5 : Cost2 E₀ P r₀ ((5 : ℕ) • y + vtilde b - s.sum) := by
      have hab : Cost2 E₀ P r_E (atilde b - (y + vtilde b)) := (ha_mem b hbZ).2
      have haL : Cost2 E₀ P r_E (a_loop - (y + y)) := ha_loopE
      have he₁' : Cost2 E₀ P r_E (x₁ - (p₁.1 + p₁.2)) := he₁
      have he₂' : Cost2 E₀ P r_E (x₂ - (p₂.1 + p₂.2)) := he₂
      have he₃' : Cost2 E₀ P r_E (x₃ - (p₃.1 + p₃.2)) := he₃
      have hpos : Cost2 E₀ P (3 * r_E)
          ((x₁ - (p₁.1 + p₁.2)) + (x₂ - (p₂.1 + p₂.2)) + (x₃ - (p₃.1 +
            p₃.2))) := by
        have := (he₁'.plus he₂').plus he₃'
        rwa [show r_E + r_E + r_E = 3 * r_E by omega] at this
      have hneg : Cost2 E₀ P (3 * r_E)
          ((a_loop - (y + y)) + (a_loop - (y + y)) + (atilde b - (y + vtilde b))) := by
        have := (haL.plus haL).plus hab
        rwa [show r_E + r_E + r_E = 3 * r_E by omega] at this
      have hdiff : Cost2 E₀ P (6 * r_E)
          ((x₁ - (p₁.1 + p₁.2)) + (x₂ - (p₂.1 + p₂.2)) + (x₃ - (p₃.1 + p₃.2)) -
            ((a_loop - (y + y)) + (a_loop - (y + y)) + (atilde b - (y + vtilde b)))) := by
        have := hpos.minus hsymE hneg
        rwa [show 3 * r_E + 3 * r_E = 6 * r_E by omega] at this
      have hid : (x₁ - (p₁.1 + p₁.2)) + (x₂ - (p₂.1 + p₂.2)) +
        (x₃ - (p₃.1 + p₃.2)) -
          ((a_loop - (y + y)) + (a_loop - (y + y)) + (atilde b - (y + vtilde b))) =
          (5 : ℕ) • y + vtilde b - s.sum := by
        have hx₁_eq : x₁ + x₂ + x₃ - (a_loop + a_loop + atilde b) = 0 :=
          sub_eq_zero.mpr hsum_x
        calc
          (x₁ - (p₁.1 + p₁.2)) + (x₂ - (p₂.1 + p₂.2)) + (x₃ - (p₃.1 + p₃.2)) -
              ((a_loop - (y + y)) + (a_loop - (y + y)) + (atilde b - (y + vtilde b)))
              = (x₁ + x₂ + x₃ - (a_loop + a_loop + atilde b)) + ((5 :
                ℕ) • y + vtilde b - s.sum) := by
            simp only [s, Multiset.sum_cons, Multiset.sum_zero, add_zero]
            rw [show (5 : ℕ) • y = y + y + y + y + y by
              rw [show (5 : ℕ) = 4 + 1 from rfl, succ_nsmul, show (4 : ℕ) = 3 + 1 from rfl,
                succ_nsmul, show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]]
            abel
          _ = (5 : ℕ) • y + vtilde b - s.sum := by rw [hx₁_eq, zero_add]
      rw [hid] at hdiff
      exact hdiff.up h0E Subset.rfl h6rE
    -- turning any 5-multiset `s5 ≠ {y,y,y,y,y}` in `V` with `5 y - s5.sum ∈ Cost2
    -- E₀ P₃ (2 r3)` into the goal.
    have h5_of_multiset : ∀ s5 : Multiset G, s5.card = 5 → (∀ a ∈ s5, a ∈ V) →
        s5 ≠ Multiset.replicate 5 y → Cost2 E₀ S.P₃ (2 * r3 r₀) ((5 :
          ℕ) • y - s5.sum) →
        ∃ u₁ ∈ V, ∃ u₂ ∈ V, ∃ u₃ ∈ V, ∃ u₄ ∈ V, ∃ u₅ ∈ V,
          ¬ (u₁ = y ∧ u₂ = y ∧ u₃ = y ∧ u₄ = y ∧ u₅ = y) ∧
          Cost2 E₀ S.P₃ (2 * r3 r₀) ((5 : ℕ) • y - (u₁ + u₂ + u₃ + u₄ +
            u₅)) := by
      intro s5 hc5 hV5 hne5 he5
      have hlen : s5.toList.length = 5 := by rw [Multiset.length_toList, hc5]
      let u (i : Fin 5) : G := s5.toList.get ⟨i.val, hlen.symm ▸ i.isLt⟩
      have huV (i : Fin 5) : u i ∈ V := hV5 _ (Multiset.mem_toList.mp (List.get_mem _ _))
      have hlist_eq : s5.toList = [u 0, u 1, u 2, u 3, u 4] := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 _
        match i, hi1 with
        | 0, _ => simp [u]
        | 1, _ => simp [u]
        | 2, _ => simp [u]
        | 3, _ => simp [u]
        | 4, _ => simp [u]
      have hsum5 : s5.sum = u 0 + u 1 + u 2 + u 3 + u 4 := by
        rw [← Multiset.sum_toList, hlist_eq]; simp [add_assoc]
      refine ⟨u 0, huV 0, u 1, huV 1, u 2, huV 2, u 3, huV 3, u 4, huV 4,
        ?_, by rwa [← hsum5]⟩
      rintro ⟨e0, e1, e2, e3, e4⟩
      apply hne5
      rw [← Multiset.coe_toList s5, hlist_eq, e0, e1, e2, e3, e4]
      rfl
    rcases hX5u (vtilde b) (hv_mem b hbZ) s (by simp [s])
        (fun a ha => by
          simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) hrel5 with
      ⟨x, hx, hxc⟩ | ⟨a, ha, hac⟩ | ⟨w, hw, hwc, hwc_e⟩
    · exact (hb_not (mem_filter.mpr ⟨hbZ, x, hx, hxc.up h0E hsub13 (by omega)⟩)).elim
    · let s5 := s.erase a
      have hs5c : s5.card = 5 := by rw [Multiset.card_erase_of_mem ha]; simp [s]
      have hs5V : ∀ z ∈ s5, z ∈ V := fun z hz => by
        have hz' := Multiset.mem_of_mem_erase hz
        simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz'
        rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hs5e : Cost2 E₀ S.P₃ (2 * r3 r₀) ((5 : ℕ) • y - s5.sum) := by
        have hleft := (hrel5.up h0E S.hsub01 le_rfl).minus hsymE hac
        have hsum : a + s5.sum = s.sum := by rw [← Multiset.sum_cons, Multiset.cons_erase ha]
        rw [show (5 : ℕ) • y + vtilde b - s.sum - (vtilde b - a) = (5 : ℕ) • y - s5.sum by
          rw [← hsum]; abel] at hleft
        exact hleft.up h0E hsub13 (by omega)
      by_cases hne5 : s5 ≠ Multiset.replicate 5 y
      · exact h5_of_multiset s5 hs5c hs5V hne5 hs5e
      · -- `s5 = {y, y, y, y, y}`, so `s = {y, y, y, y, y, a}`! Then two pairs are `{y, y}` and
        -- one is `{y, a}`,
        -- matching into `(U_{y, y}, U_{y, y}, Ũ_{y, b})` and contradicting `hno_loop_match`.
        push Not at hne5
        exfalso
        have hs_eq : s = a ::ₘ y ::ₘ y ::ₘ y ::ₘ y ::ₘ y ::ₘ 0 := by
          have e1 : a ::ₘ s5 = s := Multiset.cons_erase ha
          rw [← e1, hne5]; rfl
        -- At least one of the 6 slots of `s` equals `a` and the other 5 equal `y`.
        have haV : a ∈ V := by
          simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hp₁1
          · exact hp₁2
          · exact hp₂1
          · exact hp₂2
          · exact hp₃1
          · exact hp₃2
        have hcl (x : G) (hxA : x ∈ A) (hxe : x - (y + a) ∈ E) : x ∈ Cluster b :=
          hCl_stab b hbZ a haV (hac.up h0E hsub13 (by omega)) x hxA hxe
        apply hno_loop_match
        rcases three_pairs_five_y hs_eq with
            ⟨hleft, ⟨e3, e4⟩, ⟨e5, e6⟩⟩ | ⟨hright, ⟨e1, e2⟩, ⟨e5,
              e6⟩⟩ | ⟨hV_mem'', ⟨e1, e2⟩, ⟨e3, e4⟩⟩
        · refine ⟨0, hcl x₁ hx₁A ?_, fun j hj => ?_⟩
          · rcases hleft with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · simpa [e1, e2, add_comm] using he₁
            · simpa [e1, e2] using he₁
          · fin_cases j
            · exact (hj rfl).elim
            · simpa [e3, e4] using he₂
            · simpa [e5, e6] using he₃
        · refine ⟨1, hcl x₂ hx₂A ?_, fun j hj => ?_⟩
          · rcases hright with ⟨e3, e4⟩ | ⟨e3, e4⟩
            · simpa [e3, e4, add_comm] using he₂
            · simpa [e3, e4] using he₂
          · fin_cases j
            · simpa [e1, e2] using he₁
            · exact (hj rfl).elim
            · simpa [e5, e6] using he₃
        · refine ⟨2, hcl x₃ hx₃A ?_, fun j hj => ?_⟩
          · rcases hV_mem'' with ⟨e5, e6⟩ | ⟨e5, e6⟩
            · simpa [e5, e6, add_comm] using he₃
            · simpa [e5, e6] using he₃
          · fin_cases j
            · simpa [e1, e2] using he₁
            · simpa [e3, e4] using he₂
            · exact (hj rfl).elim
    · -- Case (c): `w.card ≤ 4` and `5 y - w.sum ∈ Cost2 E₀ P₁ (r1 r₀)`. Pad with `0
      -- ≠ y` to card 5.
      let w5 := padZero 5 w
      have h0in : (0 : G) ∈ w5 := zero_mem_padZero (by omega)
      have hne5 : w5 ≠ Multiset.replicate 5 y := fun heq => by
        rw [heq] at h0in
        exact hy0 (Multiset.eq_of_mem_replicate h0in).symm
      exact h5_of_multiset w5 (card_padZero (by omega))
        (mem_padZero_V h0V fun z hz => by
          have hz' := Multiset.mem_of_le hw hz
          simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz'
          rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hp₁1
          · exact hp₁2
          · exact hp₂1
          · exact hp₂2
          · exact hp₃1
          · exact hp₃2)
        hne5 (by rw [sum_padZero]; exact hwc_e.up h0E hsub13 (by omega))
  exact ⟨hloop_ex, changedFive⟩

end

end TripleSums
