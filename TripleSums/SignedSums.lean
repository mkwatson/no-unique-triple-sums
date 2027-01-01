/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Tactic.Positivity
public import TripleSums.Basic

/-!
We express changes of representation in terms of multisets and apply uniformity to a closed
word of length three. (Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

section SignedBall

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The signed generator set `insert 0 (D ∪ -D)`. -/
abbrev signedGen (D : Finset G) : Finset G :=
  insert 0 (D ∪ -D)

lemma zero_mem_signedGen (D : Finset G) : (0 : G) ∈ signedGen D :=
  mem_insert_self 0 _

lemma mem_signedGen_of_mem {D : Finset G} {x : G} (hx : x ∈ D) : x ∈ signedGen D :=
  mem_insert_of_mem (mem_union_left _ hx)

lemma neg_mem_signedGen {D : Finset G} {x : G} (hx : x ∈ signedGen D) : -x ∈ signedGen D := by
  rcases mem_insert.mp hx with rfl | hx
  · simp [signedGen]
  rcases mem_union.mp hx with hx | hx
  · exact mem_insert_of_mem (mem_union_right _ (mem_neg.mpr (by simpa using hx)))
  · obtain ⟨y, hy, hyx⟩ := mem_neg.mp hx
    exact mem_insert_of_mem (mem_union_left _ (by rw [← hyx, neg_neg]; exact hy))

lemma zero_mem_signedBall (L : ℕ) (D : Finset G) : (0 : G) ∈ signedBall L D := by
  unfold signedBall
  induction L with
  | zero => simp
  | succ L ih =>
    rw [succ_nsmul]
    simpa using add_mem_add ih (zero_mem_signedGen D)

lemma mem_signedBall_one {D : Finset G} {x : G} (hx : x ∈ D) : x ∈ signedBall 1 D := by
  simpa [signedBall] using mem_signedGen_of_mem hx

lemma neg_mem_signedBall {L : ℕ} {D : Finset G} {x : G} (hx : x ∈ signedBall L D) :
    -x ∈ signedBall L D := by
  unfold signedBall at hx ⊢
  induction L generalizing x with
  | zero =>
    rw [zero_nsmul, mem_zero] at hx ⊢
    simp [hx]
  | succ L ih =>
    rw [succ_nsmul] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    rw [neg_add]
    exact add_mem_add (ih ha) (neg_mem_signedGen hb)

lemma signedBall_add (L₁ L₂ : ℕ) (D : Finset G) :
    signedBall L₁ D + signedBall L₂ D = signedBall (L₁ + L₂) D := by
  simp [signedBall, add_nsmul]

lemma signedBall_add_mem {L₁ L₂ : ℕ} {D : Finset G} {x y : G}
    (hx : x ∈ signedBall L₁ D) (hy : y ∈ signedBall L₂ D) :
    x + y ∈ signedBall (L₁ + L₂) D := by
  rw [← signedBall_add]
  exact add_mem_add hx hy

lemma signedBall_sub_mem {L₁ L₂ : ℕ} {D : Finset G} {x y : G}
    (hx : x ∈ signedBall L₁ D) (hy : y ∈ signedBall L₂ D) :
    x - y ∈ signedBall (L₁ + L₂) D := by
  rw [sub_eq_add_neg]
  exact signedBall_add_mem hx (neg_mem_signedBall hy)

lemma signedBall_mono_radius {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) (D : Finset G) :
    signedBall L₁ D ⊆ signedBall L₂ D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx
  simpa using signedBall_add_mem hx (zero_mem_signedBall k D)

lemma signedBall_subset_signedBall {L : ℕ} {D₁ D₂ : Finset G} (h : D₁ ⊆ D₂) :
    signedBall L D₁ ⊆ signedBall L D₂ := by
  have hgen : signedGen D₁ ⊆ signedGen D₂ := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact zero_mem_signedGen D₂
    rcases mem_union.mp hx with hx | hx
    · exact mem_insert_of_mem (mem_union_left _ (h hx))
    · obtain ⟨y, hy, rfl⟩ := mem_neg.mp hx
      exact mem_insert_of_mem (mem_union_right _ (mem_neg.mpr (by simpa using h hy)))
  exact nsmul_subset_nsmul_left hgen

/-- Adding `k` copies of a signed ball multiplies its radius by `k`. -/
lemma signedBall_nsmul (k L : ℕ) (D : Finset G) :
    k • signedBall L D = signedBall (k * L) D := by
  induction k with
  | zero => simp [signedBall]
  | succ k ih =>
    rw [succ_nsmul, ih, signedBall_add, Nat.succ_mul]

/-- Every element of `signedBall L D` admits an integer coordinate vector `c : D → ℤ` of
`ℓ¹`-norm at most `L`. -/
lemma exists_int_coords_of_mem_signedBall {L : ℕ} {D : Finset G} {x : G}
    (hx : x ∈ signedBall L D) :
    ∃ c : D → ℤ, (∑ d : D, (c d).natAbs) ≤ L ∧ (∑ d : D, c d • d.1) = x := by
  unfold signedBall at hx
  induction L generalizing x with
  | zero =>
    rw [zero_nsmul, mem_zero] at hx
    refine ⟨0, by simp, ?_⟩
    simp [hx]
  | succ L ih =>
    rw [succ_nsmul] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    obtain ⟨c, hc, rfl⟩ := ih ha
    rcases mem_insert.mp hb with rfl | hb
    · exact ⟨c, hc.trans (Nat.le_succ L), by simp⟩
    rcases mem_union.mp hb with hb | hb
    · let d₀ : D := ⟨b, hb⟩
      refine ⟨Function.update c d₀ (c d₀ + 1), ?_, ?_⟩
      · have hsum : ∑ d : D, (Function.update c d₀ (c d₀ + 1) d).natAbs + (c d₀).natAbs =
            (∑ d : D, (c d).natAbs) + (c d₀ + 1).natAbs := by
          rw [← Finset.add_sum_erase _ _ (mem_univ d₀),
            ← Finset.add_sum_erase _ (fun d : D => (c d).natAbs) (mem_univ d₀)]
          have heq : ∑ d ∈ univ.erase d₀, (Function.update c d₀ (c d₀ + 1) d).natAbs =
              ∑ d ∈ univ.erase d₀, (c d).natAbs :=
            sum_congr rfl fun d hd => by simp [(mem_erase.mp hd).1]
          rw [heq, Function.update_self]
          omega
        have hstep : (c d₀ + 1).natAbs ≤ (c d₀).natAbs + 1 := by omega
        omega
      · rw [← Finset.add_sum_erase _ _ (mem_univ d₀),
          ← Finset.add_sum_erase _ (fun d : D => c d • d.1) (mem_univ d₀)]
        have heq : ∑ d ∈ univ.erase d₀, Function.update c d₀ (c d₀ + 1) d • d.1 =
            ∑ d ∈ univ.erase d₀, c d • d.1 :=
          sum_congr rfl fun d hd => by simp [(mem_erase.mp hd).1]
        rw [heq, Function.update_self, add_zsmul, one_zsmul]
        abel
    · obtain ⟨y, hy, rfl⟩ := mem_neg.mp hb
      let d₀ : D := ⟨y, hy⟩
      refine ⟨Function.update c d₀ (c d₀ - 1), ?_, ?_⟩
      · have hsum : ∑ d : D, (Function.update c d₀ (c d₀ - 1) d).natAbs + (c d₀).natAbs =
            (∑ d : D, (c d).natAbs) + (c d₀ - 1).natAbs := by
          rw [← Finset.add_sum_erase _ _ (mem_univ d₀),
            ← Finset.add_sum_erase _ (fun d : D => (c d).natAbs) (mem_univ d₀)]
          have heq : ∑ d ∈ univ.erase d₀, (Function.update c d₀ (c d₀ - 1) d).natAbs =
              ∑ d ∈ univ.erase d₀, (c d).natAbs :=
            sum_congr rfl fun d hd => by simp [(mem_erase.mp hd).1]
          rw [heq, Function.update_self]
          omega
        have hstep : (c d₀ - 1).natAbs ≤ (c d₀).natAbs + 1 := by omega
        omega
      · rw [← Finset.add_sum_erase _ _ (mem_univ d₀),
          ← Finset.add_sum_erase _ (fun d : D => c d • d.1) (mem_univ d₀)]
        have heq : ∑ d ∈ univ.erase d₀, Function.update c d₀ (c d₀ - 1) d • d.1 =
            ∑ d ∈ univ.erase d₀, c d • d.1 :=
          sum_congr rfl fun d hd => by simp [(mem_erase.mp hd).1]
        rw [heq, Function.update_self, sub_zsmul, one_zsmul]
        abel

/-- Conversely, any integer linear combination of elements of `D` with `ℓ¹`-norm at most `L`
lies in `signedBall L D`. -/
lemma sum_zsmul_mem_signedBall {L : ℕ} {D : Finset G} (c : D → ℤ)
    (hc : (∑ d : D, (c d).natAbs) ≤ L) :
    (∑ d : D, c d • d.1) ∈ signedBall L D := by
  have hzsmul : ∀ (n : ℤ) (d : D), n • d.1 ∈ signedBall n.natAbs D := by
    intro n d
    cases n with
    | ofNat k =>
      simpa [Int.ofNat_eq_natCast, signedBall] using
        (nsmul_mem_nsmul (mem_signedGen_of_mem d.2) (n := k))
    | negSucc k =>
      have hmem : (k + 1) • (-d.1) ∈ signedBall (k + 1) D :=
        nsmul_mem_nsmul (neg_mem_signedGen (mem_signedGen_of_mem d.2))
      have heq : Int.negSucc k • d.1 = (k + 1) • (-d.1) := by
        rw [negSucc_zsmul, smul_neg]
      rwa [heq]
  have hsub : ∀ S : Finset D,
      (∑ d ∈ S, c d • d.1) ∈ signedBall (∑ d ∈ S, (c d).natAbs) D := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using zero_mem_signedBall 0 D
    | @insert d S hd ih =>
      rw [sum_insert hd, sum_insert hd]
      exact signedBall_add_mem (hzsmul (c d) d) ih
  exact signedBall_mono_radius hc D (hsub univ)

/-- Cardinality upper bound `|signedBall L D| ≤ (2 * L + 1) ^ |D|`. -/
theorem signedBall_card_le (L : ℕ) (D : Finset G) :
    (signedBall L D).card ≤ (2 * L + 1) ^ D.card := by
  let box : Finset (D → ℤ) := Fintype.piFinset fun _ : D => Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hsub : signedBall L D ⊆ box.image (fun c : D → ℤ => ∑ d : D, c d • d.1) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := exists_int_coords_of_mem_signedBall hx
    refine mem_image.mpr ⟨c, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro d
    have hd : (c d).natAbs ≤ L :=
      (single_le_sum (f := fun i : D => (c i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ d)).trans
        hc
    rw [Finset.mem_Icc]
    omega
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [Fintype.card_piFinset]
  have hIcc : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hIcc]

/-- Two-pool signed ball cardinality bound. -/
theorem two_pool_ball_card_le (D₀ D₁ : Finset G) (R₀ R₁ : ℕ) :
    (signedBall R₀ D₀ + signedBall R₁ D₁).card ≤
      (2 * R₀ + 1) ^ D₀.card * (2 * R₁ + 1) ^ D₁.card :=
  card_add_le.trans (Nat.mul_le_mul (signedBall_card_le R₀ D₀) (signedBall_card_le R₁ D₁))

/-- Logarithmic bound for a two-pool signed ball. -/
theorem two_pool_ball_log_card_le (D₀ D₁ : Finset G) (R₀ R₁ : ℕ) :
    Real.log ((signedBall R₀ D₀ + signedBall R₁ D₁).card : ℝ) ≤
      (D₀.card : ℝ) * Real.log (2 * (R₀ : ℝ) + 1) +
        (D₁.card : ℝ) * Real.log (2 * (R₁ : ℝ) + 1) := by
  have hpos : (0 : ℝ) < ((signedBall R₀ D₀ + signedBall R₁ D₁).card : ℝ) := by
    exact_mod_cast card_pos.mpr
      ⟨0, by
        simpa using add_mem_add (zero_mem_signedBall R₀ D₀) (zero_mem_signedBall R₁ D₁)⟩
  have hcast : ((signedBall R₀ D₀ + signedBall R₁ D₁).card : ℝ) ≤
      (2 * (R₀ : ℝ) + 1) ^ D₀.card * (2 * (R₁ : ℝ) + 1) ^ D₁.card := by
    exact_mod_cast two_pool_ball_card_le D₀ D₁ R₀ R₁
  calc
    Real.log ((signedBall R₀ D₀ + signedBall R₁ D₁).card : ℝ)
        ≤ Real.log ((2 * (R₀ : ℝ) + 1) ^ D₀.card * (2 * (R₁ : ℝ) + 1) ^ D₁.card) :=
      Real.log_le_log hpos hcast
    _ = (D₀.card : ℝ) * Real.log (2 * (R₀ : ℝ) + 1) +
          (D₁.card : ℝ) * Real.log (2 * (R₁ : ℝ) + 1) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]

end SignedBall

section UniformAPI

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Every `h`-multiset in `A` has sum in `h • A`. -/
lemma multiset_sum_mem_nsmul {A : Finset G} {h : ℕ} {v : Multiset G}
    (hcard : v.card = h) (hmem : ∀ x ∈ v, x ∈ A) : v.sum ∈ h • A := by
  induction v using Multiset.induction_on generalizing h with
  | empty =>
    cases hcard
    simp
  | @cons a s ih =>
    rw [Multiset.card_cons] at hcard
    subst hcard
    rw [Multiset.sum_cons, succ_nsmul, add_comm a]
    exact add_mem_add (ih rfl fun x hx => hmem x (Multiset.mem_cons_of_mem hx))
      (hmem a (Multiset.mem_cons_self a s))

/-- Every element of `h • A` arises as the sum of an `h`-multiset from `A`. -/
lemma exists_multiset_of_mem_nsmul {A : Finset G} {h : ℕ} {t : G} (ht : t ∈ h • A) :
    ∃ v : Multiset G, v.card = h ∧ (∀ x ∈ v, x ∈ A) ∧ v.sum = t := by
  induction h generalizing t with
  | zero =>
    rw [zero_nsmul, mem_zero] at ht
    exact ⟨0, rfl, by simp, ht.symm⟩
  | succ h ih =>
    rw [succ_nsmul] at ht
    obtain ⟨u, hu, a, ha, rfl⟩ := mem_add.mp ht
    obtain ⟨v, hv, hmem, rfl⟩ := ih hu
    refine ⟨a ::ₘ v, by simp [hv], ?_, by simp [add_comm]⟩
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hmem x hx

/-- From `Uniform A h 2`, every `h`-multiset from `A` has a distinct `h`-multiset from `A` with
the same sum. -/
lemma Uniform.exists_ne_multiset {A : Finset G} {h : ℕ} (hU : Uniform A h 2)
    {v : Multiset G} (hv : v.card = h) (hmem : ∀ x ∈ v, x ∈ A) :
    ∃ w : Multiset G, w ≠ v ∧ w.card = h ∧ (∀ x ∈ w, x ∈ A) ∧ w.sum = v.sum := by
  obtain ⟨W, hW, hrep⟩ := hU v.sum (multiset_sum_mem_nsmul hv hmem)
  have hne : (W.erase v).Nonempty := by
    apply card_pos.mp
    have := card_erase_le (s := W) (a := v)
    by_cases hvW : v ∈ W
    · rw [card_erase_of_mem hvW]; omega
    · rw [erase_eq_of_notMem hvW]; omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hne', hwW⟩ := mem_erase.mp hw
  obtain ⟨hc, hm, hs⟩ := hrep w hwW
  exact ⟨w, hne', hc, hm, hs⟩

/-- In `ZMod` or any group, `Uniform A 3 2` closes the rectangle `A × (2 • A)`. -/
theorem closed_word_triple {A : Finset G} (hU : Uniform A 3 2) :
    ∀ x ∈ A, ∀ y ∈ (2 : ℕ) • A, ∃ x' ∈ A, ∃ y' ∈ (2 : ℕ) • A,
      x + y = x' + y' ∧ x' ≠ x := by
  intro x hx y hy
  rw [two_nsmul] at hy
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hy
  by_cases hux : u ≠ x
  · refine ⟨u, hu, x + v, ?_, by abel, hux⟩
    rw [two_nsmul]
    exact add_mem_add hx hv
  · push Not at hux
    by_cases hvx : v ≠ x
    · refine ⟨v, hv, x + x, ?_, by rw [hux]; abel, hvx⟩
      rw [two_nsmul]
      exact add_mem_add hx hx
    · push Not at hvx
      let m3 : Multiset G := x ::ₘ x ::ₘ (x ::ₘ 0)
      have hcardm3_eq : m3.card = 3 := by simp [m3]
      have hmem3 : ∀ a ∈ m3, a ∈ A := by
        intro a ha
        simp only [m3, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact hx
      obtain ⟨w, hne, hwc, hwm, hws⟩ := hU.exists_ne_multiset hcardm3_eq hmem3
      have hex : ∃ a ∈ w, a ≠ x := by
        by_contra hall
        push Not at hall
        apply hne
        have hrep : w = Multiset.replicate 3 x := Multiset.eq_replicate.mpr ⟨hwc, hall⟩
        simpa [m3, Multiset.replicate_succ] using hrep
      obtain ⟨a, haw, hax⟩ := hex
      let w' := w.erase a
      have hw'c : w'.card = 2 := by
        rw [Multiset.card_erase_of_mem haw, hwc]
        rfl
      obtain ⟨b, c, hbc⟩ : ∃ b c, w' = b ::ₘ (c ::ₘ 0) := by
        obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < w'.card)
        let t := w'.erase b
        have htc : t.card = 1 := by rw [Multiset.card_erase_of_mem hb, hw'c]; rfl
        obtain ⟨c, hc⟩ := Multiset.card_eq_one.mp htc
        refine ⟨b, c, ?_⟩
        have hb_eq : b ::ₘ t = w' := Multiset.cons_erase hb
        rw [hc] at hb_eq
        exact hb_eq.symm
      have hbw' : b ∈ w' := by rw [hbc]; simp
      have hcw' : c ∈ w' := by rw [hbc]; simp
      have hbA : b ∈ A := hwm b (Multiset.mem_of_mem_erase hbw')
      have hcA : c ∈ A := hwm c (Multiset.mem_of_mem_erase hcw')
      refine ⟨a, hwm a haw, b + c, ?_, ?_, hax⟩
      · rw [two_nsmul]
        exact add_mem_add hbA hcA
      · have hsum : a + (b + c) = w.sum := by
          have := congrArg Multiset.sum (Multiset.cons_erase haw)
          rw [Multiset.sum_cons] at this
          change a + w'.sum = w.sum at this
          rw [hbc] at this
          simpa [add_assoc] using this
        rw [hsum, hws, hux, hvx]
        simp [m3]

end UniformAPI

end TripleSums
