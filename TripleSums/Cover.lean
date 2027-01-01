/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Pivots
public import TripleSums.AlphabetBound
public import TripleSums.Transport

/-!
We finish the proof of Theorem 2 in Section 7. Counting repeated loops and returning to the
fine cover for singleton loops gives the required linear bound on the alphabet.
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ## The fifth occurrence -/

/-- With neither crossing, subtraction gives a four-digit change at `a`. -/
lemma cross_arrows {Y L Z D : Finset G} {a a' b c c' : G} (ha : a ∈ Z) (ha' : a' ∈ Z)
    (hZ : Z ⊆ Y) (hc : c ∈ Y) (hc' : c' ∈ Y)
    (hd : (4 : ℕ) • a - (5 : ℕ) • b - c ∈ D)
    (hd' : (4 : ℕ) • a' - (5 : ℕ) • b - c' ∈ D)
    (hr : CountRigidity Y L Z (D - D)) (hne : a ≠ a') : c = a' ∨ c' = a := by
  by_contra! hn
  let u := c' ::ₘ Multiset.replicate 4 a
  let v := c ::ₘ Multiset.replicate 4 a'
  have hsum : u.sum - v.sum ∈ D - D := by
    convert sub_mem_sub hd hd' using 1
    simp only [u, v, Multiset.sum_cons, Multiset.sum_replicate]
    abel
  have hc₁ (x : G) : u.count x ≤ 4 := by
    simp only [u, Multiset.count_cons, Multiset.count_replicate]
    grind
  have hc₂ (x : G) : v.count x ≤ 4 := by
    simp only [v, Multiset.count_cons, Multiset.count_replicate]
    grind
  have eq := hr u v (by simp [u]) (by simp [v])
    (by simp [u, hc', hZ ha]) (by simp [v, hc, hZ ha']) hsum
    (fun x _ => ⟨by have := hc₁ x; omega, by have := hc₂ x; omega⟩) a ha
  simp only [u, v, Multiset.count_cons, Multiset.count_replicate] at eq
  grind

/-- The diagonal and two graphs cover the entire product. -/
lemma card_le_three_of_cross {α : Type*} {X : Finset α} (f : α → α)
    (h : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → f a = b ∨ f b = a) : X.card ≤ 3 := by
  classical
  have sub : X ×ˢ X ⊆ X.image (fun a => (a, a)) ∪ X.image (fun a => (a, f a)) ∪
      X.image (fun a => (f a, a)) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    by_cases e : a = b
    · subst b
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ ha))
    rcases h a ha b hb e with rfl | rfl
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ ha))
    · exact mem_union_right _ (mem_image_of_mem _ hb)
  have hs := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      card_image_le))
  rw [card_product] at hs
  nlinarith

/-- At most three ordinary letters can lead to the same quintuple. -/
theorem fivefold_incidence_bound (Y L Z D : Finset G) (b : G) (hZ : Z ⊆ Y)
    (hr : CountRigidity Y L Z (D - D)) :
    (Z.filter fun a => (4 : ℕ) • a - (5 : ℕ) • b ∈ Y + D).card ≤ 3 := by
  classical
  let X := Z.filter fun a => (4 : ℕ) • a - (5 : ℕ) • b ∈ Y + D
  have pick (a : G) (ha : a ∈ X) : ∃ c ∈ Y, (4 : ℕ) • a - (5 : ℕ) • b - c ∈ D := by
    obtain ⟨c, hc, d, hd, e⟩ := mem_add.mp (mem_filter.mp ha).2
    exact ⟨c, hc, by rw [← e, add_sub_cancel_left]; exact hd⟩
  choose! f hf he using pick
  exact card_le_three_of_cross f fun a ha a' ha' =>
    cross_arrows (mem_filter.mp ha).1 (mem_filter.mp ha').1 hZ (hf a ha) (hf a' ha')
      (he a ha) (he a' ha') hr

/-! ## Disjoint digit changes -/

lemma split_value (Y S : Finset G) (hs : S ⊆ Y) (f : G → ℕ) :
    valOn Y f = valOn S f + valOn (Y \ S) f := by
  unfold valOn
  rw [add_comm, sum_sdiff hs]

lemma five_box_mem {Y : Finset G} {f : G → ℕ} (hf : ∀ a ∈ Y, f a < 5) :
    valOn Y f ∈ digitBox Y (fun _ => 5) := by
  classical
  refine mem_image.mpr ⟨fun a => ⟨f a.1, hf a.1 a.2⟩, mem_univ _, ?_⟩
  exact sum_congr rfl fun a ha => by simp [ha]

lemma five_box_elim {Y : Finset G} {v : G} (hv : v ∈ digitBox Y (fun _ => 5)) :
    ∃ f : G → ℕ, (∀ a ∈ Y, f a < 5) ∧ valOn Y f = v := by
  classical
  obtain ⟨f, _, rfl⟩ := mem_image.mp hv
  refine ⟨_, ?_, rfl⟩
  intro a ha
  simp only [ha, ↓reduceDIte]
  exact (f ⟨a, ha⟩).isLt

lemma five_box_card (Y : Finset G) : (digitBox Y (fun _ => 5)).card ≤ 5 ^ Y.card := by
  classical
  unfold digitBox
  exact card_image_le.trans (by simp)

/-- Erase one word before evaluation. The two words may have the same value. -/
lemma save_pattern (Y Q : Finset G) (p q : G → ℕ) (hQ : (0 : G) ∈ Q)
    (hp : ∀ a ∈ Y, p a < 5) (hq : ∀ a ∈ Y, q a < 5)
    (he : valOn Y p - valOn Y q ∈ Q) (hne : ∃ a ∈ Y, p a ≠ q a) :
    ∃ D : Finset G, digitBox Y (fun _ => 5) ⊆ D + Q ∧ D.card ≤ 5 ^ Y.card - 1 := by
  classical
  let ev (f : Y → Fin 5) := valOn Y fun x => if h : x ∈ Y then (f ⟨x, h⟩).val else 0
  let P : Y → Fin 5 := fun a => ⟨p a, hp a a.property⟩
  let R : Y → Fin 5 := fun a => ⟨q a, hq a a.property⟩
  have diff : R ≠ P := by
    obtain ⟨a, ha, h⟩ := hne
    exact fun e => h (congrArg (fun f : Y → Fin 5 => (f ⟨a, ha⟩).val) e.symm)
  have ep : ev P = valOn Y p := sum_congr rfl fun a ha => by simp [ha, P]
  have er : ev R = valOn Y q := sum_congr rfl fun a ha => by simp [ha, R]
  refine ⟨(univ.erase P).image ev, ?_, card_image_le.trans ?_⟩
  · intro v hv
    obtain ⟨f, _, rfl⟩ := mem_image.mp hv
    change ev f ∈ _
    by_cases h : f = P
    · subst f
      refine mem_add.mpr ⟨ev R, mem_image_of_mem ev (mem_erase.mpr ⟨diff, mem_univ _⟩),
        _, he, ?_⟩
      rw [ep, er, add_sub_cancel]
    · exact mem_add.mpr ⟨ev f, mem_image_of_mem ev (mem_erase.mpr ⟨h, mem_univ _⟩),
        0, hQ, add_zero _⟩
  · rw [card_erase_of_mem (mem_univ _)]
    simp

lemma pattern_budget {A B m w n : ℕ} (hm : m ≤ w)
    (ha : A * (5 ^ w) ^ n ≤ 5 ^ B * (5 ^ w - 1) ^ n) :
    A * (5 ^ m - 1) * (5 ^ w) ^ (n + 1) ≤ 5 ^ (m + B) * (5 ^ w - 1) ^ (n + 1) := by
  have step : (5 ^ m - 1) * 5 ^ w ≤ 5 ^ m * (5 ^ w - 1) := by
    rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by decide) hm) _
  rw [pow_succ, pow_succ (5 ^ w - 1), pow_add]
  calc
    _ = (A * (5 ^ w) ^ n) * ((5 ^ m - 1) * 5 ^ w) := by ring
    _ ≤ _ := (Nat.mul_le_mul ha step).trans (by apply le_of_eq; ring)

/-- Split off the changed coordinates of one index, then recurse on the complement. -/
theorem digitBox_cover_of_disjoint_changes {ι : Type*} (I : Finset ι)
    (Y Q : Finset G) (w : ℕ) (p q : ι → G → ℕ) (hQ : (0 : G) ∈ Q)
    (hp : ∀ i ∈ I, ∀ a ∈ Y, p i a < 5)
    (hq : ∀ i ∈ I, ∀ a ∈ Y, q i a < 5)
    (he : ∀ i ∈ I, valOn Y (p i) - valOn Y (q i) ∈ Q)
    (hs : ∀ i ∈ I, (Y.filter fun a => p i a ≠ q i a).Nonempty)
    (hw : ∀ i ∈ I, (Y.filter fun a => p i a ≠ q i a).card ≤ w)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ a ∈ Y, p i a ≠ q i a → p j a = q j a) :
    ∃ C : Finset G, digitBox Y (fun _ => 5) ⊆ C + I.card • Q ∧
      C.card * (5 ^ w) ^ I.card ≤ 5 ^ Y.card * (5 ^ w - 1) ^ I.card := by
  classical
  induction I using Finset.induction_on generalizing Y with
  | empty =>
    refine ⟨digitBox Y (fun _ => 5), ?_, ?_⟩
    · simp
    · simpa using five_box_card Y
  | @insert i I hi ih =>
    let S := Y.filter fun a => p i a ≠ q i a
    have sub : S ⊆ Y := filter_subset _ _
    have hi' := mem_insert_self i I
    have rest {j} (hj : j ∈ I) : j ∈ insert i I := mem_insert_of_mem hj
    have same (j) (hj : j ∈ I) (a) (ha : a ∈ S) : p j a = q j a :=
      hd i hi' j (rest hj) (by rintro rfl; contradiction) a (sub ha) (mem_filter.mp ha).2
    have filt (j) (hj : j ∈ I) :
        ((Y \ S).filter fun a => p j a ≠ q j a) = Y.filter fun a => p j a ≠ q j a := by
      ext a
      simp only [mem_filter, mem_sdiff]
      grind
    have err (j) (hj : j ∈ I) : valOn (Y \ S) (p j) - valOn (Y \ S) (q j) ∈ Q := by
      have e := he j (rest hj)
      have eq : valOn S (p j) = valOn S (q j) :=
        sum_congr rfl fun a ha => by rw [same j hj a ha]
      rwa [split_value Y S sub, split_value Y S sub (q j), eq, add_sub_add_left_eq_sub] at e
    obtain ⟨C, hc, hcard⟩ := ih (Y \ S)
      (fun j hj a ha => hp j (rest hj) a (sdiff_subset ha))
      (fun j hj a ha => hq j (rest hj) a (sdiff_subset ha)) err
      (fun j hj => by rw [filt j hj]; exact hs j (rest hj))
      (fun j hj => by rw [filt j hj]; exact hw j (rest hj))
      (fun j hj k hk hn a ha => hd j (rest hj) k (rest hk) hn a (sdiff_subset ha))
    have e := he i hi'
    have eq : valOn (Y \ S) (p i) = valOn (Y \ S) (q i) := by
      refine sum_congr rfl fun a ha => ?_
      have h : p i a = q i a :=
        Classical.byContradiction fun h =>
          (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨sdiff_subset ha, h⟩)
      rw [h]
    rw [split_value Y S sub, split_value Y S sub (q i), eq, add_sub_add_right_eq_sub] at e
    obtain ⟨a, ha⟩ := hs i hi'
    obtain ⟨D, hD, hsize⟩ := save_pattern S Q (p i) (q i) hQ
      (fun x hx => hp i hi' x (sub hx)) (fun x hx => hq i hi' x (sub hx)) e
      ⟨a, ha, (mem_filter.mp ha).2⟩
    rw [card_insert_of_notMem hi]
    refine ⟨C + D, ?_, ?_⟩
    · intro v hv
      obtain ⟨f, hf, rfl⟩ := five_box_elim hv
      rw [split_value Y S sub, add_comm (valOn S f), add_nsmul, one_nsmul,
        add_add_add_comm C D]
      exact add_mem_add (hc (five_box_mem fun x hx => hf x (sdiff_subset hx)))
        (hD (five_box_mem fun x hx => hf x (sub hx)))
    · have hb := pattern_budget (hw i hi') hcard
      change C.card * (5 ^ S.card - 1) * _ ≤ _ at hb
      rw [add_comm S.card, card_sdiff_add_card_eq_card sub] at hb
      exact (Nat.mul_le_mul_right _ ((card_add_le).trans (Nat.mul_le_mul_left _ hsize))).trans hb

/-! ## Twelve deletions suffice for comparisons of six-letter words -/

section
variable {Y L Q : Finset G}

lemma changes_cost {b : ℕ → ℕ} (hl : L ⊆ Y) (hq : (0 : G) ∈ Q) (hb : DigitBudget Y Q b) :
    PaysForChanges Y L Q b := by
  classical
  intro n hn U hu hsize I hd hI
  have hp (X : Finset G) (hx : X ∈ I) :
      ∃ f g : G → ℕ, (∀ a ∈ Y, f a < 5) ∧ (∀ a ∈ Y, g a < 5) ∧
        valOn Y f - valOn Y g ∈ changeError Y U Q ∧
        (Y.filter fun a => f a ≠ g a) = X := by
    obtain ⟨p, v, h, rfl⟩ := (hI X hx).2
    exact h.pattern hu hl
  choose! f g hf hg he heq using hp
  have hz : (0 : G) ∈ changeError Y U Q := by
    have hz' : (0 : G) ∈ (6 : ℕ) • insert 0 (Y \ U) := zero_mem_nsmul (mem_insert_self _ _)
    simpa [changeError] using add_mem_add hq (sub_mem_sub hz' hz')
  have hm : I.card ≤ Y.card := by
    have hsum := sum_le_sum (s := I) (fun X hx =>
      show 1 ≤ (id X).card from card_pos.mpr (hI X hx).1)
    rw [sum_const, smul_eq_mul, mul_one, ← card_biUnion hd] at hsum
    refine hsum.trans (card_le_card ?_)
    intro a ha
    obtain ⟨X, hx, ha⟩ := mem_biUnion.mp ha
    exact (filter_subset _ _ : (Y.filter fun a => f X a ≠ g X a) ⊆ Y)
      (by rw [heq X hx]; exact ha)
  have hne (X) (hx : X ∈ I) : (Y.filter fun a => f X a ≠ g X a).Nonempty :=
    (heq X hx).symm ▸ (hI X hx).1
  have hw (X) (hx : X ∈ I) : (Y.filter fun a => f X a ≠ g X a).card ≤ 12 := by
    rw [heq X hx]
    obtain ⟨p, v, h, rfl⟩ := (hI X hx).2
    exact changes_size h.small_left h.small_right
  have hd' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ a ∈ Y,
    f i a ≠ g i a → f j a = g j a := by
    intro i hi j hj hij a ha h
    by_contra h'
    have hdis : Disjoint i j := hd hi hj hij
    rw [← heq i hi, ← heq j hj] at hdis
    exact disjoint_left.mp hdis (mem_filter.mpr ⟨ha, h⟩) (mem_filter.mpr ⟨ha, h'⟩)
  obtain ⟨C, hc, hcard⟩ :=
    digitBox_cover_of_disjoint_changes I Y _ 12 f g hz hf hg he hne hw hd'
  exact hb n hn U (hu.trans hl) hsize _ hm C hc hcard

lemma rigidity_of_digit_budget {b : ℕ → ℕ}
    (hl : L ⊆ Y) (hq : (0 : G) ∈ Q) (hb : DigitBudget Y Q b)
    (hsize : Y.card ≤ L.card + b 12) :
    ∃ Z ⊆ L, Y.card ≤ Z.card + b 0 ∧ CountRigidity Y L Z Q := by
  exact trim_changes (changes_cost hl hq hb) (le_refl 12) (Subset.refl L) hsize
    (fun _ _ h => changes_size h.small_left h.small_right)

end

variable {A Y L Z X B : Finset G} {x y z a b c t : G} {p q r : Multiset G} {m n : ℕ}

/-- Test a multiple diagonal against an ordered pair. Only defective edges and fifth
occurrences can obstruct the two extremal tests. -/
theorem multiple_loop_count (A Y X B : Finset G) (hU : Uniform A 3 2)
    (hB_mem : (0 : G) ∈ B) (hsym : ∀ x ∈ B, -x ∈ B)
    (hX : X ⊆ Y) (hc : A ⊆ Y + Y + B)
    (hr : CountRigidity Y Y X (12 • B))
    (f : G → ℚ) (hf : Set.InjOn f ↑B)
    (hadd : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      a + b + c = x + y + z → f a + f b + f c = f x + f y + f z) :
    let M := X.filter fun a => 2 ≤ (A ∩ ({a + a} + B)).card
    let D := (X ×ˢ X).filter fun p => p.1 ≠ p.2 ∧ (A ∩ ({p.1 + p.2} + B)).card ≠ 1
    M.card * (X.card - 1) * (X.card - 2) ≤ 2 * Y.card ^ 2 + 3 * X.card * D.card := by
  intro M D
  have hm : M ⊆ X := filter_subset _ _
  rw [← triangle_count hm]
  apply count_exceptions hX hr hsym hm D
  intro a ha y hy z hz hay haz hyz hfst hsnd hother
  have hit {u v : G} (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) (hn : (u, v) ∉ D) :
      (fibre A B (u + v)).card = 1 :=
    Classical.byContradiction fun h => hn
      (mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hne, h⟩)
  exact bad_triangle hU hB_mem hsym hX hc hr f hf hadd (hm ha) hy hz hay haz
    (mem_filter.mp ha).2 (hit (hm ha) hy hay hfst) (hit (hm ha) hz haz hsnd) (hit hy hz hyz hother)

/-- The loss of two letters in the triangle test costs at most three more diagonals, since
there are at most `x` candidates to start with. -/
lemma few_large_diagonals {m x y d k : ℕ} (hm : m ≤ x) (hy : y ≤ 2 * x) (hd : d ≤ 4 * k * x)
    (h : m * (x - 1) * (x - 2) ≤ 2 * y ^ 2 + 3 * x * d) : m ≤ 11 + 12 * k := by
  by_cases hx : x ≤ 2
  · omega
  have hx_eq : (x - 1) + 1 = x := by omega
  have hx_eq' : (x - 2) + 2 = x := by omega
  have prod : x ^ 2 ≤ (x - 1) * (x - 2) + 3 * x := by
    nlinarith only [congrArg (fun n => n * (x - 1 + 1)) hx_eq',
      congrArg (fun n => x * n) hx_eq, hx_eq]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x ^ 2 by exact pow_pos (by omega) _)
  nlinarith only [h, Nat.mul_le_mul_left m prod, Nat.mul_le_mul_right x hm,
    Nat.mul_le_mul_left x hd, Nat.pow_le_pow_left hy 2]

/-- An almost full rigid square with occupied loops has singleton loops except for a number
controlled by its degree and area errors. -/
lemma singleton_diagonals (hU : Uniform A 3 2)
    (hB_mem : (0 : G) ∈ B) (hs : ∀ x ∈ B, -x ∈ B)
    (hX : X ⊆ Y) (hc : A ⊆ Y + Y + B)
    (hr : CountRigidity Y Y X (12 • B))
    (f : G → ℚ) (hf : Set.InjOn f ↑B)
    (hadd : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      a + b + c = x + y + z → f a + f b + f c = f x + f y + f z)
    (k : ℕ) (hy : Y.card ≤ 2 * X.card) (ha : 2 * A.card ≤ X.card ^ 2 + k * X.card)
    (hd : ∀ x ∈ X, X.card ≤ (occupied A B X x).card + k)
    (hl : ∀ x ∈ X, x ∈ occupied A B X x) :
    ∃ L ⊆ X, X.card ≤ L.card + (11 + 12 * k) ∧ ∀ x ∈ L,
      (fibre A B (x + x)).card = 1 := by
  let M := X.filter fun x => 2 ≤ (fibre A B (x + x)).card
  let D := (X ×ˢ X).filter fun p => p.1 ≠ p.2 ∧ (fibre A B (p.1+p.2)).card ≠ 1
  have hb : D.card ≤ 4 * k * X.card := by
    have ht := sum_le_sum hd
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at ht
    have hδ := defect_bound (A := A) hB_mem hs hX hr
    change D.card + _ ≤ _ at hδ
    linarith only [hδ, ha, ht]
  have hm : M ⊆ X := filter_subset _ _
  have hM := few_large_diagonals (card_le_card hm) hy hb
    (multiple_loop_count A Y X B hU hB_mem hs hX hc hr f hf hadd)
  refine ⟨X \ M, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset hm]
    omega
  intro x hx
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  have hp : 0 < (fibre A B (x + x)).card := card_pos.mpr (mem_filter.mp (hl x hx)).2
  have hlt : ¬ 2 ≤ (fibre A B (x + x)).card := fun h => hn (mem_filter.mpr ⟨hx, h⟩)
  omega

/-! ## An occupied split -/

lemma core_split (W K I J : Finset G) [DecidableRel (IsSplitCorePair W K J)] :
    coreSumset (W ∪ K ∪ I ∪ J) (IsSplitCorePair W K J) ⊆
      (W + (W ∪ K ∪ I ∪ J)) ∪ (K + (K ∪ J)) := by
  intro a ha
  obtain ⟨⟨x, y⟩, hm, rfl⟩ := mem_image.mp ha
  obtain ⟨hm, he⟩ := mem_filter.mp hm
  obtain ⟨hx, hy⟩ := mem_product.mp hm
  change x+y ∈ _
  rcases he with h | h | ⟨h, hu, hv⟩
  · exact mem_union_left _ (add_mem_add h hy)
  · rw [add_comm x y]
    exact mem_union_left _ (add_mem_add h hx)
  · rcases h with h | h
    · exact mem_union_right _ (add_mem_add h (mem_union.mpr hv))
    · rw [add_comm x y]
      exact mem_union_right _ (add_mem_add h (mem_union.mpr hu))

/-- The occupied split with the small second core excluded. -/
theorem occupied_split_cover :
    ∃ P₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P₀ ≤ (Nat.card G).minFac →
      let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
      ∀ (A X D : Finset G) (t : ℕ), A.Nonempty → Uniform A 3 2 →
        (A.card : ℝ) ≤ T ^ 2 →
        let s := Real.sqrt (A.card : ℝ)
        let z := (Real.log s) ^ ((3 : ℝ) / 5)
        1 ≤ t → (X.card : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) →
        (D.card : ℝ) ≤ s * Real.exp (-14 * z) →
        Real.log (t : ℝ) ≤ Real.exp (3.5 * z) →
        A ⊆ X + X + signedBall t D →
        ∃ (W K I J F : Finset G) (r d₁ d₂ Δ : ℕ),
          let H := W ∪ K ∪ I ∪ J
          let E := signedBall r F
          let loss := (d₁ : ℝ) + s ^ (0.999 : ℝ)
          (0 : G) ∈ W ∧ Disjoint K J ∧ H.card ≤ X.card + 1 ∧
          d₁ ≤ d₂ ∧ d₁ ≤ W.card ∧ W.card ≤ d₁ + 1 ∧ K.card ≤ d₂ ∧
          ((W ∪ K).card : ℝ) ≤ 2.001 * s ∧ (Δ : ℝ) ≤ s ^ (0.017 : ℝ) ∧
          (10 : ℝ) ^ (-7 : ℤ) * s ≤ d₂ ∧ (d₂ : ℝ) ≤ K.card + loss ∧
          I.card * (d₁ - Δ) ≤ 2 * A.card ∧
          (K ∪ J).card * (d₂ - Δ) ≤ 2 * A.card ∧
          1 ≤ r ∧ (F.card : ℝ) ≤ s * Real.exp (-13 * z) ∧
          Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * z) ∧
          A ⊆ ((W + H) ∪ (K + (K ∪ J))) + E ∧
          (∀ v ∈ K ∪ J, (d₂ : ℝ) ≤ (occupied A E (K ∪ J) v).card + loss) ∧
          (∀ v ∈ J, (d₂ : ℝ) ≤ (occupied A E K v).card + loss) := by
  obtain ⟨P, step⟩ := split_with_degrees
  let N := ⌈Real.exp ((10 : ℝ) ^ (25 : ℕ))⌉₊
  refine ⟨max P (2 ^ (7 * N ^ 2 + 30) + 1), ?_⟩
  intro G _ _ _ hG hp T A X D t hA hU ht s z ht' hx hd hl hc
  obtain ⟨W, K, I, J, F, r, d₁, d₂, Δ, hzero, hr, hd₁, hw, hk, _, _, hΔ, hwk, hi, hj,
    hiX, hjX, hcov, hF, _, hlog, _, hdis, hh, hwd, hkj, hb, hu, hv⟩ :=
    step G hG (max_le_iff.mp hp).1 A X D t hA hU ht ht' hx hd hl hc
  have hlarge : Real.exp ((10 : ℝ) ^ (25 : ℕ)) ≤ s := by
    have hp' := (max_le_iff.mp hp).2.trans
      (minFac_le_two_pow_of_uniform_three hA hU)
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_succ_le hp')
    refine le_trans (b := (N : ℝ)) (Nat.le_ceil _) ?_
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast (show N ^ 2 ≤ A.card by omega)
  have hX : (X.card : ℝ) ≤ s ^ ((101 : ℝ)/100) :=
    hx.trans (Real.rpow_le_rpow_of_exponent_le
      (largeScaleBounds_of_exp_le hlarge).hs_gt1.le (by norm_num))
  have hlow := le_of_not_gt (small_two_core_impossible
    hA hU ht hlarge hd₁ hw hk hΔ hi hj ((Nat.cast_le.mpr hiX).trans hX)
      ((Nat.cast_le.mpr hjX).trans hX) hF hlog hcov)
  let _ : DecidableRel (IsSplitCorePair W K J) := Classical.decRel _
  exact ⟨W, K, I, J, F, r, d₁, d₂, Δ, hzero, hdis, hh, hd₁, hwd, hw, hk, hwk,
    by convert hΔ using 2; norm_num,
    hlow, hb, hi, hkj, hr, hF, hlog, hcov.trans (add_subset_add_right (core_split W K I J)),
      hu, hv⟩

/-! ## Projecting the remaining fine slots -/

variable {V I H W E P P₁ : Finset G} {l : G → G} {i w g : G}

attribute [local irreducible] Cost2 cost2Ball

/-- A cover by two letters of `Y` and an error in `B`. On the diagonal of each
letter in `L` the fibre consists of the single point specified by `l`. -/
structure LoopCover (A V W E P Y L B : Finset G) (l : G → G) : Prop where
  base : (0 : G) ∈ B
  neg : ∀ x ∈ B, -x ∈ B
  column : W + cost2Ball E P 100 ⊆ B
  letters : V ⊆ Y + B
  cover : A ⊆ Y + Y + B
  loop : ∀ b ∈ L, fibre A B (b+b) = {l b}

/-- Expanding a subword uses each original point at most once. A second copy of a letter in a
single slot charges a loop at that letter. -/
def Expanded (Y L B : Finset G) (l : G → G) (p s : Multiset G) : Prop :=
  ∃ r : Multiset G, r.card ≤ 2 * s.card ∧ (∀ c ∈ r, c ∈ Y) ∧
    s.sum - r.sum ∈ (2 * s.card) • B ∧
    ∀ b ∈ L, r.count b ≤ s.card + p.count (l b)

/-- Keep the row match and every possible subword, including repeated slots. -/
def FineWord (V H E Y L B : Finset G) (l : G → G) (p s : Multiset G) : Prop :=
  s.card = 2 * p.card ∧ (∀ a ∈ s, a ∈ H) ∧ p.sum - s.sum ∈ p.card • E ∧
    (∀ a ∈ s, a ∉ V → ∃ u ∈ p, u - a ∈ B) ∧
    ∀ t ≤ s, Expanded Y L B l p t

variable {s u : Multiset G}
lemma one_error (h : x ∈ B) : x ∈ (1 : ℕ) • B := by simpa

/-- Adding an error from the original pool to a column stays in the new error set. -/
lemma column_add_error_mem (hE : (0 : G) ∈ E) (C : LoopCover A V W E P Y L B l)
    (hw : w ∈ W) (he : x ∈ E) : w+x ∈ B := by
  exact C.column (add_mem_add hw
    (mem_cost2Ball_iff.mpr ((base_cost (P := P) he).up hE Subset.rfl (by decide))))

lemma expand_nil (p : Multiset G) : Expanded Y L B l p 0 := by
  exact ⟨0, by simp, by simp, by simp, by simp⟩

lemma expand_add (h : Expanded Y L B l p s) (k : Expanded Y L B l q u) :
    Expanded Y L B l (p + q) (s+u) := by
  obtain ⟨r, hr, hs, he, hc⟩ := h
  obtain ⟨r', hr', hs', he', hc'⟩ := k
  refine ⟨r+r', by simp only [Multiset.card_add]; omega, ?_, ?_, ?_⟩
  · exact fun c h => (Multiset.mem_add.mp h).elim (hs c) (hs' c)
  · rw [Multiset.sum_add, Multiset.sum_add, Multiset.card_add, mul_add, add_sub_add_comm]
    exact sum_error he he'
  · intro b hb
    rw [Multiset.count_add, Multiset.count_add, Multiset.card_add]
    have := hc b hb
    have := hc' b hb
    omega

lemma expand_letter (C : LoopCover A V W E P Y L B l) (hx : x ∈ V) :
    Expanded Y L B l 0 {x} := by
  obtain ⟨y, hy, e, he, rfl⟩ := mem_add.mp (C.letters hx)
  refine ⟨{y}, by simp, by simp [hy], ?_, ?_⟩
  · simp only [Multiset.sum_singleton, add_sub_cancel_left, Multiset.card_singleton, mul_one]
    exact nsmul_subset_nsmul_of_zero C.base (by decide : 1 ≤ 2) (one_error he)
  · intro b _
    simpa using Multiset.count_le_card b ({y} : Multiset G)

lemma expand_charge (C : LoopCover A V W E P Y L B l) (hx : x ∈ A) (he : x - a ∈ B) :
    Expanded Y L B l {x} {a} := by
  obtain ⟨r, hr⟩ := covers_pair C.cover hx
  refine ⟨r, by simp [hr.size], hr.letters, ?_, ?_⟩
  · have e := sub_error C.neg (one_error hr.error) (one_error he)
    rw [sub_sub_sub_cancel_left] at e
    simpa only [Multiset.sum_singleton, Multiset.card_singleton, mul_one] using e
  · intro b hb
    by_cases h : 2 ≤ r.count b
    · have eq := double_of_count hr.size.le h
      have hl : x ∈ fibre A B (b+b) := mem_fibre.mpr ⟨hx, by simpa [eq] using hr.error⟩
      rw [C.loop b hb, mem_singleton] at hl
      simp [eq, hl]
    · simp only [Multiset.card_singleton]
      omega

lemma append_fine (h : FineWord V H E Y L B l p s) (k : FineWord V H E Y L B l q u) :
    FineWord V H E Y L B l (p + q) (s+u) := by
  obtain ⟨hfst, hsnd, hother, hlast, hextra⟩ := h
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := k
  refine ⟨by simp only [Multiset.card_add]; omega, ?_, ?_, ?_, ?_⟩
  · exact fun c hc => (Multiset.mem_add.mp hc).elim (hsnd c) (k₂ c)
  · rw [Multiset.sum_add, Multiset.sum_add, Multiset.card_add, add_sub_add_comm]
    exact sum_error hother k₃
  · intro v hv hV
    rcases Multiset.mem_add.mp hv with hv | hv
    · obtain ⟨t, ht, he⟩ := hlast v hv hV
      exact ⟨t, Multiset.mem_add.mpr (.inl ht), he⟩
    obtain ⟨t, ht, he⟩ := k₄ v hv hV
    exact ⟨t, Multiset.mem_add.mpr (.inr ht), he⟩
  · intro t ht
    rw [← Multiset.sub_add_inter t u]
    exact expand_add (hextra _ (Multiset.sub_le_iff_le_add.mpr ht))
      (k₅ _ Multiset.inter_le_right)

lemma expand_pair (C : LoopCover A V W E P Y L B l) (hx : x ∈ A)
    (hb : b ∈ V) (ha : a ∈ V ∨ x - a ∈ B) :
    ∀ t ≤ ({a, b} : Multiset G), Expanded Y L B l {x} t := by
  intro t ht
  have e₁ : Expanded Y L B l {x} (t - {b}) := by
    have h : t - {b} ≤ ({a} : Multiset G) := Multiset.sub_le_iff_le_add.mpr ht
    rcases Multiset.le_singleton.mp h with h | h <;> rw [h]
    · exact expand_nil _
    rcases ha with hv | he
    · simpa using expand_add (expand_letter C hv) (expand_nil (Y := Y) (L := L)
        (B := B) (l := l) {x})
    exact expand_charge C hx he
  have e₂ : Expanded Y L B l 0 (t ∩ {b}) := by
    rcases Multiset.le_singleton.mp (Multiset.inter_le_right (s := t) (t := {b})) with h | h
    · rw [h]; exact expand_nil _
    · rw [h]; exact expand_letter C hb
  simpa only [add_zero, Multiset.sub_add_inter] using expand_add e₁ e₂

lemma fine_cover (hE : (0 : G) ∈ E) (C : LoopCover A V W E P Y L B l)
    (hW : W ⊆ V) (hc : A ⊆ ((V + V) ∪ (I + W)) + E)
    (hp : ∀ x ∈ p, x ∈ A) : ∃ s, FineWord V (V ∪ I) E Y L B l p s := by
  induction p using Multiset.induction_on with
  | empty =>
    refine ⟨0, by simp, by simp, by simp, by simp, ?_⟩
    intro t ht
    rw [le_antisymm ht (Multiset.zero_le t)]
    exact expand_nil _
  | @cons x p ih =>
    have hx := hp x (by simp)
    obtain ⟨s, hs⟩ := ih (fun a ha => hp a (Multiset.mem_cons_of_mem ha))
    obtain ⟨d, hd, e, he, rfl⟩ := mem_add.mp (hc hx)
    obtain ⟨a, ha, b, hb, hd, hrow⟩ : ∃ a ∈ V ∪ I, ∃ b ∈ V, d = a+b ∧
        (a ∈ V ∨ d+e-a ∈ B) := by
      rcases mem_union.mp hd with hd | hd
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hd
        exact ⟨a, mem_union_left _ ha, b, hb, rfl, .inl ha⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hd
      exact ⟨a, mem_union_right _ ha, b, hW hb, rfl,
        .inr (by rw [add_assoc, add_sub_cancel_left]; exact column_add_error_mem hE C hb he)⟩
    subst d
    have h : FineWord V (V ∪ I) E Y L B l {a+b+e} {a, b} := by
      refine ⟨by simp, by simp [mem_union.mp ha, hb], ?_, ?_, expand_pair C hx hb hrow⟩
      · simpa
      · intro y hy hy'
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact ⟨_, Multiset.mem_singleton_self _, hrow.resolve_left hy'⟩
        exact (hy' ((Multiset.mem_singleton.mp hy).symm ▸ hb)).elim
    exact ⟨_, append_fine h hs⟩

lemma expand_points (C : LoopCover A V W E P Y L B l) (hp : ∀ x ∈ p, x ∈ A) :
    Expanded Y L B l p p := by
  induction p using Multiset.induction_on with
  | empty => exact expand_nil _
  | @cons x p ih =>
    exact expand_add (expand_charge C (hp x (by simp)) (a := x) (by simpa using C.base))
      (ih fun a ha => hp a (Multiset.mem_cons_of_mem ha))

/-- Membership at a given error radius, kept opaque to tactical reduction. -/
def Within (B : Finset G) (n : ℕ) (x : G) := x ∈ n • B

lemma Within.of_mem (hB_mem : (0 : G) ∈ B) (h : m ≤ n) (hx : x ∈ m • B) : Within B n x :=
  nsmul_subset_nsmul_of_zero hB_mem h hx

attribute [local irreducible] Within

variable {T S R : Finset G} {d c : ℕ}

/-- Each representation of `t + g` by at most three points admits a short approximation to `g`
on the alphabet `Y`, with a multiplicity bound on `L`. -/
def ShiftTest (A Y L B : Finset G) (l : G → G) (g t : G) : Prop :=
  ∀ p : Multiset G, p.card ≤ 3 → (∀ x ∈ p, x ∈ A) → p.sum = t+g →
    ∃ r : Multiset G, r.card ≤ 2 * (2*p.card - 3) ∧ (∀ c ∈ r, c ∈ Y) ∧
      Within B 100 (g - r.sum) ∧
      ∀ b ∈ L, r.count b ≤ 2*p.card - 3 + p.count (l b)

/-- Successful matching, with the exceptional set already excluded. -/
def ShiftMatching (H E P Q : Finset G) (n : ℕ) (g y : G) : Prop :=
  ∀ s : Multiset G, s.card ≤ 6 → (∀ a ∈ s, a ∈ H) → Cost2 E P n (g+y-s.sum) →
    (∃ a ∈ s, Cost2 E Q (2*n+7) (y-a)) ∨
    ∃ w ≤ s, w.card + 2 ≤ s.card ∧ Cost2 E Q (2*n+7) (g-w.sum)

lemma coarse_cost (C : LoopCover A V W E P Y L B l) (hW : (0 : G) ∈ W)
    (hE : (0 : G) ∈ E) (hP : P₁ ⊆ P) (hn : n ≤ 100) (he : Cost2 E P₁ n x) : x ∈ B := by
  have hx := C.column (add_mem_add hW (mem_cost2Ball_iff.mpr (he.up hE hP hn)))
  simpa using hx

lemma after_column (he : (0 : G) ∈ E) (hs : ∀ x ∈ E, -x ∈ E)
    (hP₁_sub : P₁ ⊆ P) (test : ShiftMatching H E P₁ P 25 g w)
    (hu : u.card ≤ 4) (hm : ∀ x ∈ u, x ∈ H) (herr : Cost2 E P₁ 19 (g + w - u.sum)) :
    ∃ v ≤ u, v.card + 1 ≤ u.card ∧ Cost2 E P 100 (g-v.sum) := by
  rcases test u (by omega) hm (herr.up he Subset.rfl (by decide)) with
    ⟨a, ha, e⟩ | ⟨v, hv, hl, e⟩
  · obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem ha
    refine ⟨v, Multiset.le_cons_self _ _, by simp, ?_⟩
    have er := ((herr.up he hP₁_sub le_rfl).minus hs e).up he Subset.rfl (by decide :
      19 + 57 ≤ 100)
    convert er using 1
    rw [Multiset.sum_cons]
    abel
  · exact ⟨v, hv, by omega, e.up he Subset.rfl (by decide)⟩

lemma project_shift (hE : (0 : G) ∈ E) (hs : ∀ x ∈ E, -x ∈ E)
    (C : LoopCover A V W E P Y L B l) (hW : W ⊆ V) (hz : (0 : G) ∈ W)
    (hc : A ⊆ ((V + V) ∪ (I + W)) + E) (hP₁_sub : P₁ ⊆ P) (hw : w ∈
      W) (ht : t - (i + w) ∈ E)
    (hfar : i ∉ V + cost2Ball E P 100)
    (row : ShiftMatching (V ∪ I) E ∅ P₁ 6 (g + w) i)
      (col : ShiftMatching (V ∪ I) E P₁ P 25 g w) :
    ShiftTest A Y L B l g t := by
  intro p hp hm heq
  obtain ⟨s, hcard, hlet, herr, hrow, hexp⟩ := fine_cover hE C hW hc hm
  have hcost : Cost2 E ∅ p.card (p.sum-s.sum) := by
    rw [Cost2]
    simpa using add_mem_add herr (zero_mem_signedBall _ ∅)
  have hin : Cost2 E ∅ 6 (g + w+i-s.sum) := by
    have e := (hcost.minus hs (base_cost ht)).up hE Subset.rfl (show p.card + 1 ≤ 6 by omega)
    convert e using 1
    rw [heq]
    abel
  rcases row s (by omega) hlet hin with ⟨a, ha, ea⟩ | ⟨u, hu, hu', eu⟩
  · have hn : a ∉ V := fun h => hfar (mem_add.mpr ⟨a, h, _,
      mem_cost2Ball_iff.mpr (ea.up hE hP₁_sub (by decide)), by abel⟩)
    obtain ⟨x, hx, ex⟩ := hrow a ha hn
    have ei := coarse_cost C hz hE hP₁_sub (by decide) ea
    have ew := column_add_error_mem hE C hw ht
    obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem hx
    obtain ⟨r, hr, hrY, er, counts⟩ :=
      expand_points C (p := q) (fun b hb => hm b (Multiset.mem_cons_of_mem hb))
    rw [Multiset.card_cons] at hp ⊢
    refine ⟨r, by omega, hrY, ?_, ?_⟩
    · have e := sum_error (sub_error C.neg (sub_error C.neg (one_error ex)
        (one_error ei)) (one_error ew)) er
      have bound : 1 + 1 + 1 + 2*q.card ≤ 100 := by omega
      have grow := Within.of_mem C.base bound e
      clear e
      rw [Multiset.sum_cons] at heq
      convert grow using 1
      rw [show g = x+q.sum-t by rw [heq]; abel]
      abel
    · intro b hb
      have := counts b hb
      have := Multiset.count_le_of_le (l b) (Multiset.le_cons_self q x)
      omega
  · obtain ⟨v, hv, hlen, ev⟩ := after_column hE hs hP₁_sub col (by omega)
      (fun x hx => hlet x (Multiset.mem_of_le hu hx)) eu
    obtain ⟨r, hr, hrY, er, counts⟩ := hexp _ (hv.trans hu)
    refine ⟨r, by omega, hrY, ?_, fun b hb => by have := counts b hb; omega⟩
    have e := sum_error (one_error (coarse_cost C hz hE Subset.rfl le_rfl ev)) er
    rw [sub_add_sub_cancel] at e
    have bound : 1 + 2*v.card ≤ 100 := by omega
    have grow := Within.of_mem C.base bound e
    exact grow

lemma collect_matches (he : (0 : G) ∈ E)
    (h : ∀ k ≤ 6, Matches 6 H E P₁ P n m k g) (hn : n ≤ 25) :
    ∃ X : Finset G, X.card ≤ 7 * (2*m + 1)^6 ∧
      ∀ y ∈ H, y ∉ X + cost2Ball E P 100 → ShiftMatching H E P₁ P n g y := by
  classical
  unfold Matches at h
  choose! X sz go using h
  refine ⟨(range 7).biUnion X, ?_, ?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _k ∈ range 7, (2*m+1)^6 := by
        apply sum_le_sum
        intro k hk
        have hk' : k ≤ 6 := Nat.le_of_lt_succ (mem_range.mp hk)
        exact (sz k hk').trans (Nat.pow_le_pow_right (by omega) hk')
      _ = _ := by simp
  · intro y hy hn' s hs hm e
    rcases go s.card hs y hy s rfl hm e with ⟨x, hx, he'⟩ | ok
    · have hx' := mem_biUnion.mpr ⟨s.card, mem_range.mpr (Nat.lt_succ_of_le hs), hx⟩
      exact (hn' (mem_add.mpr ⟨_, hx', _, mem_cost2Ball_iff.mpr
        (he'.up he Subset.rfl (by omega)), by abel⟩)).elim
    exact ok

lemma mark_shifts {q : ℕ}
    (he : (0 : G) ∈ E) (hs : ∀ x ∈ E, -x ∈ E)
    (hz : (0 : G) ∈ H) (pc : 0 < c) (pd : 0 < d)
    (hc : H.card ≤ c * d) (hq : (T - (6 : ℕ) • H).card * d ^ 7 < 4 ^ q) :
    ∃ P Q : Finset G, P.card ≤ 28*q*c ∧ Q ⊆ P ∧
      ∀ g ∈ T, ∃ X R : Finset G, X.card ≤ 7*(2*(7*d ^ 7)+1)^6 ∧
        R.card ≤ 7*(2*(7*d ^ 7)+1)^6 ∧
        (∀ y ∈ H, y ∉ X + cost2Ball E P 100 → ShiftMatching H E ∅ Q 6 g y) ∧
        (∀ y ∈ H, y ∉ R + cost2Ball E P 100 → ShiftMatching H E Q P 25 g y) := by
  obtain ⟨Q, hQ, hfst⟩ := matching 6 H T E ∅ (r := 6) he hs hz hc pc pd hq
  rw [empty_union] at hfst
  obtain ⟨D, hD, hsnd⟩ := matching 6 H T E Q (r := 25) he hs hz hc pc pd hq
  refine ⟨Q ∪ D, Q, ?_, subset_union_left, ?_⟩
  · apply (card_union_le _ _).trans
    exact (Nat.add_le_add hQ hD).trans (by apply le_of_eq; ring)
  intro g hg
  obtain ⟨X, hX, hit⟩ := collect_matches he (hfst g hg) (by decide)
  obtain ⟨R, hR, test⟩ := collect_matches he (hsnd g hg) (by decide)
  refine ⟨X, R, hX, hR, ?_, test⟩
  intro y hy hn
  refine hit y hy (fun h => hn ?_)
  obtain ⟨x, hx, z, hz', e⟩ := mem_add.mp h
  exact mem_add.mpr ⟨x, hx, z, mem_cost2Ball_iff.mpr
    ((mem_cost2Ball_iff.mp hz').up he subset_union_left le_rfl), e⟩

lemma cheap_union {α : Type*} (U : Finset α) (X : α → Finset G) (f : α → G)
    (h : ∀ i ∈ U, (X i).card ≤ n) :
    (U.biUnion fun i => (X i).image (· + f i)).card ≤ U.card * n := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := U) (g := fun _ => n)
    (fun i hi => (card_image_le (f := (· + f i)) (s := X i)).trans (h i hi))

lemma charge_close (hx : x ∈ T) (he : y ∈ E)
    (hz : Cost2 E P 100 z) : x+z+y ∈ T + cost2Ball E P 101 := by
  rw [add_assoc]
  exact add_mem_add hx (mem_cost2Ball_iff.mpr (hz.plus (base_cost he)))

/-- The marks depend only on the first cover. Charge exceptional rows with their actual column
and exceptional columns with their actual row. -/
lemma charge_wing {q : ℕ} (hW : W ⊆ V) (hz : (0 : G) ∈ W)
    (hE : (0 : G) ∈ E) (hs : ∀ x ∈ E, -x ∈ E)
    (hc : A ⊆ ((V + V) ∪ (I + W)) + E) (pc : 0 < c) (pd : 0 < d)
    (hsize : (V ∪ I).card ≤ c * d) (hq : (T - (6 : ℕ) • (V ∪ I)).card * d ^ 7 < 4 ^ q) :
    ∃ P : Finset G, P.card ≤ 28*q*c ∧
    ∀ Y L B l, LoopCover A V W E P Y L B l →
    ∀ S : Finset G, S.card ≤ 5 → S ⊆ T → S + W ⊆ T →
    ∃ J : Finset G, J.card ≤ 35 * (2 * (7 * d ^ 7) + 1) ^ 6 * (I.card + W.card) ∧
    ∀ t ∈ A, t ∉ ((V + V) ∪ J) + cost2Ball E P 101 →
      ∀ g ∈ S, ShiftTest A Y L B l g t := by
  classical
  have hw : W ⊆ V ∪ I := hW.trans subset_union_left
  obtain ⟨P, Q, hP, hQ, pass⟩ := mark_shifts hE hs (hw hz) pc pd hsize hq
  refine ⟨P, hP, ?_⟩
  intro Y L B l C S hS hST hSW
  choose! X R hX hR row col using pass
  let J₁ := (S ×ˢ W).biUnion fun v => (X (v.1 + v.2)).image (· + v.2)
  let J₂ := (S ×ˢ I).biUnion fun v => (R v.1).image (· + v.2)
  let J := J₁ ∪ J₂
  refine ⟨J, ?_, ?_⟩
  · have hx : J₁.card ≤ (S ×ˢ W).card * (7*(2*(7*d ^ 7)+1)^6) :=
      cheap_union (S ×ˢ W) (n := 7*(2*(7*d ^ 7)+1)^6) (fun v => X (v.1 + v.2)) Prod.snd
        (fun v hv => hX _ (hSW (add_mem_add (mem_product.mp hv).1 (mem_product.mp hv).2)))
    have hr : J₂.card ≤ (S ×ˢ I).card * (7*(2*(7*d ^ 7)+1)^6) :=
      cheap_union (S ×ˢ I) (n := 7*(2*(7*d ^ 7)+1)^6) (fun v => R v.1) Prod.snd
        (fun v hv => hR _ (hST (mem_product.mp hv).1))
    rw [card_product] at hx hr
    refine (card_union_le _ _).trans ((Nat.add_le_add hx hr).trans ?_)
    calc
      _ = S.card * (7*(2*(7*d ^ 7)+1)^6*(I.card + W.card)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ hS).trans (by apply le_of_eq; ring)
  intro t ht hfar g hg
  obtain ⟨u, hu, e, he, rfl⟩ := mem_add.mp (hc ht)
  have avoid {x z : G} (hx : x ∈ V+V ∪ J) (hz : z ∈ cost2Ball E P 100) (eq : x+z = u) :
      False := hfar (by rw [← eq]; exact charge_close hx he (mem_cost2Ball_iff.mp hz))
  rcases mem_union.mp hu with hu | hu
  · exact (avoid (mem_union_left _ hu) (zero_mem_cost2Ball hE P _) (add_zero u)).elim
  obtain ⟨i, hi, w, hw', eq⟩ := mem_add.mp hu
  have htest : i ∉ V + cost2Ball E P 100 := by
    intro h
    obtain ⟨v, hv, z, hz', rfl⟩ := mem_add.mp h
    exact avoid (mem_union_left _ (add_mem_add hv (hW hw'))) hz' (by rw [← eq]; abel)
  apply project_shift hE hs C hW hz hc hQ hw' (by rw [eq]; simpa) htest
  · refine row _ (hSW (add_mem_add hg hw')) i (mem_union_right _ hi) ?_
    intro h
    obtain ⟨x, hx, z, hz', rfl⟩ := mem_add.mp h
    have hx' : x+w ∈ J₁ := mem_biUnion.mpr
      ⟨(g, w), mem_product.mpr ⟨hg, hw'⟩, mem_image.mpr ⟨x, hx, rfl⟩⟩
    exact avoid (mem_union_right _ (mem_union_left _ hx')) hz' (by rw [← eq]; abel)
  · refine col _ (hST hg) w (hw hw') ?_
    intro h
    obtain ⟨x, hx, z, hz', rfl⟩ := mem_add.mp h
    have hx' : x+i ∈ J₂ := mem_biUnion.mpr
      ⟨(g, i), mem_product.mpr ⟨hg, hi⟩, mem_image.mpr ⟨x, hx, rfl⟩⟩
    exact avoid (mem_union_right _ (mem_union_right _ hx')) hz' (by rw [← eq]; abel)

lemma Within.mono (hB_mem : (0 : G) ∈ B) (h : m ≤ n) (hx : Within B m x) : Within B n x := by
  rw [Within] at hx
  exact Within.of_mem hB_mem h hx

lemma Within.sub (hs : ∀ x ∈ B, -x ∈ B) (hx : Within B m x) (hy : Within B n y) :
    Within B (m+n) (x-y) := by
  unfold Within at *
  exact sub_error hs hx hy

lemma Within.mem (hx : Within B n x) : x ∈ n • B := by rwa [Within] at hx

/-- The error from using a singleton loop `k` times lies in the `k`-fold error set. -/
lemma LoopCover.loop_error (C : LoopCover A V W E P Y L B l) (ha : a ∈ L) (k : ℕ) :
    Within B k (k • l a - (2*k) • a) := by
  have h := (mem_fibre.mp (show l a ∈ fibre A B (a + a) by simp [C.loop a ha])).2
  rw [Within, mul_comm, mul_smul, two_nsmul, ← smul_sub]
  rw [← Multiset.sum_replicate k (l a - (a + a))]
  exact multiset_sum_mem_nsmul (Multiset.card_replicate _ _)
    (fun _ hx => (Multiset.eq_of_mem_replicate hx).symm ▸ h)

/-- Short, fixed incidence test for a fifth occurrence. -/
def Hits (Y B : Finset G) (a b : G) : Prop :=
  ∃ c ∈ Y, Within B 1000 ((4 : ℕ) • a - (5 : ℕ) • b - c)

variable {k : ℕ}
lemma Within.rigid (hr : CountRigidity Y L Z (n • B)) (p q : Multiset G)
    (hp : p.card ≤ 6) (hq : q.card ≤ 6) (h : ∀ a ∈ p, a ∈ Y) (h' : ∀ a ∈ q, a ∈ Y)
    (he : Within B n (p.sum - q.sum)) :
    (∀ b ∈ L, p.count b ≤ q.count b + 4 ∧ q.count b ≤ p.count b + 4) →
    ∀ b ∈ Z, p.count b = q.count b := hr p q hp hq h h' (Within.mem he)

lemma short_counts (C : LoopCover A V W E P Y L B l)
    (hY : (0 : G) ∈ Y) (hz : Z ⊆ L) (hl : L ⊆ Y) (ha : a ∈ Z)
    (hr : CountRigidity Y L Z (10000 • B))
    (hk : k = 1 ∨ k = 2) (hc : r.card ≤ 2 * (2 * (k + 1) - 3))
    (hy : ∀ x ∈ r, x ∈ Y) (he : Within B 100 (k • l a - r.sum)) :
    r.count a = 2*k ∨ (k = 2 ∧
      ∃ b ∈ L, b ≠ a ∧ Hits Y B a b ∧ 5 ≤ r.count b) := by
  have er := Within.sub C.neg he (C.loop_error (hz ha) k)
  rw [sub_sub_sub_cancel_left] at er
  have hlen : r.card ≤ 6 := by rcases hk with rfl | rfl <;> omega
  by_cases h : ∃ b ∈ L, b ≠ a ∧ 5 ≤ r.count b
  · obtain ⟨b, hb, hn, hc'⟩ := h
    have hk' : k = 2 := by have := Multiset.count_le_card b r; omega
    subst k
    obtain ⟨c, hc'', eq⟩ := fifth_letter hlen hy hY hc'
    refine .inr ⟨rfl, b, hb, hn, ⟨c, hc'', ?_⟩, hc'⟩
    rw [eq, ← sub_sub] at er
    exact Within.mono C.base (by decide) er
  push Not at h
  have le : 2*k ≤ 4 := by omega
  have ht : ∀ x ∈ Multiset.replicate (2*k) a, x ∈ Y :=
    fun _ hx => (Multiset.eq_of_mem_replicate hx).symm ▸ hl (hz ha)
  have he' : Within B 10000 ((Multiset.replicate (2*k) a).sum-r.sum) := by
    rw [Multiset.sum_replicate]
    exact Within.mono C.base (by omega) er
  have counts : ∀ b ∈ L, (Multiset.replicate (2*k) a).count b ≤ r.count b + 4 ∧
      r.count b ≤ (Multiset.replicate (2*k) a).count b + 4 := by
    intro b hb
    rw [Multiset.count_replicate]
    split
    · have := Multiset.count_le_card b r
      omega
    · have := h b hb (by grind)
      omega
  have eq := Within.rigid hr (Multiset.replicate (2*k) a) r
    (by rw [Multiset.card_replicate]; omega) hlen ht hy
    he' counts a ha
  exact .inl (eq.symm.trans (Multiset.count_replicate_self _ _))

lemma different_loops (C : LoopCover A V W E P Y L B l)
    (hz : Z ⊆ L) (hl : L ⊆ Y) (ha : a ∈ Z)
    (hr : CountRigidity Y L Z (10000 • B)) (hb : b ∈ L) (hne : b ≠ a)
    (he : Within B 100 ((2 : ℕ) • l a - (2 : ℕ) • l b)) : False := by
  have e := Within.sub C.neg he (Within.sub C.neg (C.loop_error (hz ha) 2) (C.loop_error hb 2))
  have diff : Within B 10000 ((Multiset.replicate 4 a).sum - (Multiset.replicate 4 b).sum) := by
    rw [Multiset.sum_replicate, Multiset.sum_replicate]
    apply Within.mono C.base (show 100+(2+2) ≤ 10000 by decide)
    convert e using 1
    abel
  have eq := Within.rigid hr (Multiset.replicate 4 a) (Multiset.replicate 4 b)
    (by rw [Multiset.card_replicate]; decide)
    (by rw [Multiset.card_replicate]; decide) (by simp [hl (hz ha)]) (by simp [hl hb])
    diff (fun x _ => by rw [Multiset.count_replicate, Multiset.count_replicate]; grind)
    a ha
  rw [Multiset.count_replicate_self, Multiset.count_replicate, ite_eq_right hne] at eq
  contradiction

lemma force_loop (C : LoopCover A V W E P Y L B l)
    (hY : (0 : G) ∈ Y) (hz : Z ⊆ L) (hl : L ⊆ Y) (ha : a ∈ Z)
    (hr : CountRigidity Y L Z (10000 • B))
    (hk : k = 1 ∨ k = 2) (hp : p.card = k + 1) (hm : ∀ x ∈ p, x ∈ A)
    (he : p.sum = t + k • l a) (ht : ShiftTest A Y L B l (k • l a) t)
    (hf : ∀ b ∈ L, b ≠ a → Hits Y B a b →
      ShiftTest A Y L B l ((2 : ℕ) • l a - (2 : ℕ) • l b) t) :
    l a ∈ p := by
  obtain ⟨r, hc, hy, er, counts⟩ := ht p (by omega) hm he
  rw [hp] at hc counts
  rcases short_counts C hY hz hl ha hr hk hc hy er with eq | ⟨rfl, b, hb, hne, hit, hb'⟩
  · exact Multiset.count_pos.mp (by have := counts a (hz ha); omega)
  have htwo : 2 ≤ p.count (l b) := by have := counts b hb; omega
  obtain ⟨q, rfl⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp htwo)
  rw [Multiset.card_add, Multiset.card_replicate] at hp
  rw [Multiset.sum_add, Multiset.sum_replicate] at he
  have heq : q.sum = t + ((2 : ℕ) • l a - (2 : ℕ) • l b) := by
    rw [← add_sub_assoc, ← he]
    abel
  obtain ⟨v, hv, _, ev, _⟩ := hf b hb hne hit q (by omega)
    (fun x hx => hm x (Multiset.mem_add.mpr (.inr hx))) heq
  have he' := Multiset.card_eq_zero.mp (show v.card = 0 by omega)
  rw [he', Multiset.sum_zero, sub_zero] at ev
  exact (different_loops C hz hl ha hr hb hne ev).elim

lemma contradiction_of_tests (hU : Uniform A 3 2)
    (C : LoopCover A V W E P Y L B l)
    (hY : (0 : G) ∈ Y) (hz : Z ⊆ L) (hl : L ⊆ Y) (ha : a ∈ Z)
    (hr : CountRigidity Y L Z (10000 • B)) (ht : t ∈ A)
    (hfst : ShiftTest A Y L B l (l a) t)
    (hsnd : ShiftTest A Y L B l ((2 : ℕ) • l a) t)
    (hf : ∀ b ∈ L, b ≠ a → Hits Y B a b →
      ShiftTest A Y L B l ((2 : ℕ) • l a - (2 : ℕ) • l b) t) : False := by
  have hA := (mem_fibre.mp (show l a ∈ fibre A B (a + a) by simp [C.loop a (hz ha)])).1
  have hu : Uniform A 3 2 := hU
  obtain ⟨p, hne, hp, hm, he⟩ := hu.exists_ne_multiset
    (v := {l a, l a, t}) (by simp) (by simp [ht, hA])
  have e : p.sum = t + (2 : ℕ) • l a := by
    rw [he, two_nsmul]
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    abel
  have h := force_loop C hY hz hl ha hr (.inr rfl) hp hm e hsnd hf
  obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem h
  rw [Multiset.card_cons] at hp
  rw [Multiset.sum_cons, two_nsmul] at e
  have e' : q.sum = t + (1 : ℕ) • l a := by
    rw [one_nsmul]
    exact add_left_cancel (a := l a) (by rw [e]; abel)
  have h' := force_loop C hY hz hl ha hr (.inl rfl) (show q.card = 1 + 1 by omega)
    (fun x hx => hm x (Multiset.mem_cons_of_mem hx)) e' (by simpa) hf
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem h'
  rw [Multiset.card_cons] at hp
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
  rw [Multiset.sum_cons, Multiset.sum_singleton, one_nsmul, add_comm t] at e'
  rw [add_left_cancel e'] at hne
  exact hne rfl

lemma hit_column (hB_mem : (0 : G) ∈ B) (hs : ∀ x ∈ B, -x ∈ B)
    (hz : Z ⊆ Y) (hr : CountRigidity Y L Z (m • B))
    (h : n + n ≤ m) (b : G) (K : Finset G) (hk : K ⊆ Z)
    (he : ∀ a ∈ K, ∃ c ∈ Y, Within B n ((4 : ℕ) • a - (5 : ℕ) • b - c)) :
    K.card ≤ 3 := by
  have hrig : CountRigidity Y L Z (n • B - n • B) := by
    intro p q hp hq hleft hright e
    apply hr p q hp hq hleft hright
    obtain ⟨x, hx, y, hy, eq⟩ := mem_sub.mp e
    rw [← eq]
    exact nsmul_subset_nsmul_of_zero hB_mem h (sub_error hs hx hy)
  apply le_trans _ (fivefold_incidence_bound Y L Z (n • B) b hz hrig)
  refine card_le_card fun a ha => mem_filter.mpr ⟨hk ha, ?_⟩
  obtain ⟨c, hc, err⟩ := he a ha
  exact mem_add.mpr ⟨c, hc, _, err.mem, by abel⟩

lemma hit_small (hB_mem : (0 : G) ∈ B) (hs : ∀ x ∈ B, -x ∈ B)
    (hz : Z ⊆ L) (hl : L ⊆ Y) (hc : 3 * Y.card < 4 * Z.card)
    (hr : CountRigidity Y L Z (10000 • B)) :
    ∃ a ∈ Z, ∃ R : Finset G, R.card ≤ 3 ∧ ∀ b ∈ L, Hits Y B a b → b ∈ R := by
  classical
  let row (a : G) := L.filter (Hits Y B a)
  let col (b : G) := Z.filter fun a => Hits Y B a b
  have sum : ∑ a ∈ Z, (row a).card = ∑ b ∈ L, (col b).card := by
    simp only [row, col, card_filter]
    rw [sum_comm]
  have hsum : ∑ b ∈ L, (col b).card ≤ L.card * 3 := by
    have h (b : G) : (col b).card ≤ 3 := hit_column hB_mem hs (hz.trans hl) hr
      (by decide : 1000+1000 ≤ 10000) b _ (filter_subset _ _) fun _ ha => (mem_filter.mp ha).2
    simpa using sum_le_sum (s := L) (g := fun _ => 3) fun b _ => h b
  by_cases he : ∃ a ∈ Z, (row a).card ≤ 3
  · obtain ⟨a, ha, h⟩ := he
    exact ⟨a, ha, row a, h, fun b hb hh => mem_filter.mpr ⟨hb, hh⟩⟩
  push Not at he
  have lower : Z.card * 4 ≤ ∑ a ∈ Z, (row a).card := by
    simpa using (sum_le_sum (s := Z) (f := fun _ => 4) (g := fun a => (row a).card) he)
  have := card_le_card hl
  omega

/-- Two rounds of matching precede the choice of the second alphabet. A test outside the
exceptional centres would force a unique triple. -/
theorem sparse_wing_of_singleton_loops (A V I W E : Finset G)
    (hU : Uniform A 3 2) (hW : W ⊆ V) (hz : (0 : G) ∈ W)
    (hE : (0 : G) ∈ E) (hsym : ∀ x ∈ E, -x ∈ E)
    (hc : A ⊆ ((V + V) ∪ (I + W)) + E)
    (c d q : ℕ) (hcpos : 0 < c) (hdpos : 0 < d) (hsize : (V ∪ I).card ≤ c * d)
    (hq : let H := V ∪ I
          let S := H ∪ A ∪ -A
          ((5 : ℕ) • S - (6 : ℕ) • H).card * d ^ 7 < 4 ^ q) :
    ∃ P : Finset G, P.card ≤ 28 * q * c ∧
      ∀ (Y L Z B : Finset G), (0 : G) ∈ Y → Z ⊆ L → L ⊆ Y →
        3 * Y.card < 4 * Z.card →
        (0 : G) ∈ B → (∀ x ∈ B, -x ∈ B) → W + cost2Ball E P 100 ⊆ B →
        V ⊆ Y + B → A ⊆ Y + Y + B →
        (∀ b ∈ L, (A ∩ ({b + b} + B)).card = 1) →
        CountRigidity Y L Z (10000 • B) →
        ∃ J : Finset G, J.card ≤ 35 * (2 * (7 * d ^ 7) + 1) ^ 6 * (I.card + W.card) ∧
          A ⊆ ((V + V) ∪ J) + cost2Ball E P 101 := by
  classical
  let H := V ∪ I
  let U := H ∪ A ∪ -A
  let T := (5 : ℕ) • U
  obtain ⟨P, hP, charge⟩ := charge_wing (T := T) hW hz hE hsym hc hcpos hdpos hsize hq
  refine ⟨P, hP, ?_⟩
  intro Y L Z B hY hZ hL hlarge hb hs hcol hv ha hloop hr
  choose! l el using fun b h => card_eq_one.mp (hloop b h)
  have C : LoopCover A V W E P Y L B l := ⟨hb, hs, hcol, hv, ha, el⟩
  obtain ⟨a, haz, R, hR, hit⟩ := hit_small hb hs hZ hL hlarge hr
  let shift (b : G) := (2 : ℕ) • l a - (2 : ℕ) • l b
  let S := insert (l a) (insert ((2 : ℕ) • l a) ((R ∩ L).image shift))
  have size : S.card ≤ 5 := by
    have h : ((R ∩ L).image shift).card ≤ 3 :=
      card_image_le.trans ((card_le_card inter_subset_left).trans hR)
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ h)))
  have inH : W ⊆ U :=
    ((hW.trans subset_union_left).trans subset_union_left).trans subset_union_left
  have lp {b} (h : b ∈ L) : l b ∈ A :=
    (mem_fibre.mp (show l b ∈ fibre A B (b+b) by simp [C.loop b h])).1
  have hU0 := inH hz
  have inU : l a ∈ U := mem_union_left _ (mem_union_right _ (lp (hZ haz)))
  have twice {x : G} (h : x ∈ U) : (2 : ℕ) • x ∈ (2 : ℕ) • U := by
    rw [two_nsmul, two_nsmul]
    exact add_mem_add h h
  have four : S ⊆ (4 : ℕ) • U := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact nsmul_subset_nsmul_of_zero hU0 (by decide : 1 ≤ 4) (one_error inU)
    rcases mem_insert.mp hg with rfl | hg
    · exact nsmul_subset_nsmul_of_zero hU0 (by decide : 2 ≤ 4) (twice inU)
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hg
    have neg : -l b ∈ U := mem_union_right _ (neg_mem_neg (lp (mem_inter.mp hb').2))
    simpa only [shift, sub_eq_add_neg, smul_neg] using sum_error (twice inU) (twice neg)
  have hT : S ⊆ T := four.trans (nsmul_subset_nsmul_of_zero hU0 (by decide))
  have hTW : S + W ⊆ T := by
    rw [show T = (4 : ℕ) • U + U from succ_nsmul U 4]
    exact add_subset_add four inH
  obtain ⟨J, hJ, tests⟩ := charge Y L B l C S size hT hTW
  refine ⟨J, hJ, ?_⟩
  intro t ht
  by_contra hn
  have test := tests t ht hn
  refine contradiction_of_tests hU C hY hZ hL haz hr ht (test _ (mem_insert_self _ _))
    (test _ (mem_insert_of_mem (mem_insert_self _ _))) ?_
  intro b hb' _ hi
  exact test _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem shift
    (mem_inter.mpr ⟨hit b hb' hi, hb'⟩))))

variable {s : ℝ}
lemma abundant_singletons (hU : Uniform A 3 2)
    (hB_mem : (0 : G) ∈ B) (hs : ∀ x ∈ B, -x ∈ B) (hc : A ⊆ Y + Y + B)
    (f : G → ℚ) (hf : Set.InjOn f ↑B)
    (hadd : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      a + b + c = x + y + z → f a + f b + f c = f x + f y + f z)
    (h : Abundant A Y B) :
    ∃ L Z : Finset G, Z ⊆ L ∧ L ⊆ Y ∧ 3 * Y.card < 4 * Z.card ∧
      (∀ x ∈ L, (fibre A B (x + x)).card = 1) ∧ CountRigidity Y L Z (10000 • B) := by
  obtain ⟨R, b, b', hr, hsize, _, ha, ho, hb, hb', hcost, hmono, hsmall⟩ := h
  obtain ⟨X, hx, ht, hrig⟩ := rigidity_of_digit_budget hr (zero_mem_nsmul hB_mem) hb hsize
  have hX := hx.trans hr
  have hy : Y.card ≤ 2 * X.card := by omega
  have hr' : CountRigidity Y Y X (12 • B) :=
    restrict_rigidity hrig hr (nsmul_subset_nsmul_of_zero hB_mem (by decide))
  have harea : 2 * A.card ≤ X.card ^ 2 + 5 * b 0 * X.card := by
    nlinarith only [ha, Nat.mul_le_mul_left Y.card ht, Nat.mul_le_mul_left X.card ht,
      Nat.mul_le_mul_left (b 0) hy]
  have hd (x) (h : x ∈ X) : X.card ≤ (occupied A B X x).card + 5 * b 0 := by
    have := degree_after_deletion (A := A) (B := B) hX x
    have := (ho _ (hx h)).2
    omega
  have hl (x) (h : x ∈ X) : x ∈ occupied A B X x :=
    mem_filter.mpr ⟨h, (mem_filter.mp (ho _ (hx h)).1).2⟩
  obtain ⟨L, hL, hnum, hsingle⟩ := singleton_diagonals hU hB_mem hs hX hc hr' f hf hadd
    (5 * b 0) hy harea hd hl
  obtain ⟨Z, hZ, hz, hrig'⟩ := rigidity_of_digit_budget (hL.trans hX) (zero_mem_nsmul hB_mem)
    hb' (by omega)
  exact ⟨L, Z, hZ, hL.trans hX, by omega, hsingle, hrig'⟩

/-- The matching marks are fixed before the scored square is requested. -/
lemma linear_of_scored_cover {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A V I W F : Finset G} {C : ℝ} {r : ℕ} (eb : LargeScaleBounds s)
    (hs : s = Real.sqrt (A.card : ℝ)) (hA : A.Nonempty)
    (hlog : 1.6 * s < Real.log ((Nat.card G).minFac : ℝ)) (hU : Uniform A 3 2)
    (hF : (F.card : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hr : Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hcardW_mem : (0 : G) ∈ W) (hw : W ⊆ V) (hV : (V.card : ℝ) ≤ C * s)
    (hH : ((V ∪ I).card : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) + 1)
    (hc : A ⊆ ((V + V) ∪ (I + W)) + signedBall r F)
    (hsq : ∀ P : Finset G, (P.card : ℝ) ≤ s ^ (0.99991 : ℝ) →
      ScoredCover A V (W + cost2Ball (signedBall r F) P 100)) : LinearCoverAt A C := by
  have harea : s ^ 2 = (A.card : ℝ) := hs.symm ▸ Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨c, d, q, hcp, hdp, hcd, hq, hcost, hm⟩ := wing_scales eb harea hH
  have he : (0 : G) ∈ signedBall r F := zero_mem_radius_ball _ _
  have hneg : ∀ x ∈ signedBall r F, -x ∈ signedBall r F :=
    fun _ h => neg_mem_radius_ball h
  obtain ⟨P, hP, reduce⟩ :=
    sparse_wing_of_singleton_loops A V I W _ hU hw hcardW_mem he hneg hc c d q hcp hdp hcd hq
  have hp := (Nat.cast_le.mpr hP).trans hcost
  obtain ⟨Y, B, f, hy, hb, hs', hw', hv', hc', hf, hadd, hab⟩ := hsq P hp
  obtain ⟨L, Z, hz, hl, hlarge, hsng, hrig⟩ :=
    abundant_singletons hU hb hs' hc' f hf hadd hab
  obtain ⟨J, hj, hcov⟩ := reduce Y L Z B hy hz hl hlarge hb hs' hw' hv' hc' hsng hrig
  by_contra hbad
  have hmany := many_centres_at_radius eb hs hlog hU hF hr hbad V J P (hw hcardW_mem) hV
    (projection_budget eb harea hp).1
  apply (wing_centre_count eb hw hH hm hj).not_gt
  apply hmany
  apply hcov.trans
  apply add_subset_add_left
  intro a ha
  have := card_pos.mpr hA
  exact mem_cost2Ball_iff.mpr ((mem_cost2Ball_iff.mp ha).up he Subset.rfl (by omega))

open Filter

/-- The projected occupied pairs give a scored cover at the strict half-square cutoff. All
choices of depth and radius precede the group. -/
theorem scored_cover_of_projected :
    ∃ C : ℝ, 10 ^ 9 ≤ C ∧ ∃ P₀ : ℕ,
      ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
        1 < Nat.card G → P₀ ≤ (Nat.card G).minFac →
        ∀ A K J F M : Finset G, ∀ r t d Δ : ℕ, ∀ x : ℝ,
          let s := Real.sqrt (A.card : ℝ)
          let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
          A.Nonempty → Uniform A 3 2 →
          (A.card : ℝ) < (1 / 2 : ℝ) * T ^ 2 →
          s ^ (-(1 : ℝ) / 100) < x → x ≤ (10 : ℝ) ^ (-7 : ℤ) → C * x ≤ 2 →
          Projected A K J F M r t d Δ s x →
          ScoredCover A (K ∪ J) (cost2Ball (signedBall r F) M t) := by
  obtain ⟨ε, he, he', score⟩ := score_of_census
  obtain ⟨f, h, w⟩ := choose_window he
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((w.prepare he he').and w.arrange)
  obtain ⟨p, engine⟩ := eventually_large_scale_bounds
  let C := max (10 ^ 9) (2 * N)
  refine ⟨C, le_max_left _ _, max p (9 ^ h + 1), ?_⟩
  intro H _ _ _ _ hp A K J F M r t a Δ x s T ha hu ht hx _ hc proj
  obtain ⟨hp, hp'⟩ := max_le_iff.mp hp
  have harea : s ^ 2 = (A.card : ℝ) := Real.sq_sqrt (by positivity)
  have hs : (A.card : ℝ) ≤ T ^ 2 := by linarith only [ht, sq_nonneg T]
  obtain ⟨eb, _⟩ := engine H hp A ha hu hs
  have hlog := cutoff_log (s := s) (Nat.minFac_pos (Nat.card H)) (harea.trans_lt ht)
  obtain ⟨hy, hy', hys⟩ := inverse_scale eb.hs_gt1 hx hc (le_max_right _ _)
  obtain ⟨prepare, arrange⟩ := hN x⁻¹ hy
  let V := insert 0 K ∪ J
  let n := ⌈s⌉₊
  have hV : (0 : H) ∈ V := mem_union_left _ (mem_insert_self _ _)
  obtain ⟨c, d, q, l, b⟩ := arrange s eb hys V.card n rfl (proj.width eb harea)
  have hmarks : (M.card : ℝ) ≤ 7 * (x⁻¹)⁻¹ * s := by simpa only [inv_inv] using proj.marks
  obtain ⟨Y, E, S, F', P', r', t', g, B, _, hm, heq, vol, tests, bad, hscore, hdet⟩ :=
    prepare H A V F M n c d q l r t s eb hy' hu hp' hlog b hV proj.generators proj.radius
      hmarks (by simpa only [div_eq_mul_inv] using proj.cost)
  obtain ⟨hbase, he₀, he₁⟩ := projection_error F M r t
  obtain ⟨hd, hv⟩ := hm.contains hV hbase
  have hcov := hm.cover subset_union_left (proj.cover.trans (add_subset_add_left he₁))
  have sub : (insert 0 K).image g ⊆ Y :=
    (image_mono g (subset_union_left (s₁ := insert 0 K))).trans hm.2.1.subset
  have hfull := hcov.trans (add_subset_add_right (add_subset_add_right sub))
  have hrough := rough_alphabet_bound (Y := Y) (F := F') (P := P') (r := r') (t := t')
    ha hu eb.hs_pos (by rw [← heq]; exact hfull) hlog hdet
  have proj' : Projected A K J F M r t a Δ s (x⁻¹)⁻¹ := by rwa [inv_inv]
  have counts := proj'.census w he he' b ha harea hlog hm he₀ bad hrough hcov
  exact score H A Y E S _ F' P' _ _ n d h f c q l _ _ r' t' s B counts vol tests
    b.exceptions heq hscore (he₁.trans hd) ((by rw [insert_union]; exact subset_insert _ _ :
      K ∪ J ⊆ insert 0 K ∪ J).trans hv)

/-- Theorem 2. Below the strict half-square threshold, a square cover with at most
`s ^ (1 + γ)` letters admits a cover with at most `C * s` letters and two error pools.
Here `s = √|A|` and the constants are uniform in the group. -/
theorem exists_linear_cover :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∃ P₀ : ℕ,
      ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
        1 < Nat.card G → P₀ ≤ (Nat.card G).minFac →
        let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
        ∀ (A V F : Finset G) (r : ℕ),
          A.Nonempty → Uniform A 3 2 →
          (A.card : ℝ) < (1 / 2 : ℝ) * T ^ 2 →
          let s : ℝ := Real.sqrt (A.card : ℝ)
          let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
          let u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
          1 ≤ r →
          (V.card : ℝ) ≤ s ^ (1 + γ) →
          (F.card : ℝ) ≤ s * Real.exp (-14 * s₀) →
          Real.log (r : ℝ) ≤ Real.exp (3.5 * s₀) →
          A ⊆ V + V + signedBall r F →
          ∃ (V' D₀ S₁ : Finset G) (R₀ R₁ : ℕ),
            A ⊆ V' + V' + signedBall R₀ D₀ + signedBall R₁ S₁ ∧
            (V'.card : ℝ) ≤ C * s ∧
            (D₀.card : ℝ) ≤ s * Real.exp (-9 * s₀) ∧
            Real.log (2 + (R₀ : ℝ)) ≤ Real.exp (4 * s₀) ∧
            (S₁.card : ℝ) ≤ s * Real.exp (-u₀ / 4) ∧
            Real.log (2 + (R₁ : ℝ)) ≤ Real.exp (u₀ / 8) := by
  obtain ⟨C, hC, p, project⟩ := scored_cover_of_projected
  obtain ⟨p₁, engine⟩ := eventually_large_scale_bounds
  obtain ⟨p₂, split⟩ := occupied_split_cover
  refine ⟨1 / 50000, 10 ^ 8 + 3 + C, by norm_num, by linarith only [hC],
    max p (max p₁ p₂), ?_⟩
  intro G _ _ _ hG hp T A X D t hA hU hT s z u ht hX hD hlogt hcover
  simp only [max_le_iff] at hp
  have hT' : (A.card : ℝ) ≤ T ^ 2 := by linarith only [hT, sq_nonneg T]
  obtain ⟨eb, hlog⟩ := engine G hp.2.1 A hA hU hT'
  obtain ⟨W, K, I, J, F, r, d₁, d₂, Δ, hz, hkj, hh, _, hw, hw', hk, hwk, hΔ,
    hlo, hhigh, hi, hdeg, _, hf, hr, hc, hocc, hcross⟩ :=
    split G hG hp.2.2 A X D t hA hU hT' ht hX hD hlogt hcover
  let V := W ∪ K ∪ J
  let E := signedBall r F
  have hs := eb.hs_pos
  have hs2 : s ^ 2 = (A.card : ℝ) := Real.sq_sqrt (by positivity)
  have hV : (V.card : ℝ) ≤ (10 ^ 8 + 3) * s := core_linear eb hs2 hΔ hlo hdeg hwk
  have hv : W ⊆ V := subset_union_left.trans subset_union_left
  have hH : ((V ∪ I).card : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) + 1 := by
    rw [show V ∪ I = W ∪ K ∪ I ∪ J by unfold V; ac_rfl]
    apply le_trans (Nat.cast_le.mpr hh)
    push_cast
    exact add_le_add_left hX _
  have hcov := hc.trans (add_subset_add_right (rectangle_from_split W K I J))
  by_cases hsmall : (I.card : ℝ) ≤ C * s
  · exact small_rectangle eb rfl hf hr hv hV hsmall hcov
  have hlarge := lt_of_not_ge hsmall
  have hIV : V.card ≤ I.card := Nat.cast_le.mp (hV.trans ((mul_le_mul_of_nonneg_right
    (show (10 : ℝ) ^ 8 + 3 ≤ C by linarith only [hC]) hs.le).trans hlarge.le))
  have hi' := (Nat.cast_le.mpr (card_le_card (show I ⊆ V ∪ I from subset_union_right))).trans hH
  have hp' : (I.card : ℝ) * ((W.card : ℝ) - 1 - s ^ (0.017 : ℝ)) ≤ 2 * s ^ 2 := by
    have hcardW_le : (W.card : ℝ) ≤ (d₁ : ℝ) + 1 := by exact_mod_cast hw'
    have hd₁_le : (d₁ : ℝ) ≤ ((d₁ - Δ : ℕ) : ℝ) + Δ :=
      by exact_mod_cast (show d₁ ≤ d₁ - Δ + Δ by omega)
    rw [hs2]
    apply le_trans _ (show (I.card : ℝ) * ((d₁ - Δ : ℕ) : ℝ) ≤
      2 * A.card by exact_mod_cast hi)
    exact mul_le_mul_of_nonneg_left (by linarith only [hcardW_le, hd₁_le, hΔ]) (by positivity)
  obtain ⟨x, hx, hxl, hxc, hwc, hmc, hi₂⟩ := long_side_scale eb hC hlarge hi' hp'
  obtain ⟨D', t', hd', ht', hcov'⟩ :=
    absorb_columns eb hlog hU hz hf hr hx hxl hwc hIV hi₂ hc
  have hv' : (V.card : ℝ) ≤ (10 ^ 8 + 3 + C) * s :=
    hV.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) hs.le)
  change LinearCoverAt A (10 ^ 8 + 3 + C)
  refine linear_of_scored_cover eb rfl hA hlog hU hf hr hz hv hv' hH hcov ?_
  intro P hp'
  have he : (0 : G) ∈ E := zero_mem_radius_ball _ _
  obtain ⟨M, n, hm, hn, hu, _, hsub⟩ := merge_columns he (hp'.trans hmc) hwc hd' ht'
  have hloss := add_le_add_left ((Nat.cast_le.mpr hw).trans hwc) (s ^ (0.999 : ℝ))
  have hK := (Nat.cast_le.mpr (card_le_card (show K ⊆ W ∪ K from subset_union_right))).trans hwk
  apply include_columns (W := W) _ hu
  · apply project G hG hp.1 A K J F M r n d₂ Δ x hA hU hT hx hxl hxc
    refine ⟨hkj, hK, hlo, hk, hhigh.trans (add_le_add_right hloss _), hΔ, hdeg, hf, hr, hm,
      hn, hcov'.trans (add_subset_add_left hsub), ?_, ?_⟩
    · exact fun v hv => (hocc v hv).trans (add_le_add_right hloss _)
    exact fun v hv => (hcross v hv).trans (add_le_add_right hloss _)
  exact fun w h => by simpa using add_mem_add h (mem_cost2Ball_iff.mpr (Cost2.zero he P 100))

end TripleSums
