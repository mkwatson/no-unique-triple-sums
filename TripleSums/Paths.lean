/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.AbsorptionPools
import all TripleSums.MixedDigits

/-!
We choose the separation scale and the matching budget for paths in a cover with two error
sets. (Section 8 of the paper.)
-/

@[expose] public section

namespace TripleSums
open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

section Transfer

variable {A V W K I J R E F D₀ D₁ : Finset G} {d t r₀ r₁ : ℕ}

/-- Every nonroot admits a representation different from the doubled input. -/
def BinaryMoves (V R F : Finset G) : Prop :=
  ∀ x ∈ V \ R, ∃ y ∈ V, ∃ z ∈ V, x + x - (y + z) ∈ F ∧ (y ≠ x ∨ z ≠ x)

/-- Separation against the full alphabet after clearing a bounded denominator. -/
def Apart (V R F : Finset G) (t : ℕ) : Prop :=
  ∀ x ∈ V \ R, ∀ y ∈ V, x ≠ y → ∀ j : ℕ, 0 < j → j ≤ 6 ^ t →
    j • (x - y) ∉ (2 * (6 ^ t * 7 ^ t)) • F

private lemma cost_empty {x : G} {r : ℕ} : Cost2 F ∅ r x ↔ x ∈ r • F := by
  unfold Cost2 signedBall
  rw [neg_empty, union_empty, show insert (0 : G) ∅ = (0 : Finset G) from rfl,
    smul_zero, add_zero]

/-- A changed rule of length three at each letter outside the roots. -/
def TernaryMoves (V R F : Finset G) : Prop :=
  ∀ x ∈ V \ R, ∃ a ∈ V, a ≠ x ∧ ∃ b ∈ (2 : ℕ) • V,
    (3 : ℕ) • x - (a + b) ∈ F

private lemma power_word {x : G} {n : ℕ} (h : x ∈ n • V) :
    ∃ s : Multiset G, s.card = n ∧ (∀ y ∈ s, y ∈ V) ∧ s.sum = x := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp, by simp, by simpa [eq_comm] using h⟩
  | succ n ih =>
    rw [succ_nsmul] at h
    obtain ⟨z, hz, y, hy, rfl⟩ := mem_add.mp h
    obtain ⟨s, hs, hv, rfl⟩ := ih hz
    refine ⟨y ::ₘ s, by simp [hs], ?_, by rw [Multiset.sum_cons, add_comm]⟩
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact hy
    exact hv a ha

lemma radix_paths {b : ℕ} (hb : 0 < b) (hb' : b ≤ 6)
    (hF_mem : 0 ∈ F) (hs : ∀ x ∈ F, -x ∈ F) (zV : 0 ∈ V)
    (zR : 0 ∈ R) (ht : 0 < t) (hm : ∀ x ∈ V \ R,
      ∃ a ∈ V, a ≠ x ∧ ∃ z ∈ (b - 1) • V,
        b • x - (a + z) ∈ F) (hsf : Apart V R F t) :
    ∃ (U : Finset G) (rule : G → Multiset G), U ⊆ V ∧
      t * U.card ≤ 2 * V.card + t * (R.card + 2) ∧
      (∀ x ∈ V \ U, (rule x).card = b) ∧
      (∀ x ∈ V \ U, ∀ y ∈ rule x, y ∈ V) ∧
      (∀ S ⊆ V \ U, S.Nonempty → ∃ x ∈ S, ∃ y ∈ rule x, y ∉ S) ∧
      (∀ x ∈ V \ U, b • x - (rule x).sum ∈ F) := by
  have move : ∀ x ∈ V \ R, ∃ y, y ≠ x ∧ Links (fun _ => b) V F ∅ 1 x y := by
    intro x hx
    obtain ⟨a, ha, hn, z, hz, he⟩ := hm x hx
    exact ⟨a, hn, ha, z, hz, by simpa only [cost_empty, one_smul] using he⟩
  have big := trap_size hF_mem hs (fun _ => hb)
    (fun _ => hb') ht zR move (by simpa only [mul_one, cost_empty, Apart] using hsf)
  obtain ⟨T, hT, f, _, step⟩ := powers (fun _ => hb') ht zV big
  let U := V ∩ T
  have word (x) (hx : x ∈ V \ U) :
      ∃ s : Multiset G, s.card = b ∧ (∀ y ∈ s, y ∈ V) ∧
        (∃ y ∈ s, f x < f y) ∧ b • x - s.sum ∈ F := by
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hx
    obtain ⟨a, ha, ⟨z, hz, he⟩, hf⟩ := step x hv (fun e => hn (mem_inter.mpr ⟨hv, e⟩))
    obtain ⟨s, hs, hvs, rfl⟩ := power_word hz
    refine ⟨a ::ₘ s, by rw [Multiset.card_cons, hs]; omega, ?_,
      ⟨a, Multiset.mem_cons_self _ _, (Nat.le_mul_of_pos_left _ hb).trans_lt hf⟩,
      by simpa only [Multiset.sum_cons, cost_empty, one_smul] using he⟩
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact ha
    exact hvs _ hy
  choose! w len supp nxt err using word
  refine ⟨U, w, inter_subset_left,
    (Nat.mul_le_mul_left t (card_le_card inter_subset_right)).trans hT, len, supp, ?_, err⟩
  intro S hS hne
  obtain ⟨x, hx, hmax⟩ := exists_max_image S f hne
  obtain ⟨y, hy, hxy⟩ := nxt x (hS hx)
  exact ⟨x, hx, y, hy, fun e => hxy.not_ge (hmax _ e)⟩

lemma BinaryMoves.changed (hm : BinaryMoves V R F) :
    ∀ x ∈ V \ R, ∃ a ∈ V, a ≠ x ∧ ∃ z ∈ ((2 : ℕ) - 1) • V,
      (2 : ℕ) • x - (a + z) ∈ F := by
  intro x hx
  obtain ⟨a, ha, b, hb, he, hne⟩ := hm x hx
  rcases hne with h | h
  · exact ⟨a, ha, h, b, by simpa using hb, by simpa only [two_smul] using he⟩
  exact ⟨b, hb, h, a, by simpa using ha, by simpa only [two_smul, add_comm b a] using he⟩

end Transfer

section Further

lemma cost_increase {E P Q : Finset G} {a b : ℕ}
    (hE_mem : 0 ∈ E) (hp : P ⊆ Q) (hab : a ≤ b) : cost2Ball E P a ⊆ cost2Ball E Q b :=
  fun _ hx => mem_cost2Ball_iff.mpr ((mem_cost2Ball_iff.mp hx).up hE_mem hp hab)

lemma Apart.restrict {U X R T F : Finset G} {t : ℕ}
    (h : Apart U R F t) (hX : X ⊆ U) (hR : R ⊆ T) : Apart X T F t :=
  fun x hx y hy => h x (sdiff_subset_sdiff hX hR hx) y (hX hy)

lemma cost_nested {E F P Q : Finset G} {a b n : ℕ} (zE : 0 ∈ E)
    (h : F ⊆ cost2Ball E P a) (hab : n * a + n ≤ b) :
    cost2Ball F Q n ⊆ cost2Ball E (P ∪ Q) b := by
  have hf : n • F ⊆ cost2Ball E P (n * a) := by
    have inc := nsmul_subset_nsmul h (zero_mem_cost2Ball zE P _) (le_refl n)
    unfold cost2Ball at inc ⊢
    simpa only [nsmul_add, smul_smul, signedBall_nsmul] using inc
  intro x hx
  unfold cost2Ball at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
  have hfst := (mem_cost2Ball_iff.mp (hf hy)).up zE (subset_union_left (s₂ := Q)) le_rfl
  have hcost2Ball_mem : z ∈ cost2Ball E Q n := by
    unfold cost2Ball
    exact mem_add.mpr ⟨0, zero_mem_nsmul zE, z, hz, zero_add _⟩
  have hother := (mem_cost2Ball_iff.mp hcost2Ball_mem).up zE (subset_union_right (s₁ := P)) le_rfl
  exact mem_cost2Ball_iff.mpr ((hfst.plus hother).up zE Subset.rfl hab)

end Further

variable [Finite G]

/-! ## Choosing a cover stable under the subsequent tests -/

section Packing

variable {A V D₀ D₁ E F : Finset G} {r₀ r₁ t : ℕ}

/-- One step clears all test denominators, then repacks the alphabet. -/
def packingFactor (t B : ℕ) : ℕ := 5 * (lcmUpTo (6 ^ t) * (2 * (6 ^ t * 7 ^ t))) * B

omit [Finite G] in
private lemma pullback_ball (e : G ≃+ G) (D : Finset G) (r : ℕ) :
    (signedBall r D).image e = signedBall r (D.image e) := by
  simp only [signedBall, image_nsmul, image_insert, map_zero, image_union, image_neg]

omit [Finite G] in
private lemma two_dilate (d : ℕ) :
    d • (signedBall r₀ D₀ + signedBall r₁ D₁) =
      signedBall (d * r₀) D₀ + signedBall (d * r₁) D₁ := by
  simp only [signedBall, nsmul_add, mul_nsmul, smul_comm d]

private lemma divided_pair (hP : 6 ^ t < (Nat.card G).minFac)
    (F : Finset G) (hF_mem : 0 ∈ F) :
    ∃ e : G ≃+ G,
      let d := lcmUpTo (6 ^ t) * (2 * (6 ^ t * 7 ^ t))
      ∀ x : G, ∀ j : ℕ, 0 < j → j ≤ 6 ^ t →
        j • x ∈ (2 * (6 ^ t * 7 ^ t)) • F → x ∈ d • (F.image e) := by
  let M := lcmUpTo (6 ^ t)
  let g : G →+ G := AddMonoidHom.mk' (fun x => M • x) fun _ _ => nsmul_add _ _ _
  have inj : Function.Injective g :=
    nsmul_injective_of_prime_lt_minFac fun _ hp hd =>
      (prime_dvd_lcmUpTo_le hp hd).trans_lt hP
  let f := AddEquiv.ofBijective g ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨f.symm, ?_⟩
  intro d x j hj hj' hx
  obtain ⟨q, hq⟩ := dvd_lcmUpTo (mem_Icc.mpr ⟨hj, hj'⟩)
  have hqM : q ≤ M := by
    have h := Nat.mul_le_mul_right q hj
    unfold M
    omega
  have hm : f x = q • (j • x) := by
    change lcmUpTo (6 ^ t) • x = _
    rw [hq, mul_nsmul, smul_comm]
  have hh : f x ∈ d • F := by
    rw [hm]
    dsimp only [d]
    rw [mul_comm, mul_nsmul]
    exact nsmul_subset_nsmul_of_zero
      (show 0 ∈ (2 * (6 ^ t * 7 ^ t)) • F by simpa using
        (nsmul_mem_nsmul (n := 2 * (6 ^ t * 7 ^ t)) hF_mem))
      hqM (nsmul_mem_nsmul hx)
  rw [← image_nsmul]
  exact mem_image.mpr ⟨f x, hh, f.symm_apply_apply x⟩

private lemma extend_path_packing {B : ℕ} (hB : 0 < B)
    (hP : 6 ^ t < (Nat.card G).minFac)
    (hcov : A ⊆ V + V + (signedBall r₀ D₀ + signedBall r₁ D₁)) (P : Finset G) :
    let F := signedBall (B * r₀) D₀ + signedBall (B * r₁) (D₁ ∪ P)
    let L := packingFactor t B
    ∃ U X Y R : Finset G, 0 ∈ U ∧ X.card ≤ D₀.card ∧ Y.card ≤ D₁.card + P.card ∧
      A ⊆ U + U + (signedBall (L * r₀) X + signedBall (L * r₁) Y) ∧
      0 ∈ R ∧ Apart V R F t ∧ 2 * U.card + R.card ≤ 2 * V.card + 3 := by
  intro F L
  have zF : 0 ∈ F := mem_add.mpr ⟨0, zero_mem_radius_ball _ _, 0, zero_mem_radius_ball _ _,
    zero_add _⟩
  have hF : ∀ x ∈ F, -x ∈ F := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    rw [neg_add]
    exact add_mem_add (neg_mem_radius_ball ha) (neg_mem_radius_ball hb)
  let d := lcmUpTo (6 ^ t) * (2 * (6 ^ t * 7 ^ t))
  obtain ⟨e, he⟩ := divided_pair hP F zF
  let D := d • (F.image e)
  have zD : 0 ∈ D := by
    simpa using nsmul_mem_nsmul (n := d) (mem_image_of_mem e zF)
  have hD : ∀ x ∈ D, -x ∈ D := by
    unfold D F
    rw [image_add, pullback_ball, pullback_ball, two_dilate]
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    rw [neg_add]
    exact add_mem_add (neg_mem_radius_ball ha) (neg_mem_radius_ball hb)
  let Q := V.filter fun v => ∃ w ∈ V, w ≠ v ∧ v - w ∈ D
  obtain ⟨U, zU, _, _, hU, hc⟩ := extend_two_pool_packing V D zD hD
  refine ⟨U, D₀.image e, (D₁ ∪ P).image e, insert 0 Q, zU, card_image_le,
    card_image_le.trans (card_union_le _ _), ?_, mem_insert_self _ _, ?_, ?_⟩
  · have hsub : signedBall r₀ D₀ + signedBall r₁ D₁ ⊆ D := by
      have hf : signedBall r₀ D₀ + signedBall r₁ D₁ ⊆ F :=
        add_subset_add (signedBall_mono (Nat.le_mul_of_pos_left _ hB) Subset.rfl)
          (signedBall_mono (Nat.le_mul_of_pos_left _ hB) subset_union_left)
      intro x hx
      apply he x 1 one_pos (Nat.one_le_pow _ _ (by decide))
      exact nsmul_subset_nsmul (Subset.refl _) zF
        (show 1 ≤ 2 * (6 ^ t * 7 ^ t) from Nat.one_le_iff_ne_zero.mpr (by positivity))
        (by simpa using hf hx)
    have h' := hcov.trans (add_subset_add hU hsub)
    rw [add_assoc, ← succ_nsmul] at h'
    unfold D F at h'
    rw [image_add, pullback_ball, pullback_ball, ← mul_nsmul, two_dilate] at h'
    simpa only [L, packingFactor, d, mul_assoc, mul_comm d 5] using h'
  · intro x hx y hy hne j hj hj' hxy
    exact (mem_sdiff.mp hx).2 (mem_insert_of_mem (mem_filter.mpr
      ⟨(mem_sdiff.mp hx).1, y, hy, Ne.symm hne, he _ j hj hj' hxy⟩))
  · have hq := card_insert_le (0 : G) Q
    change 2 * U.card + Q.card ≤ _ at hc
    omega

/-- Minimize twice the size plus k for each enlargement. The resulting cover works for every
later choice of at most m marks. -/
theorem stable_packing {B : ℕ} (hB : 0 < B) (hP : 6 ^ t < (Nat.card G).minFac)
    (h0V : 0 ∈ V) (hcov : A ⊆ V + V + (signedBall r₀ D₀ +
      signedBall r₁ D₁)) (m k : ℕ) :
    let L := packingFactor t B
    ∃ (i : ℕ) (U X Y : Finset G),
      2 * U.card + i * k ≤ 2 * V.card ∧ 0 ∈ U ∧
      X.card ≤ D₀.card ∧ Y.card ≤ D₁.card + i * m ∧
      A ⊆ U + U + (signedBall (L ^ i * r₀) X + signedBall (L ^ i * r₁) Y) ∧
      ∀ P : Finset G, P.card ≤ m →
        ∃ R : Finset G, 0 ∈ R ∧ R.card ≤ k + 3 ∧
          Apart U R (signedBall (B * (L ^ i * r₀)) X +
            signedBall (B * (L ^ i * r₁)) (Y ∪ P)) t := by
  classical
  intro L
  let ok (n : ℕ) := ∃ (i : ℕ) (U X Y : Finset G),
    2 * U.card + i * k = n ∧ 0 ∈ U ∧ X.card ≤ D₀.card ∧ Y.card ≤ D₁.card + i * m ∧
      A ⊆ U + U + (signedBall (L ^ i * r₀) X + signedBall (L ^ i * r₁) Y)
  have first : ok (2 * V.card) :=
    ⟨0, V, D₀, D₁, by simp, h0V, le_rfl, by simp, by simpa using hcov⟩
  have hn : ∃ n, ok n := ⟨_, first⟩
  obtain ⟨i, U, X, Y, hi, hu, hx, hy, ha⟩ := Nat.find_spec hn
  refine ⟨i, U, X, Y, hi.le.trans (Nat.find_min' hn first), hu, hx, hy, ha, ?_⟩
  intro P hP'
  obtain ⟨U', X', Y', R, hu', hx', hy', ha', zr, hap, hr⟩ := extend_path_packing hB hP ha P
  have hnext : ok (2 * U'.card + (i + 1) * k) := by
    refine ⟨i + 1, U', X', Y', rfl, hu', hx'.trans hx, ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [pow_succ', mul_assoc, mul_assoc L]
      exact ha'
  have h : Nat.find hn ≤ 2 * U'.card + (i + 1) * k := Nat.find_min' hn hnext
  rw [show (i + 1) * k = i * k + k by ring] at h
  exact ⟨R, zr, by omega, hap⟩

/-! ## Packing a core before its independent side -/

variable {K J U T P Q D : Finset G} {r : ℕ}

omit [Finite G] in
private lemma extend_packing (zD : 0 ∈ D) (hs : ∀ y ∈ D, -y ∈ D)
    (hU : U ⊆ V) (hsep : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a - b ∉ D + D) :
    ∃ X, U ⊆ X ∧ X ⊆ V ∧ V ⊆ X + (D + D) ∧
      ∀ a ∈ X, ∀ b ∈ X, a ≠ b → a - b ∉ D + D := by
  classical
  let valid (S : Finset G) : Prop :=
    U ⊆ S ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a - b ∉ D + D
  obtain ⟨X, hx, hmax⟩ := exists_max_image (V.powerset.filter valid) Finset.card
    ⟨U, mem_filter.mpr ⟨mem_powerset.mpr hU, Subset.rfl, hsep⟩⟩
  obtain ⟨hv, hu, sep⟩ := mem_filter.mp hx
  have hsub := mem_powerset.mp hv
  refine ⟨X, hu, hsub, ?_, sep⟩
  intro x hx
  by_contra hn
  have h (a) (ha : a ∈ X) : x - a ∉ D + D :=
    fun he => hn (mem_add.mpr ⟨a, ha, x - a, he, by abel⟩)
  have hnot : x ∉ X := fun hx => h x hx (by simpa using add_mem_add zD zD)
  have e : insert x X ∈ V.powerset.filter valid := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hsub),
      hu.trans (subset_insert _ _), ?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha'
    · rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      exact h b hb'
    rcases mem_insert.mp hb with rfl | hb'
    · intro hm
      apply h a ha'
      obtain ⟨u, hu, v, hv, he⟩ := mem_add.mp hm
      rw [← neg_sub, ← he, neg_add]
      exact add_mem_add (hs _ hu) (hs _ hv)
    exact sep a ha' b hb' hab
  simpa [hnot] using hmax _ e

omit [Finite G] in
private lemma paired_count (zD : 0 ∈ D) (hs : ∀ y ∈ D, -y ∈ D)
    (hU : U ⊆ V) (hsep : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a - b ∉ D + D) :
    let bad := V.filter fun x => ∃ y ∈ V, y ≠ x ∧ x - y ∈ D
    2 * U.card + bad.card ≤ 2 * V.card := by
  intro bad
  have hp (x) (hx : x ∈ U ∩ bad) : ∃ y ∈ V \ U, x - y ∈ D := by
    obtain ⟨hu, hb⟩ := mem_inter.mp hx
    obtain ⟨y, hy, hn, he⟩ := (mem_filter.mp hb).2
    refine ⟨y, mem_sdiff.mpr ⟨hy, fun hy' => hsep _ hu _ hy' hn.symm ?_⟩, he⟩
    simpa using add_mem_add he zD
  choose! y hsub he using hp
  have hi : (U ∩ bad).card ≤ (V \ U).card := by
    refine card_le_card_of_injOn y hsub ?_
    intro a ha b hb e
    by_contra hne
    apply hsep a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 hne
    have h := add_mem_add (he a ha) (hs _ (he b hb))
    rwa [e, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at h
  have hcard := card_sdiff_add_card_inter bad U
  rw [inter_comm] at hcard
  have hcardbad_le : (bad \ U).card ≤ (V \ U).card :=
    card_le_card (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl)
  have hcard' := card_sdiff_add_card_eq_card hU
  omega

omit [Finite G] in
lemma pack_two_parts (zK : 0 ∈ K)
    (zD : 0 ∈ D) (hs : ∀ y ∈ D, -y ∈ D) :
    let bad := (K ∪ J).filter fun x => ∃ y ∈ K ∪ J, y ≠ x ∧ x - y ∈ D
    ∃ U ⊆ K, ∃ T ⊆ J, 0 ∈ U ∧ K ⊆ U + (D + D) ∧ K ∪ J ⊆ (U ∪ T) + (D + D) ∧
      2 * (U ∪ T).card + bad.card ≤ 2 * (K ∪ J).card := by
  intro bad
  obtain ⟨U, zU, hu, hK, sep⟩ := extend_packing zD hs (singleton_subset_iff.mpr zK) (by simp)
  obtain ⟨X, hX, hx, hall, sep'⟩ :=
    extend_packing zD hs (hu.trans (subset_union_left (s₂ := J))) sep
  have hs' : X \ U ⊆ J := by
    intro x hm
    obtain ⟨hx', hn⟩ := mem_sdiff.mp hm
    rcases mem_union.mp (hx hx') with hk | hj
    · obtain ⟨y, hy, z, hz, he⟩ := mem_add.mp (hK hk)
      have hne : x ≠ y := fun e => hn (e ▸ hy)
      exact (sep' _ hx' _ (hX hy) hne (by rwa [← he, add_sub_cancel_left])).elim
    exact hj
  refine ⟨U, hu, X \ U, hs', singleton_subset_iff.mp zU, hK, ?_⟩
  rw [union_sdiff_of_subset hX]
  exact ⟨hall, paired_count zD hs hx sep'⟩

private lemma project_alphabet {B : ℕ} (hB : 0 < B) (hP : 6 ^ t < (Nat.card G).minFac)
    (zE : 0 ∈ E) (hs : ∀ x ∈ E, -x ∈ E) (zU : 0 ∈ U)
    (hK : K ⊆ U + cost2Ball E Q r) (hJ : K ∪ J ⊆ (U ∪ T) + cost2Ball E Q r)
    (X : Finset G) :
    let F := cost2Ball E (Q ∪ X) (B * r)
    ∃ (Y Z R : Finset G) (e : G ≃+ G),
      let H := cost2Ball (E.image e) ((Q ∪ X).image e) (packingFactor t B * r)
      Y ⊆ U ∧ Z ⊆ T ∧ 0 ∈ Y ∧ cost2Ball E Q r ⊆ H ∧
      K ⊆ Y + H ∧ K ∪ J ⊆ (Y ∪ Z) + H ∧
      0 ∈ R ∧ Apart (U ∪ T) R F t ∧ 2 * (Y ∪ Z).card + R.card ≤
        2 * (U ∪ T).card + 1 := by
  intro F
  let d := lcmUpTo (6 ^ t) * (2 * (6 ^ t * 7 ^ t))
  have zF : 0 ∈ F := zero_mem_cost2Ball zE _ _
  obtain ⟨e, he⟩ := divided_pair hP F zF
  let D := d • (F.image e)
  have hD : cost2Ball E Q r ⊆ D := by
    have hf : cost2Ball E Q r ⊆ F :=
      cost_increase zE subset_union_left (Nat.le_mul_of_pos_left _ hB)
    intro x hx
    apply he x 1 one_pos (Nat.one_le_pow _ _ (by decide))
    exact nsmul_subset_nsmul (Subset.refl _) zF (show 1 ≤ 2 * (6 ^ t * 7 ^ t) by
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)) (by simpa using hf hx)
  have zD := hD (zero_mem_cost2Ball zE Q r)
  have dilate (l : ℕ) : l • (F.image e) =
      cost2Ball (E.image e) ((Q ∪ X).image e) (l * (B * r)) := by
    simp only [F, cost2Ball, image_add, image_nsmul, nsmul_add, signedBall,
      image_insert, image_union, map_zero, image_neg, mul_nsmul, smul_comm l]
  have sym : ∀ x ∈ D, -x ∈ D := by
    have hs' : ∀ x ∈ E.image e, -x ∈ E.image e := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      simpa using mem_image_of_mem e (hs _ hy)
    intro x hx
    have h := neg_mem_neg hx
    unfold D at h ⊢
    rw [dilate] at h ⊢
    rwa [neg_cost2Ball hs'] at h
  obtain ⟨Y, hy, Z, hz, zy, hY, hZ, hc⟩ := pack_two_parts (J := T) zU zD sym
  let bad := (U ∪ T).filter fun x => ∃ y ∈ U ∪ T, y ≠ x ∧ x - y ∈ D
  refine ⟨Y, Z, insert 0 bad, e, ?_⟩
  intro H
  have hD_sub : (3 : ℕ) • D ⊆ H := by
    have eq : (5 : ℕ) • D = H := by
      unfold D
      rw [← mul_nsmul, Nat.mul_comm d 5, dilate]
      simp only [H, d, packingFactor, mul_assoc]
    rw [← eq]
    exact nsmul_subset_nsmul_of_zero zD (by decide)
  have hd' : D ⊆ H := by
    simpa using (nsmul_subset_nsmul_of_zero zD
      (show 1 ≤ 3 by decide)).trans hD_sub
  have lower {X V : Finset G} (h : V ⊆ X + (D + D)) :
      V + cost2Ball E Q r ⊆ X + H := by
    have hh := add_subset_add h hD
    rw [add_assoc, ← two_smul ℕ D, ← succ_nsmul] at hh
    exact hh.trans (add_subset_add Subset.rfl hD_sub)
  refine ⟨hy, hz, zy, hD.trans hd', hK.trans (lower hY), hJ.trans (lower hZ),
    mem_insert_self _ _, ?_, ?_⟩
  · intro x hx y hy hne j hj hj' hxy
    exact (mem_sdiff.mp hx).2 (mem_insert_of_mem (mem_filter.mpr
      ⟨(mem_sdiff.mp hx).1, y, hy, Ne.symm hne, he _ j hj hj' hxy⟩))
  have h := card_insert_le (0 : G) bad
  change 2 * (Y ∪ Z).card + bad.card ≤ _ at hc
  omega

/-- Packing with priority for K preserves the cover by pairs meeting K. -/
theorem stable_projection {B : ℕ} (hB : 0 < B) (hP : 6 ^ t < (Nat.card G).minFac)
    (zE : 0 ∈ E) (hs : ∀ x ∈ E, -x ∈ E) (zK : 0 ∈ K) (J P : Finset G) (n m k : ℕ) :
    let L := packingFactor t B
    ∃ (i : ℕ) (U T Q : Finset G) (e : G ≃+ G),
      let H := cost2Ball (E.image e) Q (L ^ i * n)
      2 * (U ∪ T).card + i * k ≤ 2 * (K ∪ J).card ∧ U ⊆ K ∧ T ⊆ J ∧ 0 ∈ U ∧
      Q.card ≤ P.card + i * m ∧ cost2Ball E P n ⊆ H ∧ K ⊆ U + H ∧
        K ∪ J ⊆ (U ∪ T) + H ∧
      ∀ X : Finset G, X.card ≤ m → ∃ R : Finset G, 0 ∈ R ∧ R.card ≤ k + 1 ∧
        Apart (U ∪ T) R (cost2Ball (E.image e) (Q ∪ X) (B * (L ^ i * n))) t := by
  classical
  intro L
  let ok (a : ℕ) : Prop := ∃ (i : ℕ) (U T Q : Finset G) (e : G ≃+ G),
    let H := cost2Ball (E.image e) Q (L ^ i * n)
    2 * (U ∪ T).card + i * k = a ∧ U ⊆ K ∧ T ⊆ J ∧ 0 ∈ U ∧
    Q.card ≤ P.card + i * m ∧ cost2Ball E P n ⊆ H ∧ K ⊆ U + H ∧
      K ∪ J ⊆ (U ∪ T) + H
  have base (X : Finset G) : X ⊆ X + cost2Ball E P n :=
    fun x hx => mem_add.mpr ⟨x, hx, 0, zero_mem_cost2Ball zE _ _, add_zero _⟩
  have first : ok (2 * (K ∪ J).card) := by
    refine ⟨0, K, J, P, AddEquiv.refl G, ?_⟩
    simpa [image_id, zK] using And.intro (base K) (base (K ∪ J))
  have hn : ∃ a, ok a := ⟨_, first⟩
  obtain ⟨i, U, T, Q, e, hi, hu, ht, zu, hq, hbase, hk, hj⟩ := Nat.find_spec hn
  refine ⟨i, U, T, Q, e, hi.le.trans (Nat.find_min' hn first), hu, ht, zu,
    hq, hbase, hk, hj, ?_⟩
  intro X hx
  have ze : 0 ∈ E.image e := by simpa using mem_image_of_mem e zE
  have se : ∀ x ∈ E.image e, -x ∈ E.image e := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    simpa using mem_image_of_mem e (hs _ hy)
  obtain ⟨Y, Z, R, g, hy, hz, zy, hsub, hK, hJ, zr, hap, hc⟩ :=
    project_alphabet hB hP ze se zu hk hj X
  have hnext : ok (2 * (Y ∪ Z).card + (i + 1) * k) := by
    refine ⟨i + 1, Y, Z, (Q ∪ X).image g, e.trans g, ?_⟩
    rw [pow_succ', mul_assoc L, AddEquiv.coe_trans, ← image_image]
    refine ⟨rfl, hy.trans hu, hz.trans ht, zy, ?_, hbase.trans hsub, hK, hJ⟩
    exact card_image_le.trans ((card_union_le _ _).trans (by rw [Nat.succ_mul]; omega))
  have h : Nat.find hn ≤ 2 * (Y ∪ Z).card + (i + 1) * k := Nat.find_min' hn hnext
  rw [show (i + 1) * k = i * k + k by ring, ← hi] at h
  exact ⟨R, zr, by omega, hap⟩

end Packing

section Enlargement

open Filter

attribute [local irreducible] cost2Ball signedBall

variable {A V D₀ D₁ : Finset G} {r₀ r₁ t : ℕ}

/-- A polynomial enlargement for a bounded number of further applications of the tests. -/
noncomputable def testRadius (s : ℝ) (D : ℕ) := 500 * (Nat.floor s) ^ D

lemma testRadius_ge {s : ℝ} (hs : 1 ≤ s) (D : ℕ) : 500 ≤ testRadius s D := by
  have hf : 1 ≤ Nat.floor s := Nat.le_floor (by simpa)
  exact Nat.le_mul_of_pos_right _ (by positivity)

private lemma log_multiple {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ s : ℝ in atTop, K * Real.log s ≤ Real.exp (b * (Real.log s) ^ a) := by
  have hlim := ((tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop).const_mul_atTop (half_pos hb)
  have hlog := Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_atTop ha).def (half_pos hb))
  filter_upwards [hlim.eventually (eventually_ge_atTop (Real.log K)), hlog,
    eventually_gt_atTop 1] with s h hlog hs
  have hls := Real.log_pos hs
  apply (Real.log_le_iff_le_exp (mul_pos hK hls)).mp
  rw [Real.log_mul hK.ne' hls.ne']
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hls a)] at hlog
  change Real.log K ≤ b / 2 * (Real.log s) ^ a at h
  linarith only [h, (le_abs_self _).trans hlog]

private lemma test_radius_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t N D : ℕ) :
    ∀ᶠ s : ℝ in atTop, ∀ (i r : ℕ), i ≤ N →
      Real.log (2 + (r : ℝ)) ≤ Real.exp (b * (Real.log s) ^ a) →
      let m := testRadius s D
      let L := packingFactor t (2 * m)
      Real.log (2 + ((2 * m * (L ^ i * (r + 1)) : ℕ) : ℝ)) ≤
        2 * Real.exp (b * (Real.log s) ^ a) := by
  let C := packingFactor t 1000
  have hc : 0 < C := by
    have := lcmUpTo_pos (6 ^ t)
    unfold C packingFactor
    positivity
  have h := log_multiple ha hb ((N + 1 : ℝ) * (D + 1 : ℝ)) (by positivity)
  filter_upwards [h, eventually_ge_atTop (C : ℝ), eventually_ge_atTop 1] with s h hs hs'
  intro i r hi hr m L
  have hf : 1 ≤ Nat.floor s := Nat.le_floor (by simpa)
  have hm : 0 < m := by unfold m testRadius; positivity
  have hL : 2 * m ≤ L := by
    have h := lcmUpTo_pos (6 ^ t)
    unfold L packingFactor
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hpow : (L : ℝ) ^ (i + 1) ≤ (s ^ (D + 1)) ^ (N + 1) := by
    have heq : L = C * Nat.floor s ^ D := by unfold L C m testRadius packingFactor; ring
    have le : (L : ℝ) ≤ s ^ (D + 1) := by
      rw [heq, pow_succ', Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul hs (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) _)
        (by positivity) (by linarith)
    exact (pow_le_pow_right₀ hl (Nat.succ_le_succ hi)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) le _)
  have hspos : 0 < s := by linarith
  have hle : 2 + ((2 * m * (L ^ i * (r + 1)) : ℕ) : ℝ) ≤
      (2 + r) * (s ^ (D + 1)) ^ (N + 1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hL' : 2 * (m : ℝ) ≤ L := by exact_mod_cast hL
    push_cast
    have hsuc : (2 : ℝ) ≤ (L : ℝ) ^ (i + 1) := le_trans
      (by exact_mod_cast (show 2 ≤ L by omega)) (le_self_pow₀ hl (by omega))
    rw [pow_succ] at hsuc ⊢
    linarith only [hsuc,
      mul_le_mul_of_nonneg_right hL' (show 0 ≤ (L : ℝ) ^ i * (r + 1) by positivity),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) L) (i+1)]
  apply (Real.log_le_log (by positivity) hle).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith only [h, hr]

omit [Finite G] in
private lemma cost_inclusion_poly (X Y P : Finset G) (m r₀ r₁ : ℕ) (hr : 1 ≤ r₁) :
    cost2Ball (signedBall r₀ X + signedBall r₁ Y) P m ⊆
      signedBall (2 * m * r₀) X + signedBall (2 * m * r₁) (Y ∪ P) := by
  have eq (m : ℕ) : signedBall m P = signedBall m P := by unfold signedBall; rfl
  unfold cost2Ball
  rw [eq, two_dilate, add_assoc]
  refine add_subset_add
    (signedBall_mono (Nat.mul_le_mul_right _ (show m ≤ 2 * m by omega)) Subset.rfl) ?_
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
  have hsignedBall_mem : a ∈ signedBall (m * r₁) (Y ∪ P) :=
    signedBall_mono le_rfl subset_union_left ha
  have hsignedBall_mem' : b ∈ signedBall m (Y ∪ P) :=
    signedBall_mono le_rfl subset_union_right hb
  exact signedBall_mono (by linarith only [Nat.mul_le_mul_left m hr]) Subset.rfl
    (add_mem_signedBall hsignedBall_mem hsignedBall_mem')

omit [Finite G] [AddCommGroup G] [DecidableEq G] in
private lemma pack_count {C δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hs' : 8 / δ ≤ s)
    (hv : (V.card : ℝ) ≤ C * s) {i k n : ℕ} (hk : k = Nat.ceil (δ * s / 2))
    (hi : 2 * n + i * k ≤ 2 * V.card) :
    (n : ℝ) ≤ C * s ∧ i ≤ Nat.ceil (4 * C / δ) ∧ ((k : ℝ) + 3 ≤ δ * s) := by
  have hl : δ * s / 2 ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
  have hu : (k : ℝ) < δ * s / 2 + 1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
  have hc : 2 * (n : ℝ) + i * (k : ℝ) ≤ 2 * V.card := by exact_mod_cast hi
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hv, hc, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg k)]
  · have h : (i : ℝ) ≤ 4 * C / δ := by
      rw [le_div_iff₀ hδ]
      apply le_of_mul_le_mul_right _ hs
      linarith only [hc, hv, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg i),
        Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast h.trans (Nat.le_ceil _)
  · linarith only [(div_le_iff₀ hδ).mp hs', hu]

/-- Finite stabilization of a two-pool linear cover. A single choice of U and E admits all
later sets of marks inside the displayed allowance. Only the roots and the final enlargement
depend on the choice of marks. -/
theorem stabilize_cover (C δ : ℝ) (hδ : 0 < δ) (t D : ℕ) :
    ∃ N : ℕ, ∀ᶠ s : ℝ in atTop,
    ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      6 ^ t < (Nat.card G).minFac →
      ∀ (A V D₀ D₁ : Finset G) (r₀ r₁ : ℕ),
        let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
        A ⊆ V + V + signedBall r₀ D₀ + signedBall r₁ D₁ →
        (V.card : ℝ) ≤ C * s →
        (D₀.card : ℝ) ≤ s * Real.exp (-9 * s₀) →
        Real.log (2 + (r₀ : ℝ)) ≤ Real.exp (4 * s₀) →
        (D₁.card : ℝ) ≤ s * Real.exp (-u₀ / 4) →
        Real.log (2 + (r₁ : ℝ)) ≤ Real.exp (u₀ / 8) →
        ∃ U E : Finset G, 0 ∈ U ∧ (U.card : ℝ) ≤ (C + 1) * s ∧ 0 ∈ E ∧ -E = E ∧
          A ⊆ U + U + E ∧
          ∀ P : Finset G, (P.card : ℝ) ≤ s * Real.exp (-u₀ / 4) / (N + 1 : ℝ) →
          ∃ (X Y R : Finset G) (a b : ℕ), 0 ∈ R ∧ (R.card : ℝ) ≤ δ * s ∧
            (X.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) ∧
            Real.log (2 + (a : ℝ)) ≤ 2 * Real.exp (4 * s₀) ∧
            (Y.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) ∧
            Real.log (2 + (b : ℝ)) ≤ 2 * Real.exp (u₀ / 8) ∧
            cost2Ball E P (testRadius s D) ⊆ signedBall a X + signedBall b Y ∧
            Apart U R (signedBall a X + signedBall b Y) t := by
  let N := Nat.ceil (4 * (C + 1) / δ)
  refine ⟨N, ?_⟩
  have hbase := test_radius_bound (a := 3/5) (b := 4) (by norm_num) (by norm_num) t N D
  have hfst := test_radius_bound (a := 1/4) (b := 1/8) (by norm_num) (by norm_num) t N D
  filter_upwards [hbase, hfst, eventually_ge_atTop 1,
    eventually_ge_atTop (8 / δ)] with s hbase hfst hs hδs
  intro G _ _ _ hP A V D₀ D₁ r₀ r₁ s₀ u₀ hcov hv hd₀ hr₀ hd₁ hr₁
  let B := testRadius s D
  have hf : 1 ≤ Nat.floor s := Nat.le_floor (by simpa)
  have hB : 0 < B := by unfold B testRadius; positivity
  let L := packingFactor t (2 * B)
  have hL : 0 < L := by
    have h := lcmUpTo_pos (6 ^ t)
    unfold L packingFactor
    positivity
  let k := Nat.ceil (δ * s / 2)
  let S := s * Real.exp (-u₀ / 4)
  let m := Nat.floor (S / ((N : ℝ) + 1))
  let V' := insert 0 V
  have hs0 : 0 < s := by linarith
  have hv' : (V'.card : ℝ) ≤ (C + 1) * s := by
    have hi : (V'.card : ℝ) ≤ (V.card : ℝ) + 1 := by exact_mod_cast card_insert_le (0 : G) V
    linarith only [hv, hi, hs]
  have hcov' : A ⊆ V' + V' + (signedBall (r₀ + 1) D₀ + signedBall (r₁ + 1) D₁) := by
    rw [add_assoc (V + V)] at hcov
    exact hcov.trans (add_subset_add (add_subset_add (subset_insert _ _) (subset_insert _ _))
      (add_subset_add (signedBall_mono (by omega) Subset.rfl)
        (signedBall_mono (by omega) Subset.rfl)))
  obtain ⟨i, U, X, Y, hc, zu, hx, hy, ha, pack⟩ :=
    stable_packing (B := 2 * B) (by positivity) hP (mem_insert_self _ _) hcov' m k
  obtain ⟨hu, hi, hk⟩ := pack_count hδ hs0 hδs hv' rfl hc
  let a := L ^ i * (r₀ + 1)
  let b := L ^ i * (r₁ + 1)
  let E := signedBall a X + signedBall b Y
  have zE : 0 ∈ E := mem_add.mpr ⟨0, zero_mem_radius_ball _ _, 0, zero_mem_radius_ball _ _,
    zero_add _⟩
  have hE (z) (hz : z ∈ E) : -z ∈ E := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    rw [neg_add]
    exact add_mem_add (neg_mem_radius_ball hx) (neg_mem_radius_ball hy)
  refine ⟨U, E, zu, hu, zE, ?_, ha, ?_⟩
  · ext z
    rw [Finset.mem_neg]
    exact ⟨fun ⟨x, hx, he⟩ => he ▸ hE x hx, fun hz => ⟨-z, hE z hz, neg_neg _⟩⟩
  intro P hp
  obtain ⟨R, zr, hR, hap⟩ := pack P (Nat.le_floor hp)
  refine ⟨X, Y ∪ P, R, 2 * B * a, 2 * B * b, zr, ?_, ?_, hbase i r₀ hi hr₀, ?_, ?_,
    cost_inclusion_poly X Y P B a b (Nat.one_le_iff_ne_zero.mpr (by unfold b; positivity)), hap⟩
  · exact (show (R.card : ℝ) ≤ (k : ℝ) + 3 by exact_mod_cast hR).trans hk
  · have hx' : (X.card : ℝ) ≤ D₀.card := by exact_mod_cast hx
    linarith only [hx', hd₀, Nat.cast_nonneg (α := ℝ) D₀.card]
  · have hm : (m : ℝ) ≤ S / ((N : ℝ) + 1) := Nat.floor_le (by unfold S; positivity)
    have hsum : (i : ℝ) * m + (P.card : ℝ) ≤ S := by
      have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
      have hle := mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α := ℝ) m)
      have hp' : (P.card : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_floor hp)
      linarith only [hle, hp', (le_div_iff₀ (by positivity : 0 < (N : ℝ) + 1)).mp hm]
    have hy' : ((Y ∪ P).card : ℝ) ≤ D₁.card + (i : ℝ) * m + (P.card : ℝ) := by
      exact_mod_cast (card_union_le Y P).trans (Nat.add_le_add_right hy _)
    linarith only [hy', hsum, hd₁]
  · have h := hfst i r₁ hi
    rw [show 1 / 8 * u₀ = u₀ / 8 by ring] at h
    exact h hr₁

end Enlargement
/-! ## The error terms in the logarithmic bound -/

/-- The terms charged independently of the prices, including the auxiliary roots. -/
noncomputable def coverCharge (v r t d₀ d₁ r₀ r₁ : ℕ) : ℝ :=
  let e : ℝ := d₀ + (d₁ : ℝ)
  (2 * v / (t : ℝ) + r + 2 + e) * Real.log 6 +
    e * Real.log (((v : ℝ) + e + 1) * 24) +
    d₀ * Real.log (1 + (r₀ : ℝ)) + d₁ * Real.log (1 + (r₁ : ℝ))

open Filter
lemma one_pool_charge {a b c δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : b < c) (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∀ (d r : ℕ),
      (d : ℝ) ≤ 2 * s * Real.exp (-c * (Real.log s) ^ a) →
      Real.log (2 + (r : ℝ)) ≤ 2 * Real.exp (b * (Real.log s) ^ a) →
      (d : ℝ) * (3 * Real.log s + Real.log (1 + (r : ℝ))) ≤ δ * s := by
  have hlim := (tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop
  have hsmall := (hlim.const_mul_atTop (sub_pos.mpr hc)).eventually
    (eventually_ge_atTop (Real.log (10 / δ)))
  have hlog := Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_atTop ha).def hb)
  filter_upwards [hsmall, hlog, eventually_gt_atTop (1 : ℝ)] with s h hlog hs
  let t := (Real.log s) ^ a
  have hls := Real.log_pos hs
  have hs' : 0 < s := by linarith
  have hle : Real.log s ≤ Real.exp (b * t) := by
    apply (Real.log_le_iff_le_exp hls).mp
    simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hls a)] at hlog
    exact (le_abs_self _).trans hlog
  have he : 10 * Real.exp (-c * t) * Real.exp (b * t) ≤ δ := by
    rw [mul_assoc, ← Real.exp_add, show -c * t + b * t = -((c-b) * t) by ring,
      Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm δ]
    exact (div_le_iff₀ hδ).mp ((Real.log_le_iff_le_exp (by positivity)).mp h)
  intro d r hd hr
  have hr' := (Real.log_le_log (show (0 : ℝ) < 1 + r by positivity)
    (show (1 : ℝ) + r ≤ 2 + (r : ℝ) by linarith)).trans hr
  have hnn : 0 ≤ Real.log (1 + (r : ℝ)) := Real.log_nonneg (by simp)
  calc
    _ ≤ (2 * s * Real.exp (-c * t)) * (5 * Real.exp (b * t)) :=
      mul_le_mul hd (by linarith only [hr', hle]) (by positivity) (by positivity)
    _ = 10 * Real.exp (-c * t) * Real.exp (b * t) * s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hs'.le

lemma large_scale {s₀ : ℝ} :
    ∃ P₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      P₀ ≤ (Nat.card G).minFac → ∀ A : Finset G,
      A.Nonempty → Uniform A 3 2 → s₀ ≤ Real.sqrt (A.card : ℝ) := by
  let N := Nat.ceil s₀
  refine ⟨2 ^ (7 * N ^ 2 + 30) + 1, ?_⟩
  intro G _ _ _ hP A ha hu
  have hb := hP.trans (minFac_le_two_pow_of_uniform_three ha hu)
  have h : 7 * N ^ 2 + 30 < 7 * A.card + 30 := (Nat.pow_lt_pow_iff_right
    (by decide : 1 < 2)).mp hb
  refine (Nat.le_ceil s₀).trans ((Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr ?_)
  exact_mod_cast (show N ^ 2 ≤ A.card by omega)

private lemma root_charge {C s δ : ℝ} {v r t d₀ d₁ r₀ r₁ : ℕ}
    (ht : 0 < (t : ℝ)) (ht' : 2 * C / δ ≤ t) (hδ : 0 < δ)
    (hs : 144 * (C + 5) ≤ s) (hs' : 1 ≤ s) (h : 2 / δ ≤ s)
    (hv : (v : ℝ) ≤ C * s) (hr : (r : ℝ) ≤ δ * s)
    (hd : (d₀ : ℝ) + d₁ ≤ 4 * s)
    (ha : (d₀ : ℝ) * (3 * Real.log s + Real.log (1 + (r₀ : ℝ))) ≤ δ * s)
    (hb : (d₁ : ℝ) * (3 * Real.log s + Real.log (1 + (r₁ : ℝ))) ≤ δ * s) :
    coverCharge v r t d₀ d₁ r₀ r₁ ≤ 20 * δ * s := by
  have hs0 : 0 < s := by linarith
  have hv' : 2 * v / (t : ℝ) ≤ δ * s := by
    rw [div_le_iff₀ ht]
    linarith only [hv, mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp ht') hs0.le]
  have hr' := (div_le_iff₀ hδ).mp h
  have hsum : (2 * v / (t : ℝ) + r + 2) * Real.log 6 ≤ 18 * δ * s := by
    have hlog_le : Real.log 6 ≤ 6 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith only [mul_le_mul_of_nonneg_right
      (show 2 * v / (t : ℝ) + r + 2 ≤ 3 * δ * s by linarith only [hv', hr', hr])
      (show 0 ≤ Real.log 6 by positivity), mul_le_mul_of_nonneg_right
        hlog_le (mul_pos hδ hs0).le]
  let e : ℝ := (d₀ : ℝ) + d₁
  have hlog : Real.log 6 + Real.log ((v + e + 1) * 24) ≤ 3 * Real.log s := by
    dsimp only [e]
    rw [← Real.log_mul (by norm_num) (by positivity)]
    have hv_le : 6 * ((v + ((d₀ : ℝ) + d₁) + 1) * 24) ≤ s ^ 2 := by
      linarith only [hv, hd, hs', mul_le_mul_of_nonneg_right hs hs0.le]
    have hlog' := Real.log_le_log (by positivity) hv_le
    rw [Real.log_pow] at hlog'
    push_cast at hlog'
    linarith only [hlog', Real.log_nonneg hs']
  simp only [coverCharge]
  dsimp only [e] at hlog
  linarith only [ha, hb, hsum, mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (d₀ : ℝ) + (d₁ : ℝ) by positivity)]

/-- At a fixed depth, a small positive fraction of roots and both error pools fit into an
arbitrary positive multiple of the scale. -/
lemma eventual_charge {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ (t : ℕ) (δ : ℝ), 0 < t ∧ 0 < δ ∧
      ∀ᶠ s : ℝ in atTop, ∀ (v r d₀ d₁ r₀ r₁ : ℕ),
        (v : ℝ) ≤ C * s → (r : ℝ) ≤ δ * s →
        (d₀ : ℝ) ≤ 2 * s * Real.exp (-9 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        Real.log (2 + (r₀ : ℝ)) ≤ 2 * Real.exp (4 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        (d₁ : ℝ) ≤ 2 * s * Real.exp (-1/4 * (Real.log s) ^ ((1 : ℝ) / 4)) →
        Real.log (2 + (r₁ : ℝ)) ≤ 2 * Real.exp (1/8 * (Real.log s) ^ ((1 : ℝ) / 4)) →
        coverCharge v r t d₀ d₁ r₀ r₁ ≤ ε * Real.log 5 * s := by
  let δ := ε * Real.log 5 / 20
  have hδ : 0 < δ := by unfold δ; positivity
  let t := Nat.ceil (2 * C / δ)
  have hc : 2 * C / δ ≤ (t : ℝ) := Nat.le_ceil _
  have ht : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity) hc
  refine ⟨t, δ, by exact_mod_cast ht, hδ, ?_⟩
  have hbase := one_pool_charge (a := 3/5) (b := 4) (c := 9)
    (by norm_num) (by norm_num) (by norm_num) hδ
  have hfst := one_pool_charge (a := 1/4) (b := 1/8) (c := 1/4)
    (by norm_num) (by norm_num) (by norm_num) hδ
  filter_upwards [hbase, hfst, eventually_ge_atTop (144 * (C + 5)), eventually_ge_atTop 1,
    eventually_ge_atTop (2 / δ)] with s ha hb hs hs' h
  intro v r d₀ d₁ r₀ r₁ hv hr hd₀ hr₀ hd₁ hr₁
  rw [neg_div] at hd₁
  have hd : (d₀ : ℝ) + d₁ ≤ 4 * s := by
    have hls := Real.log_nonneg hs'
    have hs0 : 0 < s := by linarith
    have hleft := hd₀.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (Real.rpow_nonneg hls _))))
    have hright := hd₁.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (Real.rpow_nonneg hls _))))
    linarith only [hleft, hright]
  refine (root_charge ht hc hδ hs hs' h hv hr hd (ha d₀ r₀ hd₀ hr₀)
    (hb d₁ r₁ hd₁ hr₁)).trans_eq ?_
  unfold δ
  ring

/-- The full integer coordinate box has small logarithmic size, including at quadratic radii.
-/
lemma coordinate_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∀ (G : Type) [AddCommGroup G] [DecidableEq G]
      (X Y : Finset G) (a b : ℕ),
        let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
        (X.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
        Real.log (2 + (a : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
        (Y.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
        Real.log (2 + (b : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
        (X.card : ℝ) + Y.card ≤ 4 * s ∧
        ∀ l : ℕ, (l : ℝ) ≤ s ^ 2 →
          (X.card : ℝ) * Real.log (2 * ((l * a : ℕ) : ℝ) + 1) +
          (Y.card : ℝ) * Real.log (2 * ((l * b : ℕ) : ℝ) + 1) ≤ δ * s := by
  have hhalf := half_pos hδ
  have hbase := one_pool_charge (a := 3/5) (b := 4) (c := 9)
    (by norm_num) (by norm_num) (by norm_num) hhalf
  have hfst := one_pool_charge (a := 1/4) (b := 1/8) (c := 1/4)
    (by norm_num) (by norm_num) (by norm_num) hhalf
  filter_upwards [hbase, hfst, eventually_ge_atTop 13] with s ha hb hs
  intro G _ _ X Y a b s₀ u₀ hX hra hY hrb
  have h' := ha _ _ hX hra
  have h'' := hb Y.card b (by rw [show -(1/4) * u₀ = -u₀ / 4 by ring]; exact hY)
    (by rw [show 1/8 * u₀ = u₀ / 8 by ring]; exact hrb)
  have hs' : 1 ≤ s := by linarith
  have hls := Real.log_nonneg hs'
  have hspos : 0 < s := by linarith
  constructor
  · have hx := hX.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (Real.rpow_nonneg hls _))))
    have hy := hY.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.rpow_nonneg hls _)) (by norm_num))))
    linarith only [hx, hy]
  intro l hl
  have bound (r : ℕ) :
      Real.log (2 * ((l * r : ℕ) : ℝ) + 1) ≤ 3 * Real.log s + Real.log (1 + (r : ℝ)) := by
    have hsq : 2 * s ^ 2 ≤ s ^ 3 := by
      linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg s), sq_nonneg s]
    have hle : 2 * ((l * r : ℕ) : ℝ) + 1 ≤ s ^ 3 * (1 + (r : ℝ)) := by
      push_cast
      linarith only [hsq, one_le_pow₀ hs' (n := 2),
        mul_le_mul_of_nonneg_right (show 2 * l ≤
          s ^ 3 by linarith) (Nat.cast_nonneg (α := ℝ) r)]
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    push_cast at hlog ⊢
    linarith only [hls, hlog]
  linarith only [h', h'', mul_le_mul_of_nonneg_left (bound a) (Nat.cast_nonneg X.card),
    mul_le_mul_of_nonneg_left (bound b) (Nat.cast_nonneg Y.card)]

/-- Every fixed linear dilate of the two pools has small logarithmic size. -/
lemma small_dilates {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∀ (G : Type) [AddCommGroup G] [DecidableEq G]
      (E X Y : Finset G) (a b : ℕ),
        let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
        (X.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
        Real.log (2 + (a : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
        (Y.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
        Real.log (2 + (b : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
        0 ∈ E → E ⊆ signedBall a X + signedBall b Y →
        ∀ l : ℕ, (l : ℝ) ≤ 6 * s → Real.log ((l • E).card : ℝ) ≤ δ * s := by
  filter_upwards [coordinate_budget hδ, eventually_ge_atTop 6] with s h hs
  intro G _ _ E X Y a b s₀ u₀ hX hra hY hrb hzero hE l hl
  have he : 0 ∈ l • E := by simpa using nsmul_mem_nsmul (n := l) hzero
  have hle := card_le_card (nsmul_subset_nsmul hE (hE hzero) (le_refl l))
  rw [two_dilate] at hle
  have hz : (0 : ℝ) < (l • E).card := by exact_mod_cast card_pos.mpr ⟨_, he⟩
  apply (Real.log_le_log hz (Nat.cast_le.mpr hle)).trans
  apply (two_pool_ball_log_card_le X Y (l * a) (l * b)).trans
  exact (h G X Y a b hX hra hY hrb).2 l (by nlinarith)

lemma box_of_volume {s : ℝ} (hs : 1 ≤ s) (P : ℕ)
    (hP : Real.log (3 / 2) * s < Real.log (P : ℝ)) (hp : 0 < P)
    {G : Type*} [AddCommGroup G] [DecidableEq G] (E : Finset G) (hE_mem : 0 ∈ E)
    (h : ∀ l : ℕ, (l : ℝ) ≤ 6 * s →
      Real.log ((l • E).card : ℝ) ≤ Real.log (3 / 2) / 4 * s) :
    ∃ l : ℕ, 0 < l ∧ 2 ^ l * (l • E).card ^ 2 < 3 ^ l ∧ ((3 * l) • E).card < P := by
  let l := Nat.ceil s
  have hlo : s ≤ (l : ℝ) := Nat.le_ceil _
  have hhi : (l : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc (n : ℕ) : 0 < (n • E).card :=
    card_pos.mpr ⟨0, by simpa using nsmul_mem_nsmul (n := n) hE_mem⟩
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)
  have hpos := mul_pos hlog (by linarith : 0 < s)
  refine ⟨l, Nat.ceil_pos.mpr (by linarith), ?_, ?_⟩
  · have hbound := h l (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hlo hlog.le
    rw [Real.log_div (by norm_num) (by norm_num)] at hbound hmul hpos
    have hcardl_lt : (2 : ℝ) ^ l * ((l • E).card : ℝ) ^ 2 < 3 ^ l := by
      have := hc l
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      linarith only [hbound, hmul, hpos]
    exact_mod_cast hcardl_lt
  · have hbound := h (3 * l) (by push_cast; linarith)
    have := hc (3 * l)
    have ht : (((3 * l) • E).card : ℝ) < P :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp (by linarith only [hbound, hpos, hP])
    exact_mod_cast ht

/-! ## Choosing the matching parameters -/

private lemma matching_scale (M : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∃ q : ℕ, 1 ≤ q ∧ M ≤ q ∧ (q : ℝ) ^ 50000 ≤ s ∧
      Real.exp ((Real.log s) ^ ((1 : ℝ) / 4) / 4) ≤ q ∧
      100 * Real.log s ≤ (q : ℝ) := by
  have hlim := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100000)
  have hu := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100000)).def
    (by norm_num : (0 : ℝ) < 1 / 100)
  filter_upwards [eventually_gt_atTop 1, hlim.eventually (eventually_ge_atTop 2),
    hlim.eventually (eventually_ge_atTop M), hu.eventually (eventually_ge_atTop 100), hl]
    with s hs hsnd hM hu hl
  let w := s ^ ((1 : ℝ) / 100000)
  let u := (Real.log s) ^ ((1 : ℝ) / 4)
  have hs' : 0 < s := by linarith
  have hls := Real.log_pos hs
  have hw : 0 < w := by unfold w; positivity
  let q := Nat.ceil w
  have hq : w ≤ (q : ℝ) := Nat.le_ceil _
  have hq' : (q : ℝ) < w + 1 := Nat.ceil_lt_add_one hw.le
  refine ⟨q, Nat.ceil_pos.mpr hw, hM.trans hq, ?_, ?_, ?_⟩
  · have hsq : (q : ℝ) ≤ w ^ 2 := by nlinarith only [hsnd, hq', sq_nonneg (w - 2)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hsq 50000).trans_eq ?_
    rw [← pow_mul]
    simpa [w] using Real.rpow_inv_natCast_pow hs'.le (by decide : (100000 : ℕ) ≠ 0)
  · refine le_trans ?_ hq
    unfold w
    rw [Real.rpow_def_of_pos hs', Real.exp_le_exp]
    have hu4 : u ^ 4 = Real.log s := by
      simpa [u] using Real.rpow_inv_natCast_pow hls.le (by decide : (4 : ℕ) ≠ 0)
    change 100 ≤ u at hu
    have hu3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hu 3
    linarith only [hu4, mul_le_mul_of_nonneg_right hu3 (by unfold u; positivity : 0 ≤ u),
      show 0 ≤ u by unfold u; positivity]
  · simp only [Real.norm_eq_abs, abs_of_pos hls, abs_of_pos (Real.rpow_pos_of_pos hs'
      ((1 : ℝ) / 100000))] at hl
    linarith only [hl, hq]

private lemma matching_power {s : ℝ} {q v : ℕ}
    (hs : 1 ≤ s) (hv : (v : ℝ) ≤ s ^ 2) (hq : 100 * Real.log s ≤ (q : ℝ))
    (hq_one : 1 ≤ q) (hq_le : (q : ℝ) ^ 50000 ≤ s) :
    v ^ 12 * (q ^ 10000) ^ 12 < 4 ^ q := by
  have hratio_lt : 1 / 2 < Real.log 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hs' : 0 < s := by linarith
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq_one
  have hpow : (q : ℝ) ^ 10000 ≤ s :=
    (pow_le_pow_right₀ hq' (by decide : 10000 ≤ 50000)).trans hq_le
  have hh : (s ^ 2) ^ 12 * s ^ 12 < (4 : ℝ) ^ q := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow]
    push_cast
    linarith only [hq, hq', mul_le_mul_of_nonneg_left hratio_lt.le (Nat.cast_nonneg q)]
  have h := lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hv 12)
    (pow_le_pow_left₀ (by positivity) hpow 12) (by positivity) (by positivity)) hh
  exact_mod_cast h

private lemma matching_cutoff {q : ℕ} (hq_one : 1 ≤ q)
    (hpow_le : 7 * 15 ^ 6 ≤ q) {s ζ : ℝ} (hs : (q : ℝ) ^ 50000 ≤ s)
    (hz : 0 < ζ) (hζ_le : 1 / ζ ≤ q) :
    ((7 * (2 * (7 * (q ^ 3) ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ ζ * s := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq_one
  have hq' : (7 : ℝ) * 15 ^ 6 ≤ q := by exact_mod_cast hpow_le
  have hle : 2 * (7 * ((q : ℝ) ^ 3) ^ 7) + 1 ≤ 15 * (q : ℝ) ^ 21 := by
    linarith only [one_le_pow₀ hq (n := 21)]
  push_cast
  calc
    _ ≤ 7 * (15 * (q : ℝ) ^ 21) ^ 6 := by gcongr
    _ = 7 * 15 ^ 6 * (q : ℝ) ^ 126 := by rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ (q : ℝ) * (q : ℝ) ^ 126 := by gcongr
    _ ≤ ζ * ((q : ℝ) ^ 128) := by
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mp hζ_le)
        (show 0 ≤ (q : ℝ) ^ 127 by positivity)]
    _ ≤ ζ * s := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hq (by decide : 128 ≤ 50000)).trans hs) hz.le

private lemma matching_budget {C s u : ℝ} {c q N : ℕ} (hs : 0 ≤ s)
    (hq : 1 ≤ q) (hu : Real.exp (u / 4) ≤ q)
    (hc : (c : ℝ) * (q : ℝ) ^ 3 ≤ (C + 2) * s)
    (hC : 3000 * (C + 2) * (N + 1 : ℝ) ≤ q) :
    ((3000 * q * c : ℕ) : ℝ) ≤ s * Real.exp (-u / 4) / (N + 1 : ℝ) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  push_cast
  apply le_of_mul_le_mul_right _ hq'
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 3000 * (q : ℝ) * c * ((N : ℝ) + 1) by positivity)) hq'.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hC hs,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ 3000 * ((N : ℝ) + 1) by positivity)]

lemma matching_parameters (C ζ : ℝ) (hζ : 0 < ζ) (N : ℕ) :
    ∀ᶠ s : ℝ in atTop, ∀ v : ℕ, (v : ℝ) ≤ (C + 1) * s →
      ∃ c d q : ℕ, 0 < c ∧ 0 < d ∧ v ≤ c * d ∧ ((2 * v + 1 : ℕ) : ℝ) ≤ s ^ 2 ∧
        (2 * v + 1) ^ 12 * (q ^ 10000) ^ 12 < 4 ^ q ∧
        d = q ^ 3 ∧ 7 * 15 ^ 6 ≤ q ∧ 1 / ζ ≤ q ∧ (q : ℝ) ^ 50000 ≤ s ∧
        ((3000 * q * c : ℕ) : ℝ) ≤ s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 4) /
          (N + 1 : ℝ) ∧
        ((7 * (2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ ζ * s := by
  let M : ℝ := max (max (7 * 15 ^ 6) (1 / ζ)) (3000 * (C + 2) * (N + 1 : ℝ))
  filter_upwards [matching_scale M, eventually_ge_atTop 1, eventually_ge_atTop (2 * (C + 1) + 1)]
    with s h hs hs'
  intro v hv
  obtain ⟨q, hq, hm, hpow, hu, hlog⟩ := h
  obtain ⟨ha, hb, hc⟩ : 7 * 15 ^ 6 ≤ (q : ℝ) ∧ 1 / ζ ≤ q ∧
      3000 * (C + 2) * (N + 1 : ℝ) ≤ q := by
    unfold M at hm
    simp only [max_le_iff] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  let d := q ^ 3
  let c := v / d + 1
  have hd : 0 < d := by unfold d; positivity
  have hv' : ((2 * v + 1 : ℕ) : ℝ) ≤ s ^ 2 := by
    push_cast
    linarith only [hv, hs, mul_le_mul_of_nonneg_right hs' (show 0 ≤ s by linarith)]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd' : (d : ℝ) ≤ s := by
    unfold d
    push_cast
    exact (pow_le_pow_right₀ hq' (by decide : 3 ≤ 50000)).trans hpow
  refine ⟨c, d, q, Nat.succ_pos _, hd, ?_, hv', matching_power hs hv' hlog hq hpow,
    rfl, by exact_mod_cast ha, hb, hpow,
    matching_budget (by linarith) hq hu ?_ hc, matching_cutoff hq (by exact_mod_cast ha)
      hpow hζ hb⟩
  · have h : v < (v / d + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    exact h.le
  · have h : (c : ℝ) * d ≤ (v : ℝ) + d := by
      have h' : c * d ≤ v + d := by
        unfold c
        rw [add_mul, one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      exact_mod_cast h'
    unfold d at h hd'
    push_cast at h hd'
    linarith only [h, hv, hd']

end TripleSums
