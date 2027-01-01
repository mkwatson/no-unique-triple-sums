/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Compression

/-!
We bound the size of a multiset fibre and construct a permutation of clustered triples that
commutes with permutations of the coordinates. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section PackingLoop

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Packing-halt predicate on `R`: no enlargement by at most `M_mark` marks at radius `M_rad *
r` can pair more than a `θ`-fraction of `R`. -/
def PackingHalted (R F : Finset G) (r M_mark M_rad : ℕ) (θ : ℝ) : Prop :=
  ∀ F_new : Finset G, F_new.card ≤ M_mark →
    ((R.filter fun x => ∃ y ∈ R, y ≠ x ∧
      x - y ∈ ballOn (F ∪ F_new) (M_rad * r)).card : ℝ) ≤ θ * (R.card : ℝ)

/-- One separation shrinkage step: if strictly more than `θ * |R|` elements of `R` have a
distinct partner in `R` within `ballOn Q d`, a maximal `2 d`-separated subset `R' ⊆ R` shrinks
by at least `1 - θ / 2` and covers `R` within `ballOn Q (2 * d)`. -/
lemma shrink_separated_cover (R Q : Finset G) (d : ℕ) (θ : ℝ)
    (hpair : θ * (R.card : ℝ) <
      ((R.filter fun x => ∃ y ∈ R, y ≠ x ∧ x - y ∈ ballOn Q d).card : ℝ)) :
    ∃ R' ⊆ R,
      (∀ x ∈ R', ∀ y ∈ R', x - y ∈ ballOn Q (2 * d) → x = y) ∧
      (∀ x ∈ R, ∃ t ∈ R', x - t ∈ ballOn Q (2 * d)) ∧
      (R'.card : ℝ) ≤ (1 - θ / 2) * (R.card : ℝ) := by
  classical
  let S := R.filter fun x => ∃ y ∈ R, y ≠ x ∧ x - y ∈ ballOn Q d
  let Sep (U : Finset G) : Prop :=
    ∀ x ∈ U, ∀ y ∈ U, x - y ∈ ballOn Q (2 * d) → x = y
  let Fam := R.powerset.filter Sep
  have hne : Fam.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ hx => by simp at hx⟩⟩
  obtain ⟨R', hR'Fam, hR'max⟩ := Fam.exists_max_image Finset.card hne
  obtain ⟨hR'pow, hR'sep⟩ := Finset.mem_filter.mp hR'Fam
  have hR'R : R' ⊆ R := Finset.mem_powerset.mp hR'pow
  have hcov : ∀ x ∈ R, ∃ t ∈ R', x - t ∈ ballOn Q (2 * d) := by
    intro x hxR
    by_cases hxR' : x ∈ R'
    · exact ⟨x, hxR', by rw [sub_self]; exact zero_mem_ballOn _ _⟩
    · by_contra hno
      push Not at hno
      have hsep_ins : Sep (insert x R') := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · rfl
        · exact absurd hab (hno b hb')
        · exact absurd (ballOn_sub_symm hab) (hno a ha')
        · exact hR'sep a ha' b hb' hab
      have hmem : insert x R' ∈ Fam := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxR hR'R), hsep_ins⟩
      have hle := hR'max (insert x R') hmem
      rw [Finset.card_insert_of_notMem hxR'] at hle
      omega
  have hex : ∀ x : ↥(S ∩ R'), ∃ y ∈ R, y ≠ x.val ∧ x.val - y ∈ ballOn Q d :=
    fun x => (Finset.mem_filter.mp (Finset.mem_inter.mp x.prop).1).2
  choose p hpR hpne hpdiff using hex
  have hp_notR' : ∀ x : ↥(S ∩ R'), p x ∉ R' := by
    intro x hmem
    have hballOn_mem : x.val - p x ∈ ballOn Q (2 * d) :=
      ballOn_mono Subset.rfl (by omega) (hpdiff x)
    exact hpne x (hR'sep x.val (Finset.mem_inter.mp x.prop).2 (p x) hmem hballOn_mem).symm
  have hp_inj : Function.Injective p := by
    intro x₁ x₂ heq
    have hpdiffSpec' := hpdiff x₁
    have hpdiffSpec := hpdiff x₂
    rw [heq] at hpdiffSpec'
    have hsub := sub_mem_ballOn hpdiffSpec' hpdiffSpec
    rw [show x₁.val - p x₂ - (x₂.val - p x₂) =
      x₁.val - x₂.val by abel, ← two_mul] at hsub
    exact Subtype.ext (hR'sep x₁.val (Finset.mem_inter.mp x₁.prop).2
      x₂.val (Finset.mem_inter.mp x₂.prop).2 hsub)
  have hcard_inter : (S ∩ R').card ≤ (R \ R').card := by
    have himg : Finset.univ.image p ⊆ R \ R' := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_sdiff.mpr ⟨hpR x, hp_notR' x⟩
    calc (S ∩ R').card = Fintype.card ↥(S ∩ R') := (Fintype.card_coe _).symm
      _ = (Finset.univ.image p).card := by
          rw [Finset.card_image_of_injective _ hp_inj]; simp
      _ ≤ (R \ R').card := Finset.card_le_card himg
  have hcard_sdiff : (S \ R').card ≤ (R \ R').card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl)
  have hS_le : S.card ≤ 2 * (R \ R').card := by
    have hdis : Disjoint (S ∩ R') (S \ R') := disjoint_left.mpr fun x hballOn_mem hpdiffSpec =>
      (Finset.mem_sdiff.mp hpdiffSpec).2 (Finset.mem_inter.mp hballOn_mem).2
    have hsplit : (S ∩ R').card + (S \ R').card = S.card := by
      rw [← Finset.card_union_of_disjoint hdis]
      congr 1; ext x; by_cases hx : x ∈ R' <;> simp [hx]
    omega
  have hRR' : (R \ R').card + R'.card = R.card := Finset.card_sdiff_add_card_eq_card hR'R
  refine ⟨R', hR'R, hR'sep, hcov, ?_⟩
  have hcardS_le : (S.card : ℝ) ≤ 2 * ((R.card : ℝ) - (R'.card : ℝ)) := by
    have : S.card + 2 * R'.card ≤ 2 * R.card := by omega
    have hR' : (S.card : ℝ) + 2 * (R'.card : ℝ) ≤ 2 * (R.card : ℝ) := by exact_mod_cast this
    linarith
  linarith

/-- Iterated packing-halt loop: after at most `T_max` steps, either `R'` is `PackingHalted` or
`|R'| ≤ (1 - θ / 2) ^ T_max * |R|`. -/
theorem packing_halt_loop
    (A R F : Finset G) (r M_mark M_rad : ℕ) (θ : ℝ)
    (hMrad : 1 ≤ M_rad) (hθ1 : θ ≤ 1)
    (hcov : A ⊆ R + ballOn F r) (T_max : ℕ) :
    ∃ (R' F' : Finset G) (r' : ℕ),
      R' ⊆ R ∧ F ⊆ F' ∧ r ≤ r' ∧
      A ⊆ R' + ballOn F' r' ∧
      (F' \ F).card ≤ T_max * M_mark ∧
      r' ≤ (2 * M_rad + 1) ^ T_max * r ∧
      (PackingHalted R' F' r' M_mark M_rad θ ∨
        (R'.card : ℝ) ≤ (1 - θ / 2) ^ T_max * (R.card : ℝ)) := by
  induction T_max with
  | zero =>
    refine ⟨R, F, r, Subset.rfl, Subset.rfl, le_rfl, hcov, by simp, by simp,
      Or.inr (by simp)⟩
  | succ k ih =>
    obtain ⟨R₁, F₁, r₁, hR₁R, hFF₁, hrr₁, hcov₁, hF₁diff, hr₁le, hstate⟩ := ih
    rcases hstate with hhalt | hshrink
    · refine ⟨R₁, F₁, r₁, hR₁R, hFF₁, hrr₁, hcov₁,
        hF₁diff.trans (Nat.mul_le_mul_right M_mark (Nat.le_succ k)),
        hr₁le.trans (Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))),
        Or.inl hhalt⟩
    · by_cases hok : PackingHalted R₁ F₁ r₁ M_mark M_rad θ
      · refine ⟨R₁, F₁, r₁, hR₁R, hFF₁, hrr₁, hcov₁,
          hF₁diff.trans (Nat.mul_le_mul_right M_mark (Nat.le_succ k)),
          hr₁le.trans (Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))),
          Or.inl hok⟩
      · unfold PackingHalted at hok
        push Not at hok
        obtain ⟨F_new, hFnew_card, hpair⟩ := hok
        obtain ⟨R₂, hR₂R₁, _, hR₁cov, hR₂card⟩ :=
          shrink_separated_cover R₁ (F₁ ∪ F_new) (M_rad * r₁) θ hpair
        let F₂ := F₁ ∪ F_new
        let r₂ := (2 * M_rad + 1) * r₁
        have hFF₂ : F ⊆ F₂ := hFF₁.trans Finset.subset_union_left
        have hrr₂ : r ≤ r₂ := hrr₁.trans (Nat.le_mul_of_pos_left r₁ (by omega))
        have hcov₂ : A ⊆ R₂ + ballOn F₂ r₂ := by
          intro a ha
          obtain ⟨x, hxR₁, e₁, he₁, hax⟩ := Finset.mem_add.mp (hcov₁ ha)
          obtain ⟨t, htR₂, hxt⟩ := hR₁cov x hxR₁
          refine Finset.mem_add.mpr ⟨t, htR₂, (x - t) + e₁, ?_, by rw [← hax]; abel⟩
          have hballOn_mem : x - t ∈ ballOn F₂ (2 * (M_rad * r₁)) := hxt
          have hballOn_mem' : e₁ ∈ ballOn F₂ r₁ :=
            ballOn_mono Finset.subset_union_left le_rfl he₁
          have hadd := add_mem_ballOn hballOn_mem hballOn_mem'
          rwa [show 2 * (M_rad * r₁) + r₁ = r₂ by dsimp only [r₂]; ring] at hadd
        have hF₂diff : (F₂ \ F).card ≤ (k + 1) * M_mark := by
          have hsub : F₂ \ F ⊆ (F₁ \ F) ∪ F_new := fun x hx => by
            obtain ⟨hx₂, hxnF⟩ := Finset.mem_sdiff.mp hx
            rcases Finset.mem_union.mp hx₂ with hballOn_mem | hballOn_mem'
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hballOn_mem, hxnF⟩)
            · exact Finset.mem_union_right _ hballOn_mem'
          calc (F₂ \ F).card ≤ ((F₁ \ F) ∪ F_new).card := Finset.card_le_card hsub
            _ ≤ (F₁ \ F).card + F_new.card := Finset.card_union_le _ _
            _ ≤ k * M_mark + M_mark := Nat.add_le_add hF₁diff hFnew_card
            _ = (k + 1) * M_mark := by ring
        have hr₂le : r₂ ≤ (2 * M_rad + 1) ^ (k + 1) * r := by
          dsimp only [r₂]
          rw [pow_succ', mul_assoc]
          exact Nat.mul_le_mul_left _ hr₁le
        have hR₂shrink : (R₂.card : ℝ) ≤ (1 - θ / 2) ^ (k + 1) * (R.card : ℝ) := by
          have hq_nn : 0 ≤ 1 - θ / 2 := by linarith
          calc (R₂.card : ℝ) ≤ (1 - θ / 2) * (R₁.card : ℝ) := hR₂card
            _ ≤ (1 - θ / 2) * ((1 - θ / 2) ^ k * (R.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hshrink hq_nn
            _ = (1 - θ / 2) ^ (k + 1) * (R.card : ℝ) := by rw [pow_succ']; ring
        exact ⟨R₂, F₂, r₂, hR₂R₁.trans hR₁R, hFF₂, hrr₂, hcov₂, hF₂diff,
          hr₂le,
          Or.inr hR₂shrink⟩

end PackingLoop

section NoClosedBox

variable {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]

/-- A cheap signed ball forbids any sum-closed triple box of fibres via `closedBox_minFac_le`.
-/
theorem no_closedBox_of_signedBall_bound
    {F : Finset H} {r k : ℕ} (hk : 1 ≤ k)
    (U : Fin 3 → Finset H) (x : Fin 3 → H)
    (hne : ∀ i, (U i).Nonempty)
    (hsub : ∀ i, U i ⊆ {x i} + ballOn F r)
    (hdom : 2 * Real.log ((ballOn F (k * r)).card : ℝ) < (k : ℝ) * Real.log (3 / 2 : ℝ))
    (hP : Real.log ((ballOn F (3 * k * r)).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ)) :
    ¬ ClosedBox U := by
  intro hclosed
  have hBcard : ∀ m : ℕ, (m • ballOn F r).card = (ballOn F (m * r)).card := by
    intro m; rw [nsmul_ballOn]
  have hpos : ∀ m : ℕ, (0 : ℝ) < ((ballOn F m).card : ℝ) := fun m =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_ballOn F m⟩)
  have hdom_nat : 2 ^ k * (k • ballOn F r).card ^ 2 < 3 ^ k := by
    rw [hBcard k]
    have hleft : Real.log (((ballOn F (k * r)).card : ℝ) ^ 2) <
        Real.log ((3 / 2 : ℝ) ^ k) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      exact hdom
    have hlt := (Real.log_lt_log_iff (pow_pos (hpos (k * r)) 2) (by positivity)).mp hleft
    have hmul : (2 : ℝ) ^ k * ((ballOn F (k * r)).card : ℝ) ^ 2 < (3 : ℝ) ^ k := by
      rw [div_pow] at hlt
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have := (lt_div_iff₀ h2pos).mp hlt
      linarith
    exact_mod_cast hmul
  have hP_le := closedBox_minFac_le (h := 3) (by decide)
    (ballOn F r) U x hne hsub hclosed hk hdom_nat
  rw [hBcard (3 * k)] at hP_le
  have hP_pos : (0 : ℝ) < ((Nat.card H).minFac : ℝ) :=
    Nat.cast_pos.mpr (Nat.minFac_pos (Nat.card H))
  have hlog_le : Real.log ((Nat.card H).minFac : ℝ) ≤
      Real.log ((ballOn F (3 * k * r)).card : ℝ) :=
    Real.log_le_log hP_pos (by exact_mod_cast hP_le)
  linarith

end NoClosedBox

section ClustersAndBijection

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Unordered 3-element multisets on a finite subset `R`. -/
abbrev Bag3 (R : Finset G) := {M : Multiset ↥R // M.card = 3}

/-- The sum of a 3-multiset in `R`. -/
def bag3Sum {R : Finset G} (M : Bag3 R) : G :=
  (M.val.map Subtype.val).sum

/-- Convert an ordered triple `u : Fin 3 → ↥R` to `Bag3 R`. -/
def toBag3 {R : Finset G} (u : Fin 3 → ↥R) : Bag3 R :=
  ⟨bag u, by simp [bag]⟩

omit [DecidableEq G] in
lemma bag3Sum_toBag3 {R : Finset G} (u : Fin 3 → ↥R) :
    bag3Sum (toBag3 u) = ∑ i : Fin 3, (u i).val :=
  bag_sum u

omit [AddCommGroup G] [DecidableEq G] in
lemma exists_tuple_of_bag3 {R : Finset G} (M : Bag3 R) :
    ∃ u : Fin 3 → ↥R, toBag3 u = M := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep M.val
  have hlen : l.length = 3 := by
    have := M.prop; rw [← hl] at this; simpa using this
  let u : Fin 3 → ↥R := fun i => l[i.val]'(hlen.symm ▸ i.isLt)
  refine ⟨u, Subtype.ext ?_⟩
  change (↑(List.ofFn u) : Multiset ↥R) = M.val
  rw [← hl]
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro i hleft _
    have hi : i < 3 := by simpa using hleft
    interval_cases i <;> rfl

/-- Explicit `Fintype` instance on `Bag3 R` as the image of `Fin 3 → ↥R`. -/
noncomputable instance instFintypeBag3 {R : Finset G} : Fintype (Bag3 R) where
  elems := Finset.univ.image (toBag3 (R := R))
  complete M := by
    obtain ⟨u, rfl⟩ := exists_tuple_of_bag3 M
    exact Finset.mem_image_of_mem _ (Finset.mem_univ u)

private lemma clusters_general {U : Type*} [Fintype U] [DecidableEq U]
    {E : Finset G} (hE0 : 0 ∈ E) (hEsym : -E = E) (s : U → G)
    (hnear : ∀ a : U, 2 ≤ (Finset.univ.filter fun b => s b - s a ∈ E).card) :
    ∃ f : U → U, (∀ a, 2 ≤ (Finset.univ.filter fun b => f b = f a).card) ∧
      ∀ a b, f a = f b → s a - s b ∈ 4 • E := by
  classical
  let N (a : U) := Finset.univ.filter fun b => s b - s a ∈ E
  have hmem (a b : U) : b ∈ N a ↔ s b - s a ∈ E := by simp [N]
  have hself (a : U) : a ∈ N a := (hmem a a).mpr (by simpa using hE0)
  have hsym (a b : U) : b ∈ N a → a ∈ N b := fun h => by
    have hmemSpec := (hmem a b).mp h
    exact (hmem b a).mpr (by rw [← hEsym]; simpa [neg_sub] using Finset.neg_mem_neg hmemSpec)
  let Disj (S : Finset U) := ∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ N a, z ∈ N b → a = b
  let Fam := Finset.univ.filter Disj
  have hne : Fam.Nonempty := ⟨∅, by simp [Fam, Disj]⟩
  obtain ⟨S, hSFam, hSmax⟩ := Fam.exists_max_image Finset.card hne
  have hdis := (Finset.mem_filter.mp hSFam).2
  have htouch : ∀ x : U, ∃ a ∈ S, ∃ z ∈ N a, z ∈ N x := by
    intro x
    by_contra hfail
    push Not at hfail
    have hxS : x ∉ S := fun hx => hfail x hx x (hself x) (hself x)
    have hdis_ins : Disj (insert x S) := by
      intro a ha b hb z hza hzb
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · exact absurd hza (hfail b hb' z hzb)
      · exact absurd hzb (hfail a ha' z hza)
      · exact hdis a ha' b hb' z hza hzb
    have hle := hSmax (insert x S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdis_ins⟩)
    rw [Finset.card_insert_of_notMem hxS] at hle
    omega
  choose ctr hctrS hmid hmid_c hmid_x using htouch
  have hctr_diff : ∀ x : U, s x - s (ctr x) ∈ 2 • E := by
    intro x
    have hE_mem' : s (hmid x) - s (ctr x) ∈ E := (hmem _ _).mp (hmid_c x)
    have hE_mem : s x - s (hmid x) ∈ E := (hmem _ _).mp (hsym _ _ (hmid_x x))
    rw [show s x - s (ctr x) = (s x - s (hmid x)) + (s (hmid x) - s (ctr x)) by abel,
      two_nsmul]
    exact Finset.add_mem_add hE_mem hE_mem'
  let f (x : U) : U :=
    if h : ∃ a ∈ S, x ∈ N a then Classical.choose h else ctr x
  have hf_in_N : ∀ a ∈ S, ∀ b ∈ N a, f b = a := by
    intro a ha b hb
    have hex : ∃ c ∈ S, b ∈ N c := ⟨a, ha, hb⟩
    have hf_eq : f b = Classical.choose hex := by simp only [f, hex, ↓reduceDIte]
    rw [hf_eq]
    have hspec := Classical.choose_spec hex
    exact hdis _ hspec.1 a ha b hspec.2 hb
  have hf_diff : ∀ x : U, s x - s (f x) ∈ 2 • E := by
    intro x
    dsimp only [f]
    split_ifs with hex
    · have hspec := Classical.choose_spec hex
      have hE_mem' : s x - s (Classical.choose hex) ∈ E := (hmem _ _).mp hspec.2
      rw [two_nsmul]
      simpa using Finset.add_mem_add hE_mem' hE0
    · exact hctr_diff x
  have hf_S : ∀ x : U, f x ∈ S := by
    intro x
    dsimp only [f]
    split_ifs with hex
    · exact (Classical.choose_spec hex).1
    · exact hctrS x
  refine ⟨f, ?_, ?_⟩
  · intro x
    let a := f x
    have haS : a ∈ S := hf_S x
    have hsub : N a ⊆ Finset.univ.filter fun b => f b = a := fun b hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_in_N a haS b hb⟩
    exact (hnear a).trans (Finset.card_le_card hsub)
  · intro a b hab
    have hmemSpec := hf_diff a
    have hE_mem := hf_diff b
    rw [hab] at hmemSpec
    have hneg : -(s b - s (f b)) ∈ 2 • E := by
      rw [two_nsmul] at hE_mem ⊢
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp hE_mem
      rw [← huv, neg_add]
      exact Finset.add_mem_add (hEsym ▸ Finset.neg_mem_neg hu) (hEsym ▸ Finset.neg_mem_neg hv)
    have hsum : (s a - s (f b)) + -(s b - s (f b)) ∈ (2 • E) + (2 • E) :=
      Finset.add_mem_add hmemSpec hneg
    rw [← add_nsmul] at hsum
    simpa [show s a - s (f b) + -(s b - s (f b)) = s a - s b by abel] using hsum

/-- Partition `Bag3 R` into clusters of cardinality at least `2` and sum diameter `ballOn F (24
* r)`, given `Uniform A 3 2` and absence of closed triple boxes. -/
theorem cluster_partition_of_cover
    {A R F : Finset G} {r : ℕ}
    (hunif : Uniform A 3 2)
    (hcov : ∀ a ∈ A, ∃ t ∈ R, a - t ∈ ballOn F r)
    (hnoBox : ∀ t : Fin 3 → ↥R,
      ¬ ClosedBox (fun i : Fin 3 => A.filter fun a => a - (t i).val ∈ ballOn F r)) :
    ∃ cl : Bag3 R → Bag3 R,
      (∀ M : Bag3 R, 2 ≤ (Finset.univ.filter fun M' : Bag3 R => cl M' = cl M).card) ∧
      (∀ M₁ M₂ : Bag3 R, cl M₁ = cl M₂ →
        bag3Sum M₁ - bag3Sum M₂ ∈ ballOn F (24 * r)) := by
  have hBsym : -(ballOn F r) = ballOn F r := neg_ballOn F r
  have hE0 : (0 : G) ∈ ballOn F (6 * r) := zero_mem_ballOn F (6 * r)
  have hEsym : -(ballOn F (6 * r)) = ballOn F (6 * r) := neg_ballOn F (6 * r)
  have hnear : ∀ M : Bag3 R,
      2 ≤ (Finset.univ.filter fun M' : Bag3 R =>
        bag3Sum M' - bag3Sum M ∈ ballOn F (6 * r)).card := by
    intro M
    obtain ⟨t, rfl⟩ := exists_tuple_of_bag3 M
    obtain ⟨u, hne, hdiff⟩ := proj_triple hBsym hunif hcov hnoBox t
    rw [nsmul_ballOn] at hdiff
    have hM1 : toBag3 t ∈ Finset.univ.filter fun M' : Bag3 R =>
        bag3Sum M' - bag3Sum (toBag3 t) ∈ ballOn F (6 * r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [sub_self]; exact hE0⟩
    have hM2 : toBag3 u ∈ Finset.univ.filter fun M' : Bag3 R =>
        bag3Sum M' - bag3Sum (toBag3 t) ∈ ballOn F (6 * r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rwa [bag3Sum_toBag3, bag3Sum_toBag3]⟩
    have hne' : toBag3 u ≠ toBag3 t := fun h => hne (congrArg Subtype.val h)
    have hpair : ({toBag3 u, toBag3 t} : Finset (Bag3 R)) ⊆
        Finset.univ.filter fun M' : Bag3 R =>
          bag3Sum M' - bag3Sum (toBag3 t) ∈ ballOn F (6 * r) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hM2
      · rw [Finset.mem_singleton.mp hx']; exact hM1
    calc 2 = ({toBag3 u, toBag3 t} : Finset (Bag3 R)).card := (Finset.card_pair hne').symm
      _ ≤ _ := Finset.card_le_card hpair
  obtain ⟨cl, hcard, hdiam⟩ := clusters_general hE0 hEsym bag3Sum hnear
  refine ⟨cl, hcard, fun M₁ M₂ h => ?_⟩
  have hdiamSpec := hdiam M₁ M₂ h
  rwa [nsmul_ballOn, show 4 * (6 * r) = 24 * r by ring] at hdiamSpec

private lemma cyclic_shift_of_card_ge_two {α : Type*}
    (S : Finset α) (hS : 2 ≤ S.card) :
    ∃ f : Equiv.Perm ↥S, ∀ x : ↥S, f x ≠ x := by
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  have hpos : 0 < S.card := by omega
  let step : Equiv.Perm (Fin S.card) :=
    { toFun := fun i => ⟨(i.val + 1) % S.card, Nat.mod_lt _ hpos⟩
      invFun := fun i => ⟨(i.val + S.card - 1) % S.card, Nat.mod_lt _ hpos⟩
      left_inv := fun i => by
        apply Fin.ext
        change ((i.val + 1) % S.card + S.card - 1) % S.card = i.val
        by_cases h : i.val + 1 < S.card
        · rw [Nat.mod_eq_of_lt h,
            show i.val + 1 + S.card - 1 = i.val + S.card by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hi : i.val + 1 = S.card := by omega
          rw [hi, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega : S.card - 1 < S.card)]
          omega
      right_inv := fun i => by
        apply Fin.ext
        change ((i.val + S.card - 1) % S.card + 1) % S.card = i.val
        by_cases h : i.val = 0
        · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : S.card - 1 < S.card),
            show S.card - 1 + 1 = S.card by omega, Nat.mod_self]
        · rw [show i.val + S.card - 1 = (i.val - 1) + S.card by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < S.card),
            show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt] }
  refine ⟨e.trans (step.trans e.symm), fun x hx => ?_⟩
  have hstep_eq : step (e x) = e x := by
    have := congrArg e hx
    simpa [Equiv.trans_apply] using this
  have hcarde_eq : ((e x).val + 1) % S.card = (e x).val := congrArg Fin.val hstep_eq
  by_cases hlt : (e x).val + 1 < S.card
  · rw [Nat.mod_eq_of_lt hlt] at hcarde_eq; omega
  · have hi : (e x).val + 1 = S.card := by omega
    rw [hi, Nat.mod_self] at hcarde_eq; omega

/-! ### Proof of `s3_equivariant_bijection_of_clusters` -/

private def embBag3 {R rest : Finset G} (hsub : rest ⊆ R) (M : Bag3 rest) : Bag3 R :=
  ⟨M.val.map fun x => ⟨x.val, hsub x.prop⟩, by simp [M.prop]⟩

omit [DecidableEq G] in
private lemma bag3Sum_embBag3_toBag3 {R rest : Finset G} (hsub : rest ⊆ R)
    (u : Fin 3 → ↥rest) :
    bag3Sum (embBag3 hsub (toBag3 u)) = ∑ i : Fin 3, (u i).val := by
  have hleft : embBag3 hsub (toBag3 u) =
      toBag3 (fun i => (⟨(u i).val, hsub (u i).prop⟩ : ↥R)) := by
    apply Subtype.ext
    simp [embBag3, toBag3, bag]
  rw [hleft, bag3Sum_toBag3]

omit [AddCommGroup G] [DecidableEq G] in
private lemma toBag3_val_eq_map_univ {rest : Finset G} (u : Fin 3 → ↥rest) :
    (toBag3 u).val = (Finset.univ : Finset (Fin 3)).val.map u := by
  have huniv :
      (Finset.univ : Finset (Fin 3)).val = (↑([(0 : Fin 3), 1, 2] : List (Fin 3))) := by
    decide
  rw [huniv]
  simp [toBag3, bag, List.ofFn_succ, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]

omit [AddCommGroup G] [DecidableEq G] in
private lemma toBag3_comp_perm {rest : Finset G}
    (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ↥rest) :
    toBag3 (u ∘ σ) = toBag3 u := by
  apply Subtype.ext
  rw [toBag3_val_eq_map_univ, toBag3_val_eq_map_univ, ← Multiset.map_map]
  have hmap : (Finset.univ : Finset (Fin 3)).val.map σ = (Finset.univ : Finset (Fin 3)).val := by
    have huniv_eq : (Finset.univ : Finset (Fin 3)).map σ.toEmbedding = Finset.univ := by
      ext i; simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and,
        iff_true]; exact ⟨σ.symm i, σ.apply_symm_apply i⟩
    have hcongr := congrArg Finset.val huniv_eq
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using hcongr
  rw [hmap]

omit [AddCommGroup G] [DecidableEq G] in
private lemma nodup_toBag3_iff {rest : Finset G} (u : Fin 3 → ↥rest) :
    (toBag3 u).val.Nodup ↔ Function.Injective u := by
  change (↑(List.ofFn u) : Multiset ↥rest).Nodup ↔ Function.Injective u
  rw [Multiset.coe_nodup, List.nodup_ofFn]

private noncomputable def ordBag {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (M : Bag3 rest) (hnd : M.val.Nodup) : Fin 3 ↪ ↥rest :=
  let S : Finset (Fin rest.card) := M.val.toFinset.image eR
  have hcard : S.card = 3 := by
    rw [Finset.card_image_of_injective _ eR.injective,
      Multiset.toFinset_card_of_nodup hnd, M.prop]
  (S.orderEmbOfFin hcard).toEmbedding.trans eR.symm.toEmbedding

omit [AddCommGroup G] in
private lemma ordBag_congr {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    {M₁ M₂ : Bag3 rest} (hleft : M₁.val.Nodup) (hright : M₂.val.Nodup)
    (heq : M₁ = M₂) (i : Fin 3) :
    ordBag eR M₁ hleft i = ordBag eR M₂ hright i := by
  subst heq; rfl

omit [AddCommGroup G] in
private lemma ordBag_toBag3 {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (M : Bag3 rest) (hnd : M.val.Nodup) :
    toBag3 (fun i => ordBag eR M hnd i) = M := by
  apply Subtype.ext
  change (↑(List.ofFn fun i => ordBag eR M hnd i) : Multiset ↥rest) = M.val
  have hnd' : (↑(List.ofFn fun i => ordBag eR M hnd i) : Multiset ↥rest).Nodup := by
    rw [Multiset.coe_nodup, List.nodup_ofFn]
    exact (ordBag eR M hnd).injective
  apply (Multiset.Nodup.ext hnd' hnd).mpr
  intro x
  let S : Finset (Fin rest.card) := M.val.toFinset.image eR
  have hcard : S.card = 3 := by
    rw [Finset.card_image_of_injective _ eR.injective,
      Multiset.toFinset_card_of_nodup hnd, M.prop]
  have hrg := Finset.range_orderEmbOfFin S hcard
  have hord_eval : ∀ i : Fin 3, ordBag eR M hnd i = eR.symm (S.orderEmbOfFin hcard i) :=
    fun _ => rfl
  simp only [Multiset.mem_coe, List.mem_ofFn, hord_eval]
  constructor
  · rintro ⟨i, rfl⟩
    have hi : S.orderEmbOfFin hcard i ∈ S := Finset.orderEmbOfFin_mem S hcard i
    obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hi
    rw [← hyEq, eR.symm_apply_apply]
    exact Multiset.mem_toFinset.mp hy
  · intro hx
    have he : eR x ∈ Set.range (S.orderEmbOfFin hcard) := by
      rw [hrg]
      exact Finset.mem_image_of_mem eR (Multiset.mem_toFinset.mpr hx)
    obtain ⟨i, hi⟩ := he
    exact ⟨i, by rw [hi, eR.symm_apply_apply]⟩

omit [AddCommGroup G] in
private lemma exists_sortPerm {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (u : Fin 3 → ↥rest) (hnd : (toBag3 u).val.Nodup) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, ordBag eR (toBag3 u) hnd (σ i) = u i := by
  have hu_inj : Function.Injective u := (nodup_toBag3_iff u).mp hnd
  have hmem : ∀ i : Fin 3, ∃ j : Fin 3, ordBag eR (toBag3 u) hnd j = u i := by
    intro i
    have htoBag3_mem : u i ∈ (toBag3 u).val :=
      Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [← ordBag_toBag3 eR (toBag3 u) hnd] at htoBag3_mem
    exact List.mem_ofFn.mp (Multiset.mem_coe.mp htoBag3_mem)
  choose g hg using hmem
  have hg_inj : Function.Injective g := fun i₁ i₂ heq =>
    hu_inj ((hg i₁).symm.trans ((congrArg (ordBag eR (toBag3 u) hnd) heq).trans (hg i₂)))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), hg⟩

private noncomputable def sortPerm {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (u : Fin 3 → ↥rest) (hnd : (toBag3 u).val.Nodup) : Equiv.Perm (Fin 3) :=
  Classical.choose (exists_sortPerm eR u hnd)

omit [AddCommGroup G] in
private lemma sortPerm_eq {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (u : Fin 3 → ↥rest) (hnd : (toBag3 u).val.Nodup) (i : Fin 3) :
    ordBag eR (toBag3 u) hnd (sortPerm eR u hnd i) = u i :=
  Classical.choose_spec (exists_sortPerm eR u hnd) i

omit [AddCommGroup G] in
private lemma sortPerm_uniq {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (u : Fin 3 → ↥rest) (hnd : (toBag3 u).val.Nodup) (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ i, ordBag eR (toBag3 u) hnd (σ i) = u i) :
    σ = sortPerm eR u hnd :=
  Equiv.ext fun i =>
    (ordBag eR (toBag3 u) hnd).injective ((hσ i).trans (sortPerm_eq eR u hnd i).symm)

omit [AddCommGroup G] in
private lemma exists_cluster_perm {R rest : Finset G}
    (clBad : Bag3 rest → Bag3 R) (D D_star : Finset (Bag3 rest))
    (hD_star : D_star = D.filter fun M => 2 ≤ (D.filter fun M' => clBad M' = clBad M).card) :
    ∃ τ : Equiv.Perm ↥D_star,
      (∀ M : ↥D_star, clBad (τ M).val = clBad M.val) ∧
      (∀ M : ↥D_star, τ M ≠ M) := by
  have hcl_perm : ∀ c : Bag3 R,
      ∃ f : Equiv.Perm ↥(D_star.filter fun M => clBad M = c), ∀ x, f x ≠ x := by
    intro c
    let Fc := D_star.filter fun M => clBad M = c
    by_cases hne : Fc.Nonempty
    · obtain ⟨M₀, hM₀⟩ := hne
      obtain ⟨hM₀D, hM₀c⟩ := Finset.mem_filter.mp hM₀
      rw [hD_star] at hM₀D
      have hge2 : 2 ≤ (D.filter fun M' => clBad M' = c).card := by
        rw [← hM₀c]; exact (Finset.mem_filter.mp hM₀D).2
      have hFc_eq : Fc = D.filter fun M' => clBad M' = c := by
        ext M
        simp only [Fc, hD_star, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hleft, _⟩, hright⟩; exact ⟨hleft, hright⟩
        · rintro ⟨hleft, hright⟩; exact ⟨⟨hleft, by rwa [hright]⟩, hright⟩
      rw [← hFc_eq] at hge2
      exact cyclic_shift_of_card_ge_two Fc hge2
    · have hempty : Fc = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨Equiv.refl _, fun x => ?_⟩
      have hx : x.val ∈ (∅ : Finset (Bag3 rest)) := by simpa [Fc, hempty] using x.prop
      exact absurd hx (Finset.notMem_empty _)
  choose fcl hfcl_ne using hcl_perm
  let τFun (M : ↥D_star) : ↥D_star :=
    ⟨(fcl (clBad M.val) ⟨M.val, Finset.mem_filter.mpr ⟨M.prop, rfl⟩⟩).val,
      (Finset.mem_filter.mp
        (fcl (clBad M.val) ⟨M.val, Finset.mem_filter.mpr ⟨M.prop, rfl⟩⟩).prop).1⟩
  let τInv (M : ↥D_star) : ↥D_star :=
    ⟨((fcl (clBad M.val)).symm ⟨M.val, Finset.mem_filter.mpr ⟨M.prop, rfl⟩⟩).val,
      (Finset.mem_filter.mp
        ((fcl (clBad M.val)).symm ⟨M.val, Finset.mem_filter.mpr ⟨M.prop, rfl⟩⟩).prop).1⟩
  have hτ_cl : ∀ M : ↥D_star, clBad (τFun M).val = clBad M.val := fun M =>
    (Finset.mem_filter.mp
      (fcl (clBad M.val) ⟨M.val, Finset.mem_filter.mpr ⟨M.prop, rfl⟩⟩).prop).2
  have hτInv_cl : ∀ M : ↥D_star, clBad (τInv M).val = clBad M.val := fun M =>
    (Finset.mem_filter.mp
      ((fcl (clBad M.val)).symm ⟨M.val, Finset.mem_filter.mpr ⟨M.prop, rfl⟩⟩).prop).2
  let τ : Equiv.Perm ↥D_star :=
    { toFun := τFun
      invFun := τInv
      left_inv := fun M => by
        apply Subtype.ext
        have hc := hτ_cl M
        dsimp only [τInv, τFun]
        have hcast : ∀ (c₁ c₂ : Bag3 R) (h : c₁ = c₂)
            (x : ↥(D_star.filter fun N => clBad N = c₁)),
            ((fcl c₂).symm ⟨x.val, by simpa [h] using x.prop⟩).val =
              ((fcl c₁).symm x).val := by rintro c _ rfl x; rfl
        rw [hcast (clBad M.val) _ hc.symm]
        exact congrArg Subtype.val ((fcl (clBad M.val)).symm_apply_apply _)
      right_inv := fun M => by
        apply Subtype.ext
        have hc := hτInv_cl M
        dsimp only [τFun, τInv]
        have hcast : ∀ (c₁ c₂ : Bag3 R) (h : c₁ = c₂)
            (x : ↥(D_star.filter fun N => clBad N = c₁)),
            (fcl c₂ ⟨x.val, by simpa [h] using x.prop⟩).val = (fcl c₁ x).val := by
          rintro c _ rfl x; rfl
        rw [hcast (clBad M.val) _ hc.symm]
        exact congrArg Subtype.val ((fcl (clBad M.val)).apply_symm_apply _) }
  refine ⟨τ, hτ_cl, fun M h => ?_⟩
  apply hfcl_ne (clBad M.val) ⟨M.val, Finset.mem_filter.mpr ⟨M.prop, rfl⟩⟩
  apply Subtype.ext
  have hv : (τ M).val = M.val := congrArg Subtype.val h
  exact hv

private noncomputable def liftPermFun {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (D_star : Finset (Bag3 rest)) (hndD : ∀ M ∈ D_star, M.val.Nodup)
    (τ : Equiv.Perm ↥D_star) (u : Fin 3 → ↥rest) : Fin 3 → ↥rest :=
  if h : toBag3 u ∈ D_star then
    fun i => ordBag eR (τ ⟨toBag3 u, h⟩).val (hndD _ (τ ⟨toBag3 u, h⟩).prop)
      (sortPerm eR u (hndD _ h) i)
  else u

omit [AddCommGroup G] in
private lemma liftPermFun_of_mem {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (D_star : Finset (Bag3 rest)) (hndD : ∀ M ∈ D_star, M.val.Nodup)
    (τ : Equiv.Perm ↥D_star) (u : Fin 3 → ↥rest) (h : toBag3 u ∈ D_star) (i : Fin 3) :
    liftPermFun eR D_star hndD τ u i =
      ordBag eR (τ ⟨toBag3 u, h⟩).val (hndD _ (τ ⟨toBag3 u, h⟩).prop)
        (sortPerm eR u (hndD _ h) i) := by
  simp only [liftPermFun, h, ↓reduceDIte]

omit [AddCommGroup G] in
private lemma liftPermFun_of_notMem {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (D_star : Finset (Bag3 rest)) (hndD : ∀ M ∈ D_star, M.val.Nodup)
    (τ : Equiv.Perm ↥D_star) (u : Fin 3 → ↥rest) (h : toBag3 u ∉ D_star) :
    liftPermFun eR D_star hndD τ u = u := by
  simp only [liftPermFun, h, ↓reduceDIte]

omit [AddCommGroup G] in
private lemma liftPermFun_bag {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (D_star : Finset (Bag3 rest)) (hndD : ∀ M ∈ D_star, M.val.Nodup)
    (τ : Equiv.Perm ↥D_star) (u : Fin 3 → ↥rest) (h : toBag3 u ∈ D_star) :
    toBag3 (liftPermFun eR D_star hndD τ u) = (τ ⟨toBag3 u, h⟩).val := by
  have heq : liftPermFun eR D_star hndD τ u =
      (fun i => ordBag eR (τ ⟨toBag3 u, h⟩).val (hndD _ (τ ⟨toBag3 u, h⟩).prop) i) ∘
        (sortPerm eR u (hndD _ h)) := by
    funext i; exact liftPermFun_of_mem eR D_star hndD τ u h i
  rw [heq, toBag3_comp_perm, ordBag_toBag3]

omit [AddCommGroup G] in
private lemma liftPermFun_left_inv {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (D_star : Finset (Bag3 rest)) (hndD : ∀ M ∈ D_star, M.val.Nodup)
    (τ : Equiv.Perm ↥D_star) (u : Fin 3 → ↥rest) :
    liftPermFun eR D_star hndD τ.symm (liftPermFun eR D_star hndD τ u) = u := by
  by_cases h : toBag3 u ∈ D_star
  · let v := liftPermFun eR D_star hndD τ u
    have hbag : toBag3 v = (τ ⟨toBag3 u, h⟩).val :=
      liftPermFun_bag eR D_star hndD τ u h
    have hD_mem : toBag3 v ∈ D_star := hbag ▸ (τ ⟨toBag3 u, h⟩).prop
    have hsp : sortPerm eR v (hndD _ hD_mem) = sortPerm eR u (hndD _ h) := by
      symm
      apply sortPerm_uniq
      intro i
      rw [ordBag_congr eR (hndD _ hD_mem) (hndD _ (τ ⟨toBag3 u, h⟩).prop) hbag]
      exact (liftPermFun_of_mem eR D_star hndD τ u h i).symm
    have hback : (τ.symm ⟨toBag3 v, hD_mem⟩).val = toBag3 u := by
      have hsub : (⟨toBag3 v, hD_mem⟩ : ↥D_star) = τ ⟨toBag3 u, h⟩ := Subtype.ext hbag
      rw [hsub, τ.symm_apply_apply]
    funext i
    change liftPermFun eR D_star hndD τ.symm v i = u i
    rw [liftPermFun_of_mem eR D_star hndD τ.symm v hD_mem i, hsp,
      ordBag_congr eR _ (hndD _ h) hback]
    exact sortPerm_eq eR u (hndD _ h) i
  · rw [liftPermFun_of_notMem eR D_star hndD τ u h,
      liftPermFun_of_notMem eR D_star hndD τ.symm u h]

omit [AddCommGroup G] in
private lemma liftPermFun_equivariant {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (D_star : Finset (Bag3 rest)) (hndD : ∀ M ∈ D_star, M.val.Nodup)
    (τ : Equiv.Perm ↥D_star) (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ↥rest) :
    liftPermFun eR D_star hndD τ (u ∘ σ) = (liftPermFun eR D_star hndD τ u) ∘ σ := by
  by_cases h : toBag3 u ∈ D_star
  · have h' : toBag3 (u ∘ σ) ∈ D_star := by rwa [toBag3_comp_perm σ u]
    have hsp : sortPerm eR (u ∘ σ) (hndD _ h') = σ.trans (sortPerm eR u (hndD _ h)) := by
      symm
      apply sortPerm_uniq
      intro i
      rw [ordBag_congr eR (hndD _ h') (hndD _ h) (toBag3_comp_perm σ u)]
      exact sortPerm_eq eR u (hndD _ h) (σ i)
    have hτeq : (τ ⟨toBag3 (u ∘ σ), h'⟩).val = (τ ⟨toBag3 u, h⟩).val :=
      congrArg Subtype.val (congrArg τ (Subtype.ext (toBag3_comp_perm σ u)))
    funext i
    change liftPermFun eR D_star hndD τ (u ∘ σ) i = liftPermFun eR D_star hndD τ u (σ i)
    rw [liftPermFun_of_mem eR D_star hndD τ (u ∘ σ) h' i,
      liftPermFun_of_mem eR D_star hndD τ u h (σ i), hsp, Equiv.trans_apply]
    exact ordBag_congr eR _ _ hτeq _
  · have h' : toBag3 (u ∘ σ) ∉ D_star := by rwa [toBag3_comp_perm σ u]
    rw [liftPermFun_of_notMem eR D_star hndD τ (u ∘ σ) h',
      liftPermFun_of_notMem eR D_star hndD τ u h]

omit [AddCommGroup G] in
private lemma card_nonInj_triples {rest : Finset G} :
    (Finset.univ.filter fun u : Fin 3 → ↥rest => ¬ Function.Injective u).card ≤
      3 * rest.card ^ 2 := by
  let S₀₁ := Finset.univ.filter fun u : Fin 3 → ↥rest => u 0 = u 1
  let S₀₂ := Finset.univ.filter fun u : Fin 3 → ↥rest => u 0 = u 2
  let S₁₂ := Finset.univ.filter fun u : Fin 3 → ↥rest => u 1 = u 2
  have hsub : (Finset.univ.filter fun u : Fin 3 → ↥rest => ¬ Function.Injective u) ⊆
      S₀₁ ∪ S₀₂ ∪ S₁₂ := by
    intro u hu
    have hni := (Finset.mem_filter.mp hu).2
    unfold Function.Injective at hni; push Not at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    fin_cases i <;> fin_cases j <;> simp_all [S₀₁, S₀₂, S₁₂]
  have hpair : ∀ (a b : Fin 3), a ≠ b →
      (Finset.univ.filter fun u : Fin 3 → ↥rest => u a = u b).card = rest.card ^ 2 := by
    intro a b hab
    let F := Finset.univ.filter fun u : Fin 3 → ↥rest => u a = u b
    let e : ↥F ≃ ({i : Fin 3 // i ≠ b} → ↥rest) :=
      { toFun := fun u i => u.val i.val
        invFun := fun f =>
          ⟨fun i => if h : i = b then f ⟨a, hab⟩ else f ⟨i, h⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hab]⟩⟩
        left_inv := fun u => by
          apply Subtype.ext; funext i
          by_cases h : i = b
          · subst h
            have hua : u.val a = u.val i := (Finset.mem_filter.mp u.prop).2
            simp [hua]
          · simp [h]
        right_inv := fun f => by funext i; simp [i.prop] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  calc (Finset.univ.filter fun u : Fin 3 → ↥rest => ¬ Function.Injective u).card
      ≤ (S₀₁ ∪ S₀₂ ∪ S₁₂).card := Finset.card_le_card hsub
    _ ≤ (S₀₁ ∪ S₀₂).card + S₁₂.card := Finset.card_union_le _ _
    _ ≤ S₀₁.card + S₀₂.card + S₁₂.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = 3 * rest.card ^ 2 := by
        rw [hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 1 2 (by decide)]; ring

omit [AddCommGroup G] in
private lemma card_repeated_bags {rest : Finset G} :
    (Finset.univ.filter fun M : Bag3 rest => ¬ M.val.Nodup).card ≤ rest.card ^ 2 := by
  let mkRep : ↥rest × ↥rest → Bag3 rest :=
      fun p => ⟨p.1 ::ₘ p.1 ::ₘ {p.2}, by simp⟩
  have hsub : (Finset.univ.filter fun M : Bag3 rest => ¬ M.val.Nodup) ⊆
      Finset.univ.image mkRep := by
    intro M hM
    have hnotnd : ¬ M.val.Nodup := (Finset.mem_filter.mp hM).2
    obtain ⟨u, hu⟩ := exists_tuple_of_bag3 M
    have hni : ¬ Function.Injective u := fun hi => hnotnd (hu ▸ (nodup_toBag3_iff u).mpr hi)
    unfold Function.Injective at hni; push Not at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    have hmk : ∃ p : ↥rest × ↥rest, mkRep p = M := by
      rw [← hu]
      have hbag_eq : (toBag3 u).val = u 0 ::ₘ u 1 ::ₘ {u 2} := by
        simp [toBag3, bag, List.ofFn_succ, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two]; rfl
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hne
      · change u 0 = u 1 at hij
        exact ⟨(u 1, u 2), Subtype.ext (by simp [mkRep, hbag_eq, hij])⟩
      · change u 0 = u 2 at hij
        exact ⟨(u 2, u 1), Subtype.ext (by
          rw [hbag_eq, hij]; exact Multiset.ext.mpr fun z => by
            simp only [mkRep, Multiset.count_cons, Multiset.count_singleton]; ring)⟩
      · change u 1 = u 0 at hij
        exact ⟨(u 0, u 2), Subtype.ext (by simp [mkRep, hbag_eq, hij])⟩
      · change u 1 = u 2 at hij
        exact ⟨(u 2, u 0), Subtype.ext (by
          rw [hbag_eq, hij]; exact Multiset.ext.mpr fun z => by
            simp only [mkRep, Multiset.count_cons, Multiset.count_singleton]; ring)⟩
      · change u 2 = u 0 at hij
        exact ⟨(u 0, u 1), Subtype.ext (by
          rw [hbag_eq, hij]; exact Multiset.ext.mpr fun z => by
            simp only [mkRep, Multiset.count_cons, Multiset.count_singleton]; ring)⟩
      · change u 2 = u 1 at hij
        exact ⟨(u 1, u 0), Subtype.ext (by
          rw [hbag_eq, hij]; exact Multiset.ext.mpr fun z => by
            simp only [mkRep, Multiset.count_cons, Multiset.count_singleton]; ring)⟩
    obtain ⟨p, hp⟩ := hmk
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩
  calc (Finset.univ.filter fun M : Bag3 rest => ¬ M.val.Nodup).card
      ≤ (Finset.univ.image mkRep).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (↥rest × ↥rest)).card := Finset.card_image_le
    _ = rest.card ^ 2 := by simp [sq]

omit [AddCommGroup G] in
private lemma card_toBag3_fibre_le_six {rest : Finset G} (eR : ↥rest ≃ Fin rest.card)
    (M : Bag3 rest) (hnd : M.val.Nodup) :
    (Finset.univ.filter fun u : Fin 3 → ↥rest => toBag3 u = M).card ≤ 6 := by
  have hsub : (Finset.univ.filter fun u : Fin 3 → ↥rest => toBag3 u = M) ⊆
      Finset.univ.image (fun σ : Equiv.Perm (Fin 3) => fun i => ordBag eR M hnd (σ i)) := by
    intro u hu
    have hbu : toBag3 u = M := (Finset.mem_filter.mp hu).2
    have hndu : (toBag3 u).val.Nodup := hbu ▸ hnd
    refine Finset.mem_image.mpr ⟨sortPerm eR u hndu, Finset.mem_univ _, ?_⟩
    funext i
    rw [← ordBag_congr eR hndu hnd hbu]
    exact sortPerm_eq eR u hndu i
  calc (Finset.univ.filter fun u : Fin 3 → ↥rest => toBag3 u = M).card
      ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin 3) =>
          fun i => ordBag eR M hnd (σ i))).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (Equiv.Perm (Fin 3)) := Finset.card_image_le
    _ = 6 := by decide

/-- Given a cluster partition `cl` on `Bag3 R` of sum diameter `E` and any `rest ⊆ R`, lifts
the internal clusters on distinct triples to an exact `S₃`-equivariant bijection `T :
Equiv.Perm (Fin 3 → ↥rest)` with sum error in `E` everywhere, distinct unordered outputs on
`E_3`, and `|rest ^ 3 \ E_3| ≤ |T_out| + 9 * |rest| ^ 2`. -/
theorem s3_equivariant_bijection_of_clusters
    {R rest E : Finset G} (hsub : rest ⊆ R) (hE0 : 0 ∈ E)
    (cl : Bag3 R → Bag3 R)
    (hdiam : ∀ M₁ M₂ : Bag3 R, cl M₁ = cl M₂ → bag3Sum M₁ - bag3Sum M₂ ∈ E) :
    let lift (u : Fin 3 → ↥rest) : Bag3 R :=
      toBag3 (fun i => ⟨(u i).val, hsub (u i).prop⟩)
    let T_out : Finset (Fin 3 → ↥rest) :=
      Finset.univ.filter fun u =>
        (Finset.univ.filter fun M : Bag3 rest =>
          cl ⟨M.val.map fun x => ⟨x.val, hsub x.prop⟩, by simp [M.prop]⟩ =
            cl (lift u)).card < 2
    ∃ (T : Equiv.Perm (Fin 3 → ↥rest)) (E_3 : Finset (Fin 3 → ↥rest)),
      (∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ↥rest), T (u ∘ σ) = (T u) ∘ σ) ∧
      (Finset.univ \ E_3).card ≤ T_out.card + 9 * rest.card ^ 2 ∧
      (∀ u : Fin 3 → ↥rest, (∑ i, (u i).val) - (∑ i, (T u i).val) ∈ E) ∧
      (∀ u ∈ E_3, Function.Injective u ∧ toBag3 (T u) ≠ toBag3 u) := by
  classical
  intro lift T_out
  let D : Finset (Bag3 rest) := Finset.univ.filter fun M => M.val.Nodup
  let clBad (M : Bag3 rest) : Bag3 R := cl (embBag3 hsub M)
  let D_star : Finset (Bag3 rest) :=
    D.filter fun M => 2 ≤ (D.filter fun M' => clBad M' = clBad M).card
  have hndD : ∀ M ∈ D_star, M.val.Nodup := fun M hM =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2
  obtain ⟨τ, hτ_cl, hτ_ne⟩ := exists_cluster_perm clBad D D_star rfl
  let eR : ↥rest ≃ Fin rest.card := Fintype.equivFinOfCardEq (Fintype.card_coe rest)
  let T : Equiv.Perm (Fin 3 → ↥rest) :=
    { toFun := liftPermFun eR D_star hndD τ
      invFun := liftPermFun eR D_star hndD τ.symm
      left_inv := liftPermFun_left_inv eR D_star hndD τ
      right_inv := fun u => by
        simpa using liftPermFun_left_inv eR D_star hndD τ.symm u }
  let E_3 : Finset (Fin 3 → ↥rest) := Finset.univ.filter fun u => toBag3 u ∈ D_star
  refine ⟨T, E_3, liftPermFun_equivariant eR D_star hndD τ, ?_, ?_, ?_⟩
  · -- Bound `|univ \ E_3| ≤ |T_out| + 9 * |rest|^2`.
    let nonInj : Finset (Fin 3 → ↥rest) :=
      Finset.univ.filter fun u => ¬ Function.Injective u
    let mid : Finset (Fin 3 → ↥rest) :=
      Finset.univ.filter fun u => Function.Injective u ∧ u ∉ T_out ∧ u ∉ E_3
    have hsplit : Finset.univ \ E_3 ⊆ T_out ∪ nonInj ∪ mid := by
      intro u hu
      have hnotE : u ∉ E_3 := (Finset.mem_sdiff.mp hu).2
      by_cases ht : u ∈ T_out
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ht)
      · by_cases hi : Function.Injective u
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, ht, hnotE⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    have hmid_card : mid.card ≤ 6 * rest.card ^ 2 := by
      let B_rep : Finset (Bag3 rest) := Finset.univ.filter fun M => ¬ M.val.Nodup
      have hmid_cl : ∀ u ∈ mid, ∃ M' ∈ B_rep, clBad M' = clBad (toBag3 u) := by
        intro u hu
        obtain ⟨hi, hnotOut, hnotE⟩ := (Finset.mem_filter.mp hu).2
        have hD : toBag3 u ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (nodup_toBag3_iff u).mpr hi⟩
        have hlift : embBag3 hsub (toBag3 u) = lift u := by
          apply Subtype.ext
          simp [embBag3, lift, toBag3, bag]
        have hcl_ge2 : 2 ≤ (Finset.univ.filter fun M : Bag3 rest =>
            clBad M = clBad (toBag3 u)).card := by
          have hnot_lt : ¬ (Finset.univ.filter fun M : Bag3 rest =>
              cl ⟨M.val.map fun x => ⟨x.val, hsub x.prop⟩, by simp [M.prop]⟩ =
                cl (lift u)).card < 2 := by
            intro hlt
            exact hnotOut (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          rw [not_lt] at hnot_lt
          have hfeq : (Finset.univ.filter fun M : Bag3 rest =>
              cl ⟨M.val.map fun x => ⟨x.val, hsub x.prop⟩, by simp [M.prop]⟩ =
                cl (lift u)) =
              (Finset.univ.filter fun M : Bag3 rest => clBad M = clBad (toBag3 u)) := by
            ext M
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change cl (embBag3 hsub M) = cl (lift u) ↔
              cl (embBag3 hsub M) = cl (embBag3 hsub (toBag3 u))
            rw [hlift]
          rwa [hfeq] at hnot_lt
        have hD_lt2 : (D.filter fun M' => clBad M' = clBad (toBag3 u)).card < 2 := by
          by_contra hge
          rw [not_lt] at hge
          exact hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hD, hge⟩⟩)
        have hex : ∃ M' ∈ Finset.univ.filter (fun M : Bag3 rest =>
            clBad M = clBad (toBag3 u)), M' ∉ D := by
          by_contra hall
          push Not at hall
          have hsubD : (Finset.univ.filter fun M : Bag3 rest =>
              clBad M = clBad (toBag3 u)) ⊆ D.filter fun M' => clBad M' = clBad (toBag3 u) :=
            fun M hM => Finset.mem_filter.mpr ⟨hall M hM, (Finset.mem_filter.mp hM).2⟩
          have := Finset.card_le_card hsubD
          omega
        obtain ⟨M', hM'f, hM'nD⟩ := hex
        have hnotnd : ¬ M'.val.Nodup := by simpa [D] using hM'nD
        exact ⟨M', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotnd⟩,
          (Finset.mem_filter.mp hM'f).2⟩
      have hmid_img : (mid.image toBag3).card ≤ B_rep.card := by
        have hexM : ∀ M : ↥(mid.image toBag3), ∃ M' ∈ B_rep, clBad M' = clBad M.val := by
          intro M
          obtain ⟨u, hu, hM⟩ := Finset.mem_image.mp M.prop
          rw [← hM]
          exact hmid_cl u hu
        choose g hgB hgcl using hexM
        have hg_inj : Function.Injective g := by
          intro M₁ M₂ heq
          obtain ⟨u₁, hu₁, hM₁⟩ := Finset.mem_image.mp M₁.prop
          obtain ⟨u₂, hu₂, hM₂⟩ := Finset.mem_image.mp M₂.prop
          have hcl_eq : clBad M₁.val = clBad M₂.val :=
            (hgcl M₁).symm.trans ((congrArg clBad heq).trans (hgcl M₂))
          have hD₁ : M₁.val ∈ D := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,
              hM₁ ▸ (nodup_toBag3_iff u₁).mpr (Finset.mem_filter.mp hu₁).2.1⟩
          have hD₂ : M₂.val ∈ D := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,
              hM₂ ▸ (nodup_toBag3_iff u₂).mpr (Finset.mem_filter.mp hu₂).2.1⟩
          have hnotE₁ := (Finset.mem_filter.mp hu₁).2.2.2
          have hlt2 : (D.filter fun M' => clBad M' = clBad M₁.val).card < 2 := by
            by_contra hge; rw [not_lt] at hge
            exact hnotE₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨hM₁ ▸ hD₁, by rwa [hM₁]⟩⟩)
          by_contra hne
          have hne' : M₁.val ≠ M₂.val := fun h => hne (Subtype.ext h)
          have hpair : ({M₁.val, M₂.val} : Finset (Bag3 rest)) ⊆
              D.filter fun M' => clBad M' = clBad M₁.val := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_filter.mpr ⟨hD₁, rfl⟩
            · rw [Finset.mem_singleton.mp hx']
              exact Finset.mem_filter.mpr ⟨hD₂, hcl_eq.symm⟩
          have hcard := (Finset.card_pair hne').symm.trans_le (Finset.card_le_card hpair)
          omega
        calc (mid.image toBag3).card = Fintype.card ↥(mid.image toBag3) :=
            (Fintype.card_coe _).symm
          _ = (Finset.univ.image g).card := by
              rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
          _ ≤ B_rep.card := Finset.card_le_card fun y hy => by
              obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hy; exact hgB M
      have hcard_mid : mid.card ≤ (mid.image toBag3).card * 6 := by
        rw [Finset.card_eq_sum_card_fiberwise
          (fun u hu => Finset.mem_image_of_mem toBag3 hu)]
        calc ∑ M ∈ mid.image toBag3, (mid.filter fun u => toBag3 u = M).card
            ≤ ∑ _M ∈ mid.image toBag3, 6 := by
              refine Finset.sum_le_sum fun M hM => ?_
              obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hM
              have hnd₀ : (toBag3 u₀).val.Nodup :=
                (nodup_toBag3_iff u₀).mpr (Finset.mem_filter.mp hu₀).2.1
              have hsub_f : mid.filter (fun u => toBag3 u = toBag3 u₀) ⊆
                  Finset.univ.filter (fun u => toBag3 u = toBag3 u₀) :=
                fun u hu =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
              exact (Finset.card_le_card hsub_f).trans (card_toBag3_fibre_le_six eR _ hnd₀)
          _ = (mid.image toBag3).card * 6 := by rw [Finset.sum_const, smul_eq_mul]
      calc mid.card ≤ (mid.image toBag3).card * 6 := hcard_mid
        _ ≤ B_rep.card * 6 := Nat.mul_le_mul_right 6 hmid_img
        _ ≤ rest.card ^ 2 * 6 := Nat.mul_le_mul_right 6 card_repeated_bags
        _ = 6 * rest.card ^ 2 := by ring
    have hni_card : nonInj.card ≤ 3 * rest.card ^ 2 := card_nonInj_triples
    calc (Finset.univ \ E_3).card ≤ (T_out ∪ nonInj ∪ mid).card := Finset.card_le_card hsplit
      _ ≤ (T_out ∪ nonInj).card + mid.card := Finset.card_union_le _ _
      _ ≤ T_out.card + nonInj.card + mid.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ T_out.card + 3 * rest.card ^ 2 + 6 * rest.card ^ 2 := by omega
      _ = T_out.card + 9 * rest.card ^ 2 := by ring
  · -- Sum error in `E` for every `u`.
    intro u
    by_cases h : toBag3 u ∈ D_star
    · have hcl_eq : cl (embBag3 hsub (toBag3 u)) = cl (embBag3 hsub (toBag3 (T u))) := by
        change clBad (toBag3 u) = clBad (toBag3 (liftPermFun eR D_star hndD τ u))
        rw [liftPermFun_bag eR D_star hndD τ u h]
        exact (hτ_cl ⟨toBag3 u, h⟩).symm
      have hdiff := hdiam (embBag3 hsub (toBag3 u)) (embBag3 hsub (toBag3 (T u))) hcl_eq
      rwa [bag3Sum_embBag3_toBag3 hsub u, bag3Sum_embBag3_toBag3 hsub (T u)] at hdiff
    · have heq : T u = u := by
        change liftPermFun eR D_star hndD τ u = u
        simp only [liftPermFun, h, ↓reduceDIte]
      rw [heq, sub_self]
      exact hE0
  · -- Distinct outputs on `E_3`.
    intro u hu
    have h : toBag3 u ∈ D_star := (Finset.mem_filter.mp hu).2
    refine ⟨(nodup_toBag3_iff u).mp (hndD _ h), ?_⟩
    change toBag3 (liftPermFun eR D_star hndD τ u) ≠ toBag3 u
    rw [liftPermFun_bag eR D_star hndD τ u h]
    exact fun heq => hτ_ne ⟨toBag3 u, h⟩ (Subtype.ext heq)

end ClustersAndBijection

end TripleSums
