/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Balls
public import TripleSums.Sampling

/-!
We compress a factored cover of a closed box and derive a contradiction from the resulting size
bounds. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise

/-! ### Projection through a symmetric neighbourhood -/

section Projection

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma zero_mem_multiple {B : Finset G} (hB_mem : 0 ∈ B) (n :
    ℕ) : (0 : G) ∈ n • B := by
  induction n with
  | zero => simp [Finset.mem_zero]
  | succ n ih =>
    rw [succ_nsmul]
    simpa using Finset.add_mem_add ih hB_mem

private lemma neg_nsmul_eq_of_neg_eq {B : Finset G} (hsym : -B = B) (n : ℕ) :
    -(n • B) = n • B := by
  induction n with
  | zero =>
    ext x
    simp only [zero_nsmul, Finset.mem_neg, Finset.mem_zero]
    exact ⟨fun ⟨y, hy, h⟩ => by simp [hy] at h; exact h.symm, fun hx =>
      ⟨0, rfl, by simp [hx]⟩⟩
  | succ n ih =>
    ext x
    simp only [succ_nsmul, Finset.mem_neg, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      have ha' : -a ∈ n • B := by rw [← ih]; exact Finset.neg_mem_neg ha
      have hb' : -b ∈ B := by rw [← hsym]; exact Finset.neg_mem_neg hb
      exact ⟨-a, ha', -b, hb', by abel⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      have ha' : -a ∈ n • B := by rw [← ih]; exact Finset.neg_mem_neg ha
      have hb' : -b ∈ B := by rw [← hsym]; exact Finset.neg_mem_neg hb
      exact ⟨-a + -b, ⟨-a, ha', -b, hb', rfl⟩, by abel⟩

private lemma neg_mem_multiple {B : Finset G} (hsym : -B = B) {n : ℕ} {x : G}
    (hx : x ∈ n • B) : -x ∈ n • B := by
  rw [← neg_nsmul_eq_of_neg_eq hsym n]
  exact Finset.neg_mem_neg hx

private lemma nsmul_subset_of_zero {B : Finset G} (hB_mem : 0 ∈ B) {m n : ℕ} (hmn : m ≤ n) :
    m • B ⊆ n • B := by
  have heq : n = (n - m) + m := (Nat.sub_add_cancel hmn).symm
  rw [heq, add_nsmul]
  intro x hx
  simpa using Finset.add_mem_add (zero_mem_multiple hB_mem (n - m)) hx

private lemma add_mem_nsmul {B : Finset G} {m n : ℕ} {x y : G}
    (hx : x ∈ m • B) (hy : y ∈ n • B) : x + y ∈ (m + n) • B := by
  rw [add_nsmul]
  exact Finset.add_mem_add hx hy

private lemma sub_mem_nsmul {B : Finset G} (hsym : -B = B) {m n : ℕ} {x y : G}
    (hx : x ∈ m • B) (hy : y ∈ n • B) : x - y ∈ (m + n) • B := by
  rw [sub_eq_add_neg]
  exact add_mem_nsmul hx (neg_mem_multiple hsym hy)

/-- The multiset of entries of a triple in `R`. -/
def bag {R : Finset G} (u : Fin 3 → R) : Multiset R := ↑(List.ofFn u)

omit [DecidableEq G] in
lemma bag_sum {R : Finset G} (u : Fin 3 → R) :
    ((bag u).map Subtype.val).sum = ∑ i : Fin 3, (u i).val := by
  simp [bag, Fin.sum_univ_three, add_assoc]

private lemma count_ofFn3 {α : Type*} [DecidableEq α] (f : Fin 3 → α) (x : α) :
    (↑(List.ofFn f) : Multiset α).count x = (Finset.univ.filter fun i : Fin 3 =>
      f i = x).card := by
  rw [Finset.card_filter, Fin.sum_univ_three]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Multiset.coe_count, List.count_cons, List.count_nil]
  by_cases hzero : f 0 = x <;> by_cases hleft : f 1 = x <;> by_cases hright : f 2 = x <;>
    simp [hzero, hleft, hright]

/-- In the absence of a closed triple box of fibres, every triple in `R` admits a distinct
multiset triple in `R` with sum within `6 • B`. -/
lemma proj_triple {A R B : Finset G}
    (hBsym : -B = B)
    (hunif : Uniform A 3 2)
    (hcov : ∀ a ∈ A, ∃ t ∈ R, a - t ∈ B)
    (hnoBox : ∀ t : Fin 3 → R,
      ¬ ClosedBox (fun i : Fin 3 => A.filter fun a => a - (t i).val ∈ B))
    (t : Fin 3 → R) :
    ∃ u : Fin 3 → R, bag u ≠ bag t ∧
      (∑ i : Fin 3, (u i).val) - (∑ i : Fin 3, (t i).val) ∈ 6 • B := by
  classical
  let U : Fin 3 → Finset G := fun i => A.filter fun a => a - (t i).val ∈ B
  have hnc : ¬ ClosedBox U := hnoBox t
  unfold ClosedBox at hnc
  push Not at hnc
  obtain ⟨a, haU, ha_uniq⟩ := hnc
  have haA : ∀ i : Fin 3, a i ∈ A := fun i => (Finset.mem_filter.mp (haU i)).1
  have ha_err : ∀ i : Fin 3, a i - (t i).val ∈ B := fun i => (Finset.mem_filter.mp (haU i)).2
  let ma : Multiset G := ↑(List.ofFn a)
  have hma_sum : ma.sum = ∑ i : Fin 3, a i := by simp [ma, Fin.sum_univ_three, add_assoc]
  obtain ⟨W, hW_card, hW⟩ := hunif (∑ i, a i) (sum_mem_nsmul_of_mem haA)
  obtain ⟨m₁, hm₁, m₂, hm₂, hne12⟩ := Finset.one_lt_card.mp (show 1 < W.card by omega)
  obtain ⟨m', hm'_mem, hm'_ne⟩ : ∃ m' ∈ W, m' ≠ ma := by
    by_cases hleft : m₁ = ma
    · exact ⟨m₂, hm₂, fun hmem_right => hne12 (hleft.trans hmem_right.symm)⟩
    · exact ⟨m₁, hm₁, hleft⟩
  obtain ⟨hm'_card, hm'_sub, hm'_sum⟩ := hW m' hm'_mem
  obtain ⟨l, hl_eq⟩ := Quotient.exists_rep m'
  have hl_m : (l : Multiset G) = m' := hl_eq
  have hl_len : l.length = 3 := by simpa [← hl_m] using hm'_card
  let b : Fin 3 → G := fun i => l[i.val]'(hl_len.symm ▸ i.isLt)
  have hofFn_b : List.ofFn b = l := by
    apply List.ext_getElem
    · simp [hl_len]
    · intro i hleft _
      have hi3 : i < 3 := by simpa using hleft
      interval_cases i <;> rfl
  have hbA : ∀ i : Fin 3, b i ∈ A := fun i =>
    hm'_sub (b i) (hl_m ▸ Multiset.mem_coe.mpr (List.getElem_mem _))
  have hbsum : ∑ i : Fin 3, b i = ∑ i : Fin 3, a i := by
    calc ∑ i : Fin 3, b i = (List.ofFn b).sum := List.sum_ofFn.symm
      _ = l.sum := by rw [hofFn_b]
      _ = (l : Multiset G).sum := by simp
      _ = m'.sum := by rw [hl_m]
      _ = ∑ i : Fin 3, a i := hm'_sum
  choose rep hrepR hrep_err using fun i : Fin 3 => hcov (b i) (hbA i)
  let u : Fin 3 → R := fun i => ⟨rep i, hrepR i⟩
  have hbag_ne : bag u ≠ bag t := by
    intro hbeq
    have hcnt : ∀ x : R, (Finset.univ.filter fun i : Fin 3 => u i = x).card =
        (Finset.univ.filter fun i : Fin 3 => t i = x).card := by
      intro x
      have hleft : (bag u).count x = (bag t).count x := congrArg (Multiset.count x) hbeq
      change (↑(List.ofFn u) : Multiset R).count x = (↑(List.ofFn t) :
        Multiset R).count x at hleft
      rw [count_ofFn3 u x, count_ofFn3 t x] at hleft
      exact hleft
    let e : ∀ x : R, {i : Fin 3 // t i = x} ≃ {i : Fin 3 // u i = x} := fun x =>
      Fintype.equivOfCardEq (show Fintype.card {i : Fin 3 // t i = x} =
        Fintype.card {i : Fin 3 // u i = x} by
          simp only [Fintype.card_subtype]; exact (hcnt x).symm)
    let σfun : Fin 3 → Fin 3 := fun i => (e (t i) ⟨i, rfl⟩).val
    have hσ_eq : ∀ i, u (σfun i) = t i := fun i => (e (t i) ⟨i, rfl⟩).prop
    have hσ_inj : Function.Injective σfun := by
      intro i j hij
      have htij : t i = t j := (hσ_eq i).symm.trans ((congrArg u hij).trans (hσ_eq j))
      have hsub : (⟨i, rfl⟩ : {k : Fin 3 // t k = t i}) = ⟨j, htij.symm⟩ := by
        apply (e (t i)).injective
        apply Subtype.ext
        change σfun i = (e (t i) ⟨j, htij.symm⟩).val
        have hcast : ∀ (x y : R) (h : x = y) (p : {k : Fin 3 // t k = x}),
            (e y ⟨p.val, p.prop.trans h⟩).val = (e x p).val := by
          rintro x _ rfl p; rfl
        have : (e (t i) ⟨j, htij.symm⟩).val = (e (t j) ⟨j, rfl⟩).val :=
          hcast (t j) (t i) htij.symm ⟨j, rfl⟩
        exact hij.trans this.symm
      exact congrArg Subtype.val hsub
    let σ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
    let b' : Fin 3 → G := fun i => b (σ i)
    have hb'U : ∀ i : Fin 3, b' i ∈ U i := by
      intro i
      refine Finset.mem_filter.mpr ⟨hbA (σ i), ?_⟩
      have hleft : (t i).val = rep (σ i) := congrArg Subtype.val (hσ_eq i).symm
      rw [hleft]
      exact hrep_err (σ i)
    have hb'_sum : ∑ i : Fin 3, b' i = ∑ i : Fin 3, a i := by
      rw [Equiv.sum_comp σ b, hbsum]
    have hb'_ne : b' ≠ a := by
      intro hba
      apply hm'_ne
      rw [← hl_m, ← hofFn_b]
      have hperm : (↑(List.ofFn b') : Multiset G) = ↑(List.ofFn b) := by
        apply Multiset.ext.mpr
        intro x
        rw [count_ofFn3 b' x, count_ofFn3 b x]
        refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ,
            true_and, b'] at hi ⊢; exact hi
        · intro i _ j _ hij; exact σ.injective hij
        · intro j hj
          refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, b',
            Equiv.apply_symm_apply] at hj ⊢
          exact hj
      rw [← hperm, hba]
    exact ha_uniq b' hb'U hb'_ne hb'_sum
  refine ⟨u, hbag_ne, ?_⟩
  have hterm : ∀ i : Fin 3, (a i - (t i).val) - (b i - (u i).val) ∈ 2 • B := by
    intro i
    have hleft : a i - (t i).val ∈ 1 • B := by simpa using ha_err i
    have hB_mem : b i - (u i).val ∈ 1 • B := by simpa [u] using hrep_err i
    exact sub_mem_nsmul hBsym hleft hB_mem
  have hsum_eq : (∑ i : Fin 3, (u i).val) - (∑ i : Fin 3, (t i).val) =
      ∑ i : Fin 3, ((a i - (t i).val) - (b i - (u i).val)) := by
    simp only [Finset.sum_sub_distrib, hbsum]
    abel
  rw [hsum_eq, show (6 : ℕ) • B = 3 • (2 • B) by rw [← mul_nsmul']]
  exact sum_mem_nsmul_of_mem hterm

/-! ### Clusters, cyclic successors, and `TripleTable` -/

/-- Partition `U` into clusters of size at least `2` and `4 * t`-diameter in `B`. -/
private lemma clusters {U : Type*} [Fintype U] [DecidableEq U]
    {B : Finset G} (hB0 : 0 ∈ B) (hBsym : -B = B) {t : ℕ} (s : U → G)
    (hnear : ∀ a : U, 2 ≤ (Finset.univ.filter fun b => s b - s a ∈ t • B).card) :
    ∃ f : U → U, (∀ a, 2 ≤ (Finset.univ.filter fun b => f b = f a).card) ∧
      ∀ a b, f a = f b → s a - s b ∈ (4 * t) • B := by
  let N (a : U) := Finset.univ.filter fun b => s b - s a ∈ t • B
  have hmem (a b : U) : b ∈ N a ↔ s b - s a ∈ t • B := by simp [N]
  let D (S : Finset U) := ∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ N a, z ∈ N b → a = b
  let F := Finset.univ.filter D
  have hne : F.Nonempty := ⟨∅, by simp [F, D]⟩
  obtain ⟨S, hS, hmaxS⟩ := F.exists_max_image Finset.card hne
  have hdis := (Finset.mem_filter.mp hS).2
  have htouch : ∀ x : U, ∃ a ∈ S, ∃ z ∈ N a, z ∈ N x := by
    intro x
    by_contra hfail
    push Not at hfail
    have hx : x ∉ S := fun h => hfail x h x
      ((hmem x x).mpr (by rw [sub_self]; exact zero_mem_multiple hB0 t))
      ((hmem x x).mpr (by rw [sub_self]; exact zero_mem_multiple hB0 t))
    have hlarger : insert x S ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb z hu hv => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · exact (hfail b hb' z hv hu).elim
      · exact (hfail a ha' z hu hv).elim
      · exact hdis a ha' b hb' z hu hv
    have := hmaxS (insert x S) hlarger
    rw [Finset.card_insert_of_notMem hx] at this
    omega
  have hassign : ∀ x : U, ∃ a ∈ S, s x - s a ∈ (2 * t) • B ∧
    ∀ b ∈ S, x ∈ N b → a = b := by
    intro x
    by_cases hhit : ∃ b ∈ S, x ∈ N b
    · obtain ⟨b, hb, h⟩ := hhit
      exact ⟨b, hb, nsmul_subset_of_zero hB0 (by omega) ((hmem b x).mp h),
        fun y hy hv => hdis b hb y hy x h hv⟩
    · obtain ⟨a, ha, z, hu, hv⟩ := htouch x
      have h := sub_mem_nsmul hBsym ((hmem a z).mp hu) ((hmem x z).mp hv)
      rw [sub_sub_sub_cancel_left, ← two_mul] at h
      exact ⟨a, ha, h, fun b hb h => (hhit ⟨b, hb, h⟩).elim⟩
  choose f hf hrad hpick using hassign
  refine ⟨f, fun a => (hnear (f a)).trans (Finset.card_le_card ?_), ?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpick x (f a) (hf a) hx⟩
  · intro a b heq
    have h := sub_mem_nsmul hBsym (hrad a) (hrad b)
    rw [heq, sub_sub_sub_cancel_right, show 2 * t + 2 * t = 4 * t by omega] at h
    exact h

/-- A fixed-point-free permutation on any finite type of cardinality at least `2`. -/
private lemma derange_of_two {α : Type*} [Finite α]
    (h : ∃ a b : α, a ≠ b) :
    ∃ e : α ≃ α, ∀ x, e x ≠ x := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨a, b, hab⟩ := h
  let n := Fintype.card α
  have hn : 2 ≤ n := by
    have : ({a, b} : Finset α).card ≤ Fintype.card α := Finset.card_le_univ _
    rwa [Finset.card_pair hab] at this
  have : NeZero n := ⟨by omega⟩
  let u : α ≃ ZMod n := (Fintype.equivFin α).trans (ZMod.finEquiv n).toEquiv
  refine ⟨u.trans ((Equiv.addRight (1 : ZMod n)).trans u.symm), fun x hx => ?_⟩
  have hu_eq : u x + 1 = u x := by
    have := congrArg u hx
    simpa using this
  have hZMod_eq : (1 : ZMod n) = 0 := by simpa using add_left_cancel (hu_eq.trans
    (add_zero (u x)).symm)
  have hdvd : n ∣ 1 := by
    have := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using hZMod_eq)
    exact this
  have := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Fiberwise fixed-point-free permutation when every fibre of `f` has cardinality at least
`2`. -/
private lemma fiber_derange {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (h : ∀ x : α, 2 ≤ (Finset.univ.filter fun y => f y = f x).card) :
    ∃ σ : α ≃ α, (∀ x, σ x ≠ x) ∧ ∀ x, f (σ x) = f x := by
  classical
  let F : α → Set.range f := Set.rangeFactorization f
  have htwo : ∀ y : Set.range f, ∃ a b : {x // F x = y}, a ≠ b := by
    rintro ⟨_, x, rfl⟩
    have huniv_eq : 1 < (Finset.univ.filter fun z => f z = f x).card := by have := h x; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp huniv_eq
    exact ⟨⟨a, Subtype.ext (Finset.mem_filter.mp ha).2⟩,
      ⟨b, Subtype.ext (Finset.mem_filter.mp hb).2⟩, fun he => hab (congrArg Subtype.val he)⟩
  choose e he using fun y => derange_of_two (htwo y)
  let u := Equiv.sigmaFiberEquiv F
  let σ : α ≃ α := u.symm.trans ((Equiv.sigmaCongrRight e).trans u)
  refine ⟨σ, fun x hx => he (F x) ⟨x, rfl⟩ (Subtype.ext hx), fun x => ?_⟩
  exact congrArg Subtype.val (e (F x) ⟨x, rfl⟩).prop

/-- A triple replacement table over `R` with error in `24 • B`. -/
private structure TripleTable (R B : Finset G) where
  row : Fin 2 → (Fin 3 → R) → (Fin 3 → R)
  err : ∀ j u, (∑ i : Fin 3, (u i).val) - (∑ i : Fin 3, (row j u i).val) ∈ 24 • B
  recover : ∀ j u v, row j u = row j v → bag u = bag v
  distinct : ∀ u, bag (row 0 u) ≠ bag (row 1 u)

private lemma tripleTable_of_proj {R B : Finset G} (hB0 : 0 ∈ B) (hBsym : -B = B)
    (hproj : ∀ t : Fin 3 → R, ∃ u : Fin 3 → R, bag u ≠ bag t ∧
      (∑ i : Fin 3, (u i).val) - (∑ i : Fin 3, (t i).val) ∈ 6 • B) :
    Nonempty (TripleTable R B) := by
  classical
  let U := Set.range (bag (R := R))
  let := Fintype.ofFinite U
  let s (u : U) : G := (u.val.map Subtype.val).sum
  have hnear : ∀ a : U, 2 ≤ (Finset.univ.filter fun b : U => s b - s a ∈ 6 • B).card := by
    intro a
    obtain ⟨t, ht⟩ := a.prop
    obtain ⟨u, hne, herr⟩ := hproj t
    let b : U := ⟨bag u, u, rfl⟩
    have hba : b ≠ a := fun h => hne (ht ▸ congrArg Subtype.val h)
    have ha_mem : a ∈ Finset.univ.filter fun c : U => s c - s a ∈ 6 • B :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [sub_self]; exact zero_mem_multiple hB0 6⟩
    have hb_mem : b ∈ Finset.univ.filter fun c : U => s c - s a ∈ 6 • B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change ((bag u).map Subtype.val).sum - (a.val.map Subtype.val).sum ∈ 6 • B
      rw [← ht, bag_sum, bag_sum]
      exact herr
    have hpair : ({a, b} : Finset U) ⊆ Finset.univ.filter fun c : U => s c - s a ∈ 6 • B :=
      Finset.insert_subset ha_mem (Finset.singleton_subset_iff.mpr hb_mem)
    calc 2 = ({a, b} : Finset U).card := (Finset.card_pair hba.symm).symm
      _ ≤ _ := Finset.card_le_card hpair
  obtain ⟨f, hbig, hrad⟩ := clusters hB0 hBsym s hnear
  obtain ⟨σ, hσ_ne, hσ_eq⟩ := fiber_derange f hbig
  let pack (v : Fin 3 → R) : U := ⟨bag v, v, rfl⟩
  have hout : ∀ u : U, ∃ v : Fin 3 → R, bag v = u.val := fun u => u.prop
  choose g hg using hout
  let row : Fin 2 → (Fin 3 → R) → (Fin 3 → R) := fun j v =>
    if j = 0 then v else g (σ (pack v))
  have hbag_row : ∀ j v, bag (row j v) = if j = 0 then bag v else (σ (pack v)).val := by
    intro j v
    dsimp only [row]
    split_ifs
    · rfl
    · exact hg _
  refine ⟨{ row := row, err := ?_, recover := ?_, distinct := ?_ }⟩
  · intro j v
    dsimp only [row]
    split_ifs
    · rw [sub_self]; exact zero_mem_multiple hB0 24
    · have heq := hrad (pack v) (σ (pack v)) (hσ_eq (pack v)).symm
      change s (pack v) - s (σ (pack v)) ∈ 24 • B at heq
      have hs_eq : s (pack v) = ∑ i : Fin 3, (v i).val := bag_sum v
      have hs_eq' : s (σ (pack v)) = ∑ i : Fin 3, (g (σ (pack v)) i).val := by
        dsimp only [s]; rw [← hg (σ (pack v)), bag_sum]
      rwa [hs_eq, hs_eq'] at heq
  · intro j u v heq
    dsimp only [row] at heq
    split_ifs at heq
    · exact congrArg bag heq
    · have hσ_eq' : (σ (pack u)).val = (σ (pack v)).val := by
        rw [← hg (σ (pack u)), ← hg (σ (pack v)), heq]
      exact congrArg Subtype.val (σ.injective (Subtype.ext hσ_eq'))
  · intro u
    simp only [hbag_row, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    intro heq
    exact hσ_ne (pack u) (Subtype.ext heq.symm)

end Projection

/-! ### Heavy fibres, prescription, and `touch3` -/

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def both3 {W α : Type*} (u v : W → Fin 3 → α) (w : W) : Slots 3 → α :=
  Sum.elim (u w) (v w)

private def lossSlots : ℕ := loss (Slots 3)
private lemma lossSlots_pos : 0 < lossSlots := loss_pos (Slots 3)

private def mult3 : ℕ := 27 * lossSlots ^ Fintype.card (Finset (Slots 3))
private def den3 : ℕ := 18
private def sampleSize3 : ℕ := 8 * den3 * mult3

private lemma signedBall_eq_nsmul_of_symm {B : Finset G} (hB0 : 0 ∈
    B) (hBsym : -B = B) (n : ℕ) :
    ballOn B n = n • B := by
  have hgen : ({0} ∪ B ∪ -B : Finset G) = B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, hBsym]
    exact ⟨fun h => by
      rcases h with (rfl | hx) | hx
      · exact hB0
      · exact hx
      · exact hx, fun hx => Or.inr hx⟩
  rw [ballOn_eq_nsmul, hgen]

private lemma nsmul_add_subset (n : ℕ) (X Y : Finset G) :
    n • (X + Y) ⊆ n • X + n • Y := by
  induction n with
  | zero =>
    intro x hx
    simp only [zero_nsmul, Finset.mem_zero] at hx
    subst hx
    simp
  | succ n ih =>
    intro x hx
    rw [succ_nsmul] at hx ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp (ih hu)
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Finset.mem_add.mp hv
    have hn_mem : u₁ + v₁ ∈ (n +
      1) • X := by rw [succ_nsmul]; exact Finset.add_mem_add hu₁ hv₁
    have hn_mem' : u₂ + v₂ ∈ (n +
      1) • Y := by rw [succ_nsmul]; exact Finset.add_mem_add hu₂ hv₂
    have heq : (u₁ + u₂) + (v₁ + v₂) = (u₁ + v₁) + (u₂ + v₂) := by abel
    rw [heq]
    exact Finset.add_mem_add hn_mem hn_mem'

private lemma signedBall_add_subset {X Y : Finset G} (hX0 : 0 ∈ X) (hXsym : -X = X)
    (hY0 : 0 ∈ Y) (hYsym : -Y = Y) (n : ℕ) :
    ballOn (X + Y) n ⊆ ballOn X n + ballOn Y n := by
  have hX_mem : 0 ∈ X + Y := by simpa using Finset.add_mem_add hX0 hY0
  have hsym : -(X + Y) = X + Y := by
    ext z
    simp only [Finset.mem_neg, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨-u, by rw [← hXsym]; exact Finset.neg_mem_neg hu,
        -v, by rw [← hYsym]; exact Finset.neg_mem_neg hv, by abel⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨-u + -v, ⟨-u, by rw [← hXsym]; exact Finset.neg_mem_neg hu,
        -v, by rw [← hYsym]; exact Finset.neg_mem_neg hv, rfl⟩, by abel⟩
  rw [signedBall_eq_nsmul_of_symm hX_mem hsym, signedBall_eq_nsmul_of_symm hX0 hXsym,
    signedBall_eq_nsmul_of_symm hY0 hYsym]
  exact nsmul_add_subset n X Y

/-- Multiplicative compression gain factor for `(3, 2)`. -/
irreducible_def gain3 : ℕ := 2 ^ 1678 * 3 ^ 10

lemma gain3_pos : 0 < gain3 := by
  rw [gain3_def]
  positivity

private lemma gain3_eq_prod :
    2 * den3 * (4 * mult3) * (2 ^ Fintype.card (Slots 3) * sampleSize3) = gain3 := by
  have hslots : Fintype.card (Slots 3) = 6 := by decide
  have hfinset : Fintype.card (Finset (Slots 3)) = 64 := by
    rw [Fintype.card_finset, hslots]; decide
  have hloss : lossSlots = 2 ^ 13 := by
    unfold lossSlots loss
    rw [Fintype.card_prod, hfinset]; decide
  rw [gain3_def]
  unfold sampleSize3 mult3 den3
  rw [hloss, hslots, hfinset, ← pow_mul]
  rw [show (13 * 64 : ℕ) = 832 by decide]
  generalize hpow : (2 : ℕ) ^ 832 = X
  calc 2 * 18 * (4 * (27 * X)) * (2 ^ 6 * (8 * 18 * (27 * X)))
      = (2 ^ 14 * 3 ^ 10) * (X * X) := by ring
    _ = (2 ^ 14 * 3 ^ 10) * (2 ^ 832 * 2 ^ 832) := by rw [← hpow]
    _ = 2 ^ 1678 * 3 ^ 10 := by
        rw [← pow_add, show (832 + 832 : ℕ) = 1664 by decide,
          mul_right_comm, ← pow_add, show (14 + 1664 : ℕ) = 1678 by decide]

private irreducible_def errRad : ℕ := 24
private irreducible_def touchRad : ℕ := 48
private irreducible_def compressionRadius : ℕ := 49

private lemma errRad_val : errRad = 24 := errRad_def
private lemma touchRad_eq : errRad + errRad = touchRad := by rw [errRad_def, touchRad_def]
private lemma compressionRadius_eq : 1 + touchRad = compressionRadius := by rw [touchRad_def,
    compressionRadius_def]
private lemma compressionRadius_val : compressionRadius = 49 := compressionRadius_def

private lemma fixing3 {W α : Type*} [Fintype W] [Fintype α] [DecidableEq α]
    (u : W → Fin 3 → α)
    (hu : ∀ y : Fin 3 → α, (Finset.univ.filter fun w : W => u w = y).card ≤ 27)
    (w : W) (S : Finset W) (T : Finset (Fin 3))
    (heq : ∀ z ∈ S, ∀ i ∈ T, u z i = u w i) :
    S.card * Fintype.card α ^ T.card ≤ 27 * Fintype.card α ^ 3 := by
  classical
  let g : W → (↥(Tᶜ) → α) := fun z i => u z i.val
  have hfib : ∀ f : ↥(Tᶜ) → α, (S.filter fun z => g z = f).card ≤ 27 := by
    intro f
    rcases (S.filter fun z => g z = f).eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
    · simp [hemp]
    have hsub : S.filter (fun z => g z = f) ⊆ Finset.univ.filter fun z : W => u z = u z₀ := by
      intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ T
      · exact (heq z (Finset.mem_filter.mp hz).1 i hi).trans
          (heq z₀ (Finset.mem_filter.mp hz₀).1 i hi).symm
      · have hfilter := congrFun ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp
          hz₀).2.symm)
          ⟨i, Finset.mem_compl.mpr hi⟩
        exact hfilter
    exact (Finset.card_le_card hsub).trans (hu (u z₀))
  have hS : S.card ≤ 27 * Fintype.card (↥(Tᶜ) → α) := by
    calc S.card
        = ∑ f : ↥(Tᶜ) → α, (S.filter fun z => g z = f).card :=
          Finset.card_eq_sum_card_fiberwise (f := g) fun _ _ => Finset.mem_univ _
      _ ≤ ∑ _f : ↥(Tᶜ) → α, 27 := Finset.sum_le_sum fun f _ => hfib f
      _ = 27 * Fintype.card (↥(Tᶜ) → α) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [Fintype.card_fun, Fintype.card_coe] at hS
  calc S.card * Fintype.card α ^ T.card
      ≤ 27 * Fintype.card α ^ Tᶜ.card * Fintype.card α ^ T.card :=
        Nat.mul_le_mul_right _ hS
    _ = 27 * Fintype.card α ^ (Tᶜ.card + T.card) := by rw [mul_assoc, ← pow_add]
    _ = 27 * Fintype.card α ^ 3 := by
        rw [Finset.card_compl_add_card, Fintype.card_fin]

private lemma small_mass3 {W α : Type*} [Fintype W] [Fintype α] [DecidableEq α]
    (u v : W → Fin 3 → α)
    (hu : ∀ y : Fin 3 → α, (Finset.univ.filter fun w : W => u w = y).card ≤ 27)
    (hv : ∀ y : Fin 3 → α, (Finset.univ.filter fun w : W => v w = y).card ≤ 27)
    {q : ℕ} (hq : 0 < q) (hm : q ^ 2 ≤ Fintype.card α)
    (w : W) (S : Finset (Slots 3)) (hne : S.toLeft.card ≠ S.toRight.card) :
    mass (both3 u v) q w S ≤ 27 * Fintype.card α ^ 3 := by
  have hcard : S.toLeft.card + S.toRight.card = S.card := Finset.card_toLeft_add_card_toRight
  let F := box (proj (both3 u v) S) w
  have hinc : ∀ z ∈ F, ∀ i ∈ S, both3 u v z i = both3 u v w i := fun z hz =>
    proj_eq.mp ((mem_box (proj (both3 u v) S) w z).mp hz)
  have haux : ∀ t : ℕ, S.card + 1 ≤ 2 * t → q ^ (S.card + 1) ≤ Fintype.card α ^ t := by
    intro t ht
    exact (Nat.pow_le_pow_right hq ht).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hm t)
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact (Nat.mul_le_mul_left F.card (haux S.toRight.card (by omega))).trans
      (fixing3 v hv w F S.toRight fun z hz i hi => hinc z hz (.inr i) (Finset.mem_toRight.mp hi))
  · exact (Nat.mul_le_mul_left F.card (haux S.toLeft.card (by omega))).trans
      (fixing3 u hu w F S.toLeft fun z hz i hi => hinc z hz (.inl i) (Finset.mem_toLeft.mp hi))

private lemma fixed_pair3 {W α : Type*} [Fintype W] [Fintype α] [DecidableEq α]
    (u v : W → Fin 3 → α)
    (hu : ∀ y : Fin 3 → α, (Finset.univ.filter fun w : W => u w = y).card ≤ 27)
    (hv : ∀ y : Fin 3 → α, (Finset.univ.filter fun w : W => v w = y).card ≤ 27)
    (hne : ∀ w : W, (↑(List.ofFn (u w)) : Multiset α) ≠ ↑(List.ofFn (v w)))
    (hW : Fintype.card W = Fintype.card α ^ 3)
    {q : ℕ} (hq : 0 < q) (hm : q ^ 2 ≤ Fintype.card α) :
    ∃ (i j : Fin 3) (S : Finset W), Fintype.card α ^ 3 ≤ den3 * S.card ∧
      ∀ w ∈ S, u w i ≠ v w j ∧
        ∀ T : Finset (Slots 3), Sum.inl i ∈ T → Sum.inr j ∉ T →
          mass (both3 u v) q w T ≤ mult3 * Fintype.card α ^ 3 := by
  classical
  let m := Fintype.card α
  let L := both3 u v
  let K := lossSlots
  have hK : 0 < K := lossSlots_pos
  obtain ⟨Z, hZ, hgood⟩ := regular_rows L q
  rw [hW] at hZ
  let P (w : W) (r : Fin 3 × Fin 3) : Prop := u w r.1 ≠ v w r.2 ∧
    ∀ T : Finset (Slots 3), Sum.inl r.1 ∈ T → Sum.inr r.2 ∉ T →
      mass L q w T ≤ mult3 * m ^ 3
  have hex : ∀ w ∈ Z, ∃ r : Fin 3 × Fin 3, P w r := by
    intro w hw
    obtain ⟨i, j, he, hf⟩ := cut_pair (u w) (v w) (hne w) (fun T => (mass L q w T : ℝ))
      (K := (K : ℝ)) (B := ((27 * m ^ 3 : ℕ) : ℝ)) (by exact_mod_cast hK) (by positivity)
      (fun _ => by positivity)
      (fun S hS => Nat.cast_le.mpr (small_mass3 u v hu hv hq hm w S hS))
      (fun S T => by exact_mod_cast hgood w hw S T)
    refine ⟨(i, j), he, fun T ha hb => ?_⟩
    unfold mult3
    rw [mul_right_comm]
    exact_mod_cast hf T ha hb
  let D (r : Fin 3 × Fin 3) := Z.filter fun w => P w r
  have hcov : Z ⊆ Finset.univ.biUnion D := by
    intro w hw
    obtain ⟨r, hr⟩ := hex w hw
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hw, hr⟩⟩
  obtain ⟨r, _, hr⟩ :=
    Finset.exists_max_image Finset.univ (fun r => (D r).card) Finset.univ_nonempty
  have hle := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hr))
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hle
  refine ⟨r.1, r.2, D r, ?_, fun _ hw => (Finset.mem_filter.mp hw).2⟩
  unfold den3
  calc m ^ 3 ≤ 2 * Z.card := hZ
    _ ≤ 2 * (3 * 3 * (D r).card) := Nat.mul_le_mul_left 2 hle
    _ = 18 * (D r).card := by ring

private lemma heavy_uniform_fibres {W α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset W) (f : W → α) {M D H : ℕ}
    (hM : 0 < M) (hsize : M ≤ D * S.card)
    (hlight : ∀ x : α, (S.filter fun w => f w = x).card * Fintype.card α ≤ H * M) :
    ∃ X : Finset α, Fintype.card α ≤ 2 * D * H * X.card ∧
      ∀ x ∈ X, M ≤ 2 * D * Fintype.card α * (S.filter fun w => f w = x).card := by
  let m := Fintype.card α
  let c (x : α) := (S.filter fun w => f w = x).card
  let X := Finset.univ.filter fun x => M ≤ 2 * D * m * c x
  refine ⟨X, ?_, fun _ hx => (Finset.mem_filter.mp hx).2⟩
  have hstep : ∀ x : α, 2 * D * m * c x ≤ M + if x ∈ X then 2 * D * H * M else 0 := by
    intro x
    split_ifs with hx
    · calc 2 * D * m * c x = 2 * D * (c x * m) := by ring
        _ ≤ 2 * D * (H * M) := Nat.mul_le_mul_left _ (hlight x)
        _ ≤ M + 2 * D * H * M := by rw [← mul_assoc]; omega
    · have hlt : 2 * D * m * c x ≤ M :=
        le_of_not_ge fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hstep x
  have hc : ∑ x : α, c x = S.card :=
    (Finset.card_eq_sum_card_fiberwise (f := f) fun _ _ => Finset.mem_univ _).symm
  rw [← Finset.mul_sum, hc, Finset.sum_add_distrib, ← Finset.sum_filter,
    show Finset.univ.filter (fun x => x ∈ X) = X by ext; simp,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul] at hsum
  apply Nat.le_of_mul_le_mul_right _ hM
  have hms : m * M ≤ 2 * D * m * S.card := by
    have := Nat.mul_le_mul_left m hsize
    nlinarith
  nlinarith

private lemma prescribe3 {W α : Type*} [Fintype W] [Fintype α] [DecidableEq α]
    (L : W → Slots 3 → α) (S : Finset W) (a b : Slots 3) {q M : ℕ}
    (hbound : ∀ w ∈ S, ∀ T : Finset (Slots 3), a ∈ T → b ∉ T →
      mass L q w T ≤ mult3 * M)
    (hab : a ≠ b) (hnq : Fintype.card α ≤ 4 * q ^ 2)
    (x : α) (hs : M ≤ 2 * den3 * Fintype.card α * (S.filter fun w => L w a = x).card) :
    Regular (fun (w : ↥(S.filter fun w => L w a = x))
      (i : ↥((Finset.univ.erase a).erase b)) => L w.val i.val) (4 * q) sampleSize3 := by
  classical
  intro T z
  let F := S.filter fun w => L w a = x
  let U := Finset.univ.filter fun w : F => ∀ j : T, L w.val j.val.val = z j
  let V := insert a (T.image fun j : ↥((Finset.univ.erase a).erase b) => j.val)
  have hskip : ∀ i : ↥((Finset.univ.erase a).erase b), i.val ≠ a ∧ i.val ≠ b := fun i =>
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp i.prop).2).1, (Finset.mem_erase.mp i.prop).1⟩
  have hma : a ∉ T.image fun j : ↥((Finset.univ.erase a).erase b) => j.val := by
    intro h; obtain ⟨i, _, he⟩ := Finset.mem_image.mp h; exact (hskip i).1 he
  have hmb : b ∉ V := by
    intro h
    have hsymm := (Finset.mem_insert.mp h).resolve_left hab.symm
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hsymm
    exact (hskip i).2 he
  have hVcard : V.card = T.card + 1 := by
    dsimp only [V]
    rw [Finset.card_insert_of_notMem hma, Finset.card_image_of_injective _ Subtype.val_injective]
  have hq : 0 < q := by
    by_contra hzero
    have : Nonempty α := ⟨x⟩
    have hpos : 0 < Fintype.card α := Fintype.card_pos
    rw [show q = 0 by omega] at hnq
    simp at hnq
  have hcost : U.card * q ^ (T.card + 1 + 1) ≤ mult3 * M := by
    rcases U.eq_empty_or_nonempty with hemp | ⟨w, hw⟩
    · simp [hemp]
    have hinc : U.image Subtype.val ⊆ box (proj L V) w.val := by
      intro t ht
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
      refine (mem_box (proj L V) w.val r.val).mpr (proj_eq.mpr fun i hi => ?_)
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (Finset.mem_filter.mp r.prop).2.trans (Finset.mem_filter.mp w.prop).2.symm
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact ((Finset.mem_filter.mp hr).2 ⟨j, hj⟩).trans
          ((Finset.mem_filter.mp hw).2 ⟨j, hj⟩).symm
    have hcard := Finset.card_le_card hinc
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hcard
    have he := hbound w.val (Finset.mem_filter.mp w.prop).1 V (Finset.mem_insert_self _ _) hmb
    unfold mass at he
    rw [hVcard] at he
    exact (Nat.mul_le_mul_right _ hcard).trans he
  change U.card * Fintype.card α ^ T.card ≤ sampleSize3 * (4 * q) ^ T.card * Fintype.card F
  rw [Fintype.card_coe]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < q ^ 2)
  calc U.card * Fintype.card α ^ T.card * q ^ 2
      ≤ U.card * (4 * q * q) ^ T.card * q ^ 2 := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
        rw [mul_assoc, ← sq]; exact hnq
    _ = U.card * q ^ (T.card + 1 + 1) * (4 * q) ^ T.card := by
        rw [mul_pow (4 * q) q]; ring
    _ ≤ mult3 * (2 * den3 * (4 * q ^ 2) * F.card) * (4 * q) ^ T.card := by
        refine Nat.mul_le_mul_right _ (hcost.trans (Nat.mul_le_mul_left _ (hs.trans ?_)))
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnq)
    _ = sampleSize3 * (4 * q) ^ T.card * F.card * q ^ 2 := by
        unfold sampleSize3; ring

private lemma mark3 {W α : Type*} [Fintype W] [Fintype α] [DecidableEq α]
    (L : W → Slots 3 → α) (S : Finset W) (a b : Slots 3) {q M : ℕ}
    (hbound : ∀ w ∈ S, ∀ T : Finset (Slots 3), a ∈ T → b ∉ T →
      mass L q w T ≤ mult3 * M)
    (hab : a ≠ b) (hnq : Fintype.card α ≤ 4 * q ^ 2)
    (hq : 0 < q) (hM : 0 < M) (hsize : M ≤ den3 * S.card) :
    ∃ U Y : Finset α, U.card ≤ Fintype.card (Slots 3) * (4 * q) ∧
      Fintype.card α ≤ gain3 * Y.card ∧
      ∀ x ∈ Y, ∃ w ∈ S, L w a = x ∧ ∀ i : Slots 3, i ≠ a →
        i ≠ b → L w i ∈ U := by
  classical
  let f : W → α := fun w => L w a
  let F (x : α) := S.filter fun w => f w = x
  have hlight : ∀ x : α, (F x).card * Fintype.card α ≤ 4 * mult3 * M := by
    intro x
    rcases (F x).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
    · simp [hemp]
    have hsub : F x ⊆ box (proj L {a}) w := by
      intro z hz
      refine (mem_box (proj L {a}) w z).mpr (proj_eq.mpr fun i hi => ?_)
      rw [Finset.mem_singleton.mp hi]
      exact (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm
    have hcost := hbound w (Finset.mem_filter.mp hw).1 {a} (by simp) (by simp [hab.symm])
    unfold mass at hcost
    rw [Finset.card_singleton] at hcost
    have hmul := Nat.mul_le_mul (Finset.card_le_card hsub) hnq
    calc (F x).card * Fintype.card α
        ≤ (box (proj L {a}) w).card * (4 * q ^ 2) := hmul
      _ = 4 * ((box (proj L {a}) w).card * q ^ (1 + 1)) := by ring
      _ ≤ 4 * (mult3 * M) := Nat.mul_le_mul_left 4 hcost
      _ = 4 * mult3 * M := by ring
  obtain ⟨X, hX, hheavy⟩ := heavy_uniform_fibres S f hM hsize hlight
  have hSpos : 0 < S.card := Nat.pos_of_mul_pos_left (hM.trans_le hsize)
  have : Nonempty α := ⟨f (Finset.card_pos.mp hSpos).choose⟩
  let V (x : X) := ↥(F x.val)
  let J := ↥((Finset.univ.erase a).erase b)
  let p (x : X) (w : V x) (i : J) : α := L w.val i.val
  have hneV : ∀ x ∈ (Finset.univ : Finset X), Nonempty (V x) := by
    intro x _
    refine Nonempty.to_subtype (Finset.card_pos.mp ?_)
    exact Nat.pos_of_mul_pos_left (hM.trans_le (hheavy x.val x.prop))
  have hreg : ∀ x ∈ (Finset.univ : Finset X), Regular (p x) (4 * q) sampleSize3 := fun x _ =>
    prescribe3 L S a b hbound hab hnq x.val (hheavy x.val x.prop)
  have hss : 0 < sampleSize3 := by
    have := lossSlots_pos
    unfold sampleSize3 mult3 den3
    positivity
  obtain ⟨U, Y, hU, _, hY, hhit⟩ := common_uniform_sample (Finset.univ : Finset X) V hneV p
    (by omega : 0 < 4 * q) hss hreg
  have hJcard : Fintype.card J ≤ Fintype.card (Slots 3) := by
    dsimp only [J]; rw [Fintype.card_coe]; exact Finset.card_le_univ _
  refine ⟨U, Y.image Subtype.val, hU.trans (Nat.mul_le_mul_right _ hJcard), ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_coe] at hY
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    rw [← gain3_eq_prod, mul_assoc (2 * den3 * (4 * mult3))]
    exact hX.trans (Nat.mul_le_mul_left _ (hY.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) hJcard)))))
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw⟩ := hhit t ht
    exact ⟨w.val, (Finset.mem_filter.mp w.prop).1, (Finset.mem_filter.mp w.prop).2,
      fun i hia hib =>
        hw ⟨i, Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia,
          Finset.mem_univ _⟩⟩⟩⟩

private lemma touch3 {R B : Finset G} (hB0 : 0 ∈ B) (hBsym : -B = B)
    (hR : R.Nonempty) (T : TripleTable R B) :
    ∃ P X : Finset G, P.card ≤ 24 * Nat.sqrt R.card ∧ X ⊆ R ∧
      R.card ≤ gain3 * X.card ∧
      ∀ x ∈ X, ∃ y ∈ R, x ≠ y ∧ x - y ∈ ballOn B touchRad + ballOn P 4 := by
  let q := Nat.sqrt R.card
  have hRpos : 0 < R.card := Finset.card_pos.mpr hR
  have hq : 0 < q := Nat.sqrt_pos.mpr hRpos
  have hsq : q ^ 2 ≤ Fintype.card R := by rw [Fintype.card_coe]; exact Nat.sqrt_le' _
  have hup : Fintype.card R ≤ 4 * q ^ 2 := by
    rw [Fintype.card_coe]
    have hlt : R.card < (q + 1) * (q + 1) := Nat.lt_succ_sqrt _
    have hq_le : q + 1 ≤ 2 * q := by omega
    nlinarith [Nat.mul_le_mul hq_le hq_le]
  let u : (Fin 3 → R) → Fin 3 → R := T.row 0
  let v : (Fin 3 → R) → Fin 3 → R := T.row 1
  have hmult : ∀ j : Fin 2, ∀ y : Fin 3 → R,
      (Finset.univ.filter fun w : Fin 3 → R => T.row j w = y).card ≤ 27 := by
    intro j y
    rcases (Finset.univ.filter fun w : Fin 3 → R => T.row j w = y).eq_empty_or_nonempty
      with hemp | ⟨w₀, hw₀⟩
    · simp [hemp]
    let img : Finset R := Finset.univ.image w₀
    have hsub : Finset.univ.filter (fun w : Fin 3 → R => T.row j w = y) ⊆
        Fintype.piFinset fun _ : Fin 3 => img := by
      intro w hw
      rw [Fintype.mem_piFinset]
      intro i
      have hbag : bag w = bag w₀ :=
        T.recover j w w₀ ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hw₀).2.symm)
      have hmem : w i ∈ bag w₀ := by
        rw [← hbag]
        exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
      obtain ⟨l, hl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
      exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have himg : img.card ≤ 3 :=
      Finset.card_image_le.trans (by simp)
    exact Nat.pow_le_pow_left himg 3
  obtain ⟨i, j, S, hsize, hvalid⟩ := fixed_pair3 u v (hmult 0) (hmult 1)
    (fun w => T.distinct w) (by rw [Fintype.card_fun, Fintype.card_fin]) hq hsq
  obtain ⟨U, Y, hU, hY, hhit⟩ := mark3 (both3 u v) S (.inl i) (.inr j)
    (fun w hw => (hvalid w hw).2) (by simp) hup hq
    (pow_pos (by rw [Fintype.card_coe]; exact hRpos) 3) hsize
  let P := U.image (Subtype.val : R → G)
  refine ⟨P, Y.image Subtype.val, ?_, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans (hU.trans ?_)
    have hsc : Fintype.card (Slots 3) = 6 := by decide
    rw [hsc]
    dsimp only [q]
    omega
  · intro x hx; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx; exact z.prop
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    rw [Fintype.card_coe] at hY
    exact hY
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, he, hgood⟩ := hhit t ht
    change u w i = t at he
    subst he
    refine ⟨(v w j).val, (v w j).prop, fun heq => (hvalid w hw).1 (Subtype.ext heq), ?_⟩
    have herr0 : (∑ l : Fin 3, (w l).val) - (∑ l : Fin 3,
      (u w l).val) ∈ ballOn B errRad := by
      rw [errRad_val, signedBall_eq_nsmul_of_symm hB0 hBsym]; exact T.err 0 w
    have herr1 : (∑ l : Fin 3, (w l).val) - (∑ l : Fin 3,
      (v w l).val) ∈ ballOn B errRad := by
      rw [errRad_val, signedBall_eq_nsmul_of_symm hB0 hBsym]; exact T.err 1 w
    have hdiffB : (∑ l : Fin 3, (u w l).val) - (∑ l : Fin 3, (v w l).val) ∈
        ballOn B touchRad := by
      have hsub := sub_mem_ballOn herr1 herr0
      rw [touchRad_eq] at hsub
      simpa [sub_sub_sub_cancel_left] using hsub
    have hu_sum : ∑ l ∈ Finset.univ.erase i, (u w l).val ∈ ballOn P 2 := by
      have hcard : (Finset.univ.erase i).card * 1 = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          mul_one]
      rw [← hcard]
      exact sum_mem_signedBall (Finset.univ.erase i) (fun l => (u w l).val) P 1 fun l hl =>
        mem_ballOn_one (Finset.mem_image_of_mem Subtype.val
          (hgood (.inl l) (by intro h; exact (Finset.mem_erase.mp hl).1 (Sum.inl.inj h))
            (by simp)))
    have hv_sum : ∑ l ∈ Finset.univ.erase j, (v w l).val ∈ ballOn P 2 := by
      have hcard : (Finset.univ.erase j).card * 1 = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
          mul_one]
      rw [← hcard]
      exact sum_mem_signedBall (Finset.univ.erase j) (fun l => (v w l).val) P 1 fun l hl =>
        mem_ballOn_one (Finset.mem_image_of_mem Subtype.val
          (hgood (.inr l) (by simp)
            (by intro h; exact (Finset.mem_erase.mp hl).1 (Sum.inr.inj h))))
    have hdiffP : (∑ l ∈ Finset.univ.erase j, (v w l).val) -
        (∑ l ∈ Finset.univ.erase i, (u w l).val) ∈ ballOn P 4 :=
      sub_mem_ballOn hv_sum hu_sum
    have hident : (u w i).val - (v w j).val =
        ((∑ l : Fin 3, (u w l).val) - (∑ l : Fin 3, (v w l).val)) +
        ((∑ l ∈ Finset.univ.erase j, (v w l).val) -
          (∑ l ∈ Finset.univ.erase i, (u w l).val)) := by
      have hadd := Finset.add_sum_erase Finset.univ (fun l : Fin 3 => (u w l).val)
        (Finset.mem_univ i)
      have hadd' := Finset.add_sum_erase Finset.univ (fun l : Fin 3 => (v w l).val)
        (Finset.mem_univ j)
      rw [← hadd, ← hadd']
      abel
    rw [hident]
    exact Finset.add_mem_add hdiffB hdiffP

/-- Max-cut domination: if every vertex in `X ⊆ R` has a distinct neighbor in `R` within a
symmetric ball `B`, there is a subset `V ⊆ R` with `2 * V.card + X.card ≤ 2 * R.card` that
dominates all of `R` within `B`. -/
private lemma dominate {R X B : Finset G} (hB0 : 0 ∈ B) (hBsym : -B = B)
    (hXR : X ⊆ R) (hgood : ∀ x ∈ X, ∃ y ∈ R, x ≠ y ∧ x - y ∈ B) :
    ∃ V ⊆ R, 2 * V.card + X.card ≤ 2 * R.card ∧
      ∀ r ∈ R, ∃ y ∈ V, r - y ∈ B := by
  classical
  let cut (U : Finset G) : Finset (G × G) :=
    (U ×ˢ (R \ U)).filter fun p => p.1 ≠ p.2 ∧ p.1 - p.2 ∈ B
  have hne : R.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_max_image R.powerset (fun U => (cut U).card) hne
  have hUR : U ⊆ R := Finset.mem_powerset.mp hUmem
  have hdom_in : ∀ r ∈ X, r ∉ U → ∃ y ∈ U, r - y ∈ B := by
    intro r hrX hrU
    by_contra hno
    push Not at hno
    obtain ⟨z, hzR, hrz, hdiff⟩ := hgood r hrX
    have hzU : z ∉ U := fun hz => hno z hz hdiff
    let U' := insert r U
    have hU'mem : U' ∈ R.powerset :=
      Finset.mem_powerset.mpr (Finset.insert_subset (hXR hrX) hUR)
    have hsub : cut U ⊆ cut U' := by
      intro p hp
      obtain ⟨hpprod, hpne, hpB⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpprod
      obtain ⟨hp2R, hp2U⟩ := Finset.mem_sdiff.mp hp2
      have hp2r : p.2 ≠ r := by
        intro heq
        subst heq
        have hneg : p.2 - p.1 ∈ B := by
          have := Finset.neg_mem_neg hpB
          rw [hBsym, neg_sub] at this
          exact this
        exact hno p.1 hp1 hneg
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem hp1,
        Finset.mem_sdiff.mpr ⟨hp2R, fun h => by
          rcases Finset.mem_insert.mp h with rfl | h
          · exact hp2r rfl
          · exact hp2U h⟩⟩, hpne, hpB⟩
    have hnew : (r, z) ∈ cut U' ∧ (r, z) ∉ cut U := by
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,
        Finset.mem_sdiff.mpr ⟨hzR, fun h => by
          rcases Finset.mem_insert.mp h with h | h
          · exact hrz h.symm
          · exact hzU h⟩⟩, hrz, hdiff⟩, ?_⟩
      intro hmem
      exact hrU (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
    have hlt : (cut U).card < (cut U').card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨(r, z), hnew.1, hnew.2⟩)
    exact Nat.not_lt.mpr (hUmax U' hU'mem) hlt
  have hdom_out : ∀ r ∈ X, r ∈ U → ∃ y ∈ R \ U, r - y ∈ B := by
    intro r hrX hrU
    by_contra hno
    push Not at hno
    obtain ⟨z, hzR, hrz, hdiff⟩ := hgood r hrX
    have hzU : z ∈ U := by
      by_contra hz
      exact hno z (Finset.mem_sdiff.mpr ⟨hzR, hz⟩) hdiff
    let U' := U.erase r
    have hU'mem : U' ∈ R.powerset :=
      Finset.mem_powerset.mpr ((Finset.erase_subset r U).trans hUR)
    have hsub : cut U ⊆ cut U' := by
      intro p hp
      obtain ⟨hpprod, hpne, hpB⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpprod
      obtain ⟨hp2R, hp2U⟩ := Finset.mem_sdiff.mp hp2
      have hp1r : p.1 ≠ r := by
        intro heq
        subst heq
        exact hno p.2 (Finset.mem_sdiff.mpr ⟨hp2R, hp2U⟩) hpB
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hp1r,
        hp1⟩,
        Finset.mem_sdiff.mpr ⟨hp2R, fun h => hp2U (Finset.mem_of_mem_erase h)⟩⟩, hpne, hpB⟩
    have hdiff' : z - r ∈ B := by
      have := Finset.neg_mem_neg hdiff
      rw [hBsym, neg_sub] at this
      exact this
    have hnew : (z, r) ∈ cut U' ∧ (z, r) ∉ cut U := by
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hrz.symm, hzU⟩,
         Finset.mem_sdiff.mpr ⟨hXR hrX, Finset.notMem_erase r U⟩⟩, hrz.symm, hdiff'⟩, ?_⟩
      intro hmem
      exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).2).2 hrU
    have hlt : (cut U).card < (cut U').card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨(z, r), hnew.1, hnew.2⟩)
    exact Nat.not_lt.mpr (hUmax U' hU'mem) hlt
  let A₁ := (U ∩ X) ∪ (R \ X)
  let A₂ := ((R \ U) ∩ X) ∪ (R \ X)
  have hA₁R : A₁ ⊆ R :=
    Finset.union_subset (Finset.inter_subset_left.trans hUR) Finset.sdiff_subset
  have hA₂R : A₂ ⊆ R :=
    Finset.union_subset (Finset.inter_subset_left.trans Finset.sdiff_subset) Finset.sdiff_subset
  have hA₁dom : ∀ r ∈ R, ∃ y ∈ A₁, r - y ∈ B := by
    intro r hrR
    by_cases hrA : r ∈ A₁
    · exact ⟨r, hrA, by rw [sub_self]; exact hB0⟩
    · have hrX : r ∈ X := by
        by_contra h
        exact hrA (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hrR, h⟩))
      have hrU : r ∉ U := fun h =>
        hrA (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hrX⟩))
      obtain ⟨y, hyU, hyB⟩ := hdom_in r hrX hrU
      by_cases hyX : y ∈ X
      · exact ⟨y, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyU, hyX⟩), hyB⟩
      · exact ⟨y, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hUR hyU, hyX⟩), hyB⟩
  have hA₂dom : ∀ r ∈ R, ∃ y ∈ A₂, r - y ∈ B := by
    intro r hrR
    by_cases hrA : r ∈ A₂
    · exact ⟨r, hrA, by rw [sub_self]; exact hB0⟩
    · have hrX : r ∈ X := by
        by_contra h
        exact hrA (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hrR, h⟩))
      have hrU : r ∈ U := by
        by_contra h
        exact hrA (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hrR, h⟩, hrX⟩))
      obtain ⟨y, hyRU, hyB⟩ := hdom_out r hrX hrU
      have hyR : y ∈ R := (Finset.mem_sdiff.mp hyRU).1
      by_cases hyX : y ∈ X
      · exact ⟨y, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyRU, hyX⟩), hyB⟩
      · exact ⟨y, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyR, hyX⟩), hyB⟩
  have hdisj₁ : Disjoint (U ∩ X) (R \ X) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisj₂ : Disjoint ((R \ U) ∩ X) (R \ X) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hpartX : (U ∩ X).card + ((R \ U) ∩ X).card = X.card := by
    have hdisj : Disjoint (U ∩ X) ((R \ U) ∩ X) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2 (Finset.mem_inter.mp hx1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
    · intro hx
      by_cases h : x ∈ U
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨⟨hXR hx, h⟩, hx⟩
  have hpartR : X.card + (R \ X).card = R.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hXR
  have hsum : A₁.card + A₂.card + X.card = 2 * R.card := by
    rw [Finset.card_union_of_disjoint hdisj₁, Finset.card_union_of_disjoint hdisj₂]
    omega
  by_cases hle : A₁.card ≤ A₂.card
  · exact ⟨A₁, hA₁R, by omega, hA₁dom⟩
  · exact ⟨A₂, hA₂R, by omega, hA₂dom⟩

/-- One step of relative compression: either some triple of nonempty fibres forms a sum-closed
triple box inside `B`, or `R` shrinks by a fixed multiplicative factor at cost `≤ 24 √|R|`
marks and ball expansion `49 • B + ballOn P 4`. -/
private lemma compress_cover {A R B : Finset G} (hB0 : 0 ∈ B) (hBsym : -B = B)
    (hA : A.Nonempty) (hunif : Uniform A 3 2)
    (hcov : ∀ a ∈ A, ∃ t ∈ R, a - t ∈ B) :
    (∃ (U : Fin 3 → Finset G) (x : Fin 3 → G),
      (∀ i, (U i).Nonempty) ∧ ClosedBox U ∧ ∀ i, U i ⊆ {x i} + B) ∨
    (∃ (R' P : Finset G), R' ⊆ R ∧ P.card ≤ 24 * Nat.sqrt R.card ∧
      2 * gain3 * R'.card ≤ (2 * gain3 - 1) * R.card ∧
      ∀ a ∈ A, ∃ t ∈ R', a - t ∈ ballOn B compressionRadius + ballOn P 4) := by
  let R₀ := R.filter fun r => (A.filter fun a => a - r ∈ B).Nonempty
  have hR₀sub : R₀ ⊆ R := Finset.filter_subset _ _
  have hcov₀ : ∀ a ∈ A, ∃ t ∈ R₀, a - t ∈ B := by
    intro a ha
    obtain ⟨t, htR, htB⟩ := hcov a ha
    exact ⟨t, Finset.mem_filter.mpr ⟨htR, ⟨a, Finset.mem_filter.mpr ⟨ha,
      htB⟩⟩⟩, htB⟩
  have hR₀ne : R₀.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨t, ht, _⟩ := hcov₀ a ha
    exact ⟨t, ht⟩
  by_cases hbox : ∃ t : Fin 3 → R₀,
      ClosedBox (fun i : Fin 3 => A.filter fun a => a - (t i).val ∈ B)
  · left
    obtain ⟨t, hclosed⟩ := hbox
    refine ⟨fun i => A.filter fun a => a - (t i).val ∈ B, fun i => (t i).val, ?_, hclosed, ?_⟩
    · intro i; exact (Finset.mem_filter.mp (t i).prop).2
    · intro i a ha
      have hB := (Finset.mem_filter.mp ha).2
      exact Finset.mem_add.mpr ⟨(t i).val, Finset.mem_singleton_self _,
        a - (t i).val, hB, by abel⟩
  · right
    push Not at hbox
    have hproj := proj_triple hBsym hunif hcov₀ hbox
    obtain ⟨T⟩ := tripleTable_of_proj hB0 hBsym hproj
    obtain ⟨P, X, hP, hXR₀, hgain, htouch⟩ := touch3 hB0 hBsym hR₀ne T
    let B' := ballOn B touchRad + ballOn P 4
    have hB'0 : 0 ∈ B' := by
      simpa using Finset.add_mem_add (zero_mem_ballOn B touchRad) (zero_mem_ballOn P 4)
    have hB'sym : -B' = B' := by
      ext x
      simp only [B', Finset.mem_neg, Finset.mem_add]
      constructor
      · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
        exact ⟨-u, neg_mem_ballOn hu, -v, neg_mem_ballOn hv, by abel⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        exact ⟨-u + -v, ⟨-u, neg_mem_ballOn hu, -v, neg_mem_ballOn hv,
          rfl⟩, by abel⟩
    obtain ⟨R', hR'R₀, hR'card, hdom⟩ := dominate hB'0 hB'sym hXR₀ htouch
    refine ⟨R', P, hR'R₀.trans hR₀sub, hP.trans (Nat.mul_le_mul_left 24
      (Nat.sqrt_le_sqrt (Finset.card_le_card hR₀sub))), ?_, ?_⟩
    · have hcardgain3_le : 2 * gain3 * R'.card + R₀.card ≤ 2 * gain3 * R₀.card := by
        have hmul := Nat.mul_le_mul_left gain3 hR'card
        nlinarith [hmul, hgain]
      have hpos : 1 ≤ 2 * gain3 := by have := gain3_pos; omega
      have hcardgain3_le' : 2 * gain3 * R'.card ≤ (2 * gain3 - 1) * R₀.card := by
        rw [Nat.sub_mul, one_mul]
        omega
      exact hcardgain3_le'.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hR₀sub))
    · intro a ha
      obtain ⟨r, hrR₀, har⟩ := hcov₀ a ha
      obtain ⟨y, hyR', hry⟩ := hdom r hrR₀
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp hry
      refine ⟨y, hyR', ?_⟩
      have hident : a - y = ((a - r) + u) + v := by
        have : r - y = u + v := huv.symm
        calc a - y = (a - r) + (r - y) := by abel
          _ = (a - r) + (u + v) := by rw [this]
          _ = ((a - r) + u) + v := by abel
      rw [hident]
      have hsum : (a - r) + u ∈ ballOn B compressionRadius := by
        rw [← compressionRadius_eq]
        exact add_mem_ballOn (mem_ballOn_one har) hu
      exact Finset.add_mem_add hsum hv

/-- Iterated `j`-step relative compression: either a sum-closed triple box emerges early inside
`ballOn B (49 ^ j) + ballOn D (49 ^ j - 1)`, or `R` shrinks by `((2 * gain3 - 1) / (2 * gain3))
^ j` at cost `≤ 24 * j * √|R|` marks. -/
lemma compress_iter {A R B : Finset G}
    (hA : A.Nonempty) (hunif : Uniform A 3 2)
    (hcov : ∀ a ∈ A, ∃ t ∈ R, a - t ∈ B) (j : ℕ) :
    (∃ (D : Finset G) (U : Fin 3 → Finset G) (x : Fin 3 → G),
      D.card ≤ 24 * j * Nat.sqrt R.card ∧
      (∀ i, (U i).Nonempty) ∧ ClosedBox U ∧
      ∀ i, U i ⊆ {x i} + (ballOn B (49 ^ j) + ballOn D (49 ^ j - 1))) ∨
    (∃ (Rj D : Finset G), Rj ⊆ R ∧ D.card ≤ 24 * j * Nat.sqrt R.card ∧
      (2 * gain3) ^ j * Rj.card ≤ (2 * gain3 - 1) ^ j * R.card ∧
      ∀ a ∈ A, ∃ t ∈ Rj, a - t ∈ ballOn B (49 ^ j) + ballOn D (49 ^ j - 1)) := by
  induction j with
  | zero =>
    right
    refine ⟨R, ∅, Finset.Subset.rfl, by simp, by simp, fun a ha => ?_⟩
    obtain ⟨t, htR, htB⟩ := hcov a ha
    refine ⟨t, htR, ?_⟩
    simp only [pow_zero, Nat.sub_self]
    simpa using Finset.add_mem_add (mem_ballOn_one htB) (zero_mem_ballOn (∅ : Finset G) 0)
  | succ j ih =>
    rcases ih with ⟨D, U, x, hD, hne, hclosed, hU⟩ | ⟨Rj, D, hRjR, hD, hshrink, hcovj⟩
    · left
      refine ⟨D, U, x, hD.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 (Nat.le_succ j))),
        hne, hclosed, fun i => (hU i).trans ?_⟩
      refine Finset.add_subset_add Finset.Subset.rfl (Finset.add_subset_add ?_ ?_)
      · exact ballOn_mono Finset.Subset.rfl (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))
      · exact ballOn_mono Finset.Subset.rfl (Nat.sub_le_sub_right
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)) 1)
    · let Bj := ballOn B (49 ^ j) + ballOn D (49 ^ j - 1)
      have hBj0 : 0 ∈ Bj := by
        simpa using Finset.add_mem_add (zero_mem_ballOn B (49 ^ j))
          (zero_mem_ballOn D (49 ^ j - 1))
      have hBjsym : -Bj = Bj := by
        ext z
        simp only [Bj, Finset.mem_neg, Finset.mem_add]
        constructor
        · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
          exact ⟨-u, neg_mem_ballOn hu, -v, neg_mem_ballOn hv, by abel⟩
        · rintro ⟨u, hu, v, hv, rfl⟩
          exact ⟨-u + -v, ⟨-u, neg_mem_ballOn hu, -v, neg_mem_ballOn hv,
            rfl⟩, by abel⟩
      rcases compress_cover hBj0 hBjsym hA hunif hcovj with
        ⟨U, x, hne, hclosed, hU⟩ | ⟨R', P, hR'Rj, hP, hstep, hcov'⟩
      · left
        refine ⟨D, U, x,
          hD.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 (Nat.le_succ j))),
          hne, hclosed, fun i => (hU i).trans ?_⟩
        refine Finset.add_subset_add Finset.Subset.rfl (Finset.add_subset_add ?_ ?_)
        · exact ballOn_mono Finset.Subset.rfl
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))
        · exact ballOn_mono Finset.Subset.rfl (Nat.sub_le_sub_right
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)) 1)
      · right
        refine ⟨R', D ∪ P, hR'Rj.trans hRjR, ?_, ?_, ?_⟩
        · calc (D ∪ P).card ≤ D.card + P.card := Finset.card_union_le D P
            _ ≤ 24 * j * Nat.sqrt R.card + 24 * Nat.sqrt Rj.card := Nat.add_le_add hD hP
            _ ≤ 24 * j * Nat.sqrt R.card + 24 * Nat.sqrt R.card :=
                Nat.add_le_add_left (Nat.mul_le_mul_left 24
                  (Nat.sqrt_le_sqrt (Finset.card_le_card hRjR))) _
            _ = 24 * (j + 1) * Nat.sqrt R.card := by ring
        · rw [pow_succ, pow_succ]
          calc (2 * gain3) ^ j * (2 * gain3) * R'.card
              = (2 * gain3) ^ j * (2 * gain3 * R'.card) := by ring
            _ ≤ (2 * gain3) ^ j * ((2 * gain3 - 1) * Rj.card) :=
                Nat.mul_le_mul_left _ hstep
            _ = (2 * gain3 - 1) * ((2 * gain3) ^ j * Rj.card) := by ring
            _ ≤ (2 * gain3 - 1) * ((2 * gain3 - 1) ^ j * R.card) :=
                Nat.mul_le_mul_left _ hshrink
            _ = (2 * gain3 - 1) ^ j * (2 * gain3 - 1) * R.card := by ring
        · intro a ha
          obtain ⟨t, htR', hmem⟩ := hcov' a ha
          refine ⟨t, htR', ?_⟩
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp hmem
          dsimp only [Bj] at hu
          have hsub := signedBall_add_subset (zero_mem_ballOn B (49 ^ j))
            (neg_ballOn B (49 ^ j)) (zero_mem_ballOn D (49 ^ j - 1))
            (neg_ballOn D (49 ^ j - 1)) compressionRadius hu
          obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Finset.mem_add.mp hsub
          have hu₁' : u₁ ∈ ballOn B (49 ^ (j + 1)) := by
            have := ballOn_ballOn_subset B compressionRadius (49 ^ j) hu₁
            have hr : compressionRadius * 49 ^ j = 49 ^ (j + 1) := by rw [compressionRadius_val,
              ← pow_succ']
            rwa [hr] at this
          have hu₂' : u₂ ∈ ballOn D (49 * (49 ^ j - 1)) := by
            have := ballOn_ballOn_subset D compressionRadius (49 ^ j - 1) hu₂
            have hr : compressionRadius * (49 ^ j - 1) = 49 * (49 ^ j -
              1) := by rw [compressionRadius_val]
            rwa [hr] at this
          have hDP : u₂ + v ∈ ballOn (D ∪ P) (49 ^ (j + 1) - 1) := by
            have hballOn_mem : u₂ ∈ ballOn (D ∪ P) (49 * (49 ^ j - 1)) :=
              ballOn_mono Finset.subset_union_left le_rfl hu₂'
            have hballOn_mem' : v ∈ ballOn (D ∪ P) 4 :=
              ballOn_mono Finset.subset_union_right le_rfl hv
            have hsum := add_mem_ballOn hballOn_mem hballOn_mem'
            have hle : 49 * (49 ^ j - 1) + 4 ≤ 49 ^ (j + 1) - 1 := by
              have hp : 1 ≤ 49 ^ j := Nat.one_le_pow j 49 (by decide)
              rw [pow_succ']
              omega
            exact ballOn_mono Finset.Subset.rfl hle hsum
          have heq : a - t = u₁ + (u₂ + v) := by rw [← huv, ← hu_eq]; abel
          rw [heq]
          exact Finset.add_mem_add hu₁' hDP

/-- Unified compression dichotomy for an arbitrary symmetric ball `B`: after `j` steps of
relative compression, there exist `D, Rj` with `|D| ≤ 24 j √|R|`, `(2 * gain3)^j |Rj| ≤ (2 *
gain3 - 1)^j |R|`, and a nonempty sum-closed triple box inside `ballOn B (49 ^ j) + ballOn (D ∪
Rj) (49 ^ j)`. -/
theorem compress_closedBox_of_cover {A R B : Finset G}
    (hA : A.Nonempty) (hunif : Uniform A 3 2)
    (hcov : ∀ a ∈ A, ∃ t ∈ R, a - t ∈ B) (j : ℕ) :
    ∃ (D Rj : Finset G) (U : Fin 3 → Finset G) (x : Fin 3 → G),
      D.card ≤ 24 * j * Nat.sqrt R.card ∧
      (2 * gain3) ^ j * Rj.card ≤ (2 * gain3 - 1) ^ j * R.card ∧
      (∀ i, (U i).Nonempty) ∧ ClosedBox U ∧
      ∀ i, U i ⊆ {x i} + (ballOn B (49 ^ j) + ballOn (D ∪ Rj) (49 ^ j)) := by
  rcases compress_iter hA hunif hcov j with
    ⟨D, U, x, hD, hne, hclosed, hU⟩ | ⟨Rj, D, _, hD, hshrink, hcovj⟩
  · refine ⟨D, ∅, U, x, hD, by simp, hne, hclosed, fun i => (hU i).trans ?_⟩
    refine Finset.add_subset_add Finset.Subset.rfl (Finset.add_subset_add Finset.Subset.rfl ?_)
    exact ballOn_mono Finset.subset_union_left (Nat.sub_le _ 1)
  · refine ⟨D, Rj, fun _ => A, fun _ => 0, hD, hshrink, fun _ => hA,
      closedBox_of_uniform hunif, fun _ a ha => ?_⟩
    obtain ⟨t, htRj, hat⟩ := hcovj a ha
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp hat
    have ht1 : t ∈ ballOn (D ∪ Rj) 1 :=
      mem_ballOn_one (Finset.mem_union_right D htRj)
    have hv' : v ∈ ballOn (D ∪ Rj) (49 ^ j - 1) :=
      ballOn_mono Finset.subset_union_left le_rfl hv
    have htv : t + v ∈ ballOn (D ∪ Rj) (49 ^ j) := by
      have h := add_mem_ballOn ht1 hv'
      have hj_eq : 1 + (49 ^ j - 1) = 49 ^ j := by
        have hp : 1 ≤ 49 ^ j := Nat.one_le_pow j 49 (by decide)
        omega
      rwa [hj_eq] at h
    refine Finset.mem_add.mpr ⟨0, Finset.mem_singleton_self _, u + (t + v),
      Finset.add_mem_add hu htv, ?_⟩
    have : a - t = u + v := huv.symm
    calc 0 + (u + (t + v)) = t + (u + v) := by abel
      _ = t + (a - t) := by rw [this]
      _ = a := by abel

/-- Specialized form for a factored cover `A ⊆ W + R + ballOn E rE`: after `j` steps of
relative compression, there exist `D, Rj` and a nonempty sum-closed triple box inside `ballOn W
(49 ^ j) + ballOn E (49 ^ j * rE) + ballOn (D ∪ Rj) (49 ^ j)`. -/
theorem compress_closedBox_of_factored_cover {A W R E : Finset G} {rE : ℕ}
    (hA : A.Nonempty) (hunif : Uniform A 3 2)
    (hcov : ∀ a ∈ A, ∃ w ∈ W, ∃ t ∈ R, a - (w + t) ∈ ballOn E rE) (j : ℕ) :
    ∃ (D Rj : Finset G) (U : Fin 3 → Finset G) (x : Fin 3 → G),
      D.card ≤ 24 * j * Nat.sqrt R.card ∧
      (2 * gain3) ^ j * Rj.card ≤ (2 * gain3 - 1) ^ j * R.card ∧
      (∀ i, (U i).Nonempty) ∧ ClosedBox U ∧
      ∀ i, U i ⊆ {x i} +
        (ballOn W (49 ^ j) + ballOn E (49 ^ j * rE) +
          ballOn (D ∪ Rj) (49 ^ j)) := by
  let B := ballOn W 1 + ballOn E rE
  have hcovB : ∀ a ∈ A, ∃ t ∈ R, a - t ∈ B := by
    intro a ha
    obtain ⟨w, hw, t, ht, he⟩ := hcov a ha
    refine ⟨t, ht, ?_⟩
    have hident : a - t = w + (a - (w + t)) := by abel
    rw [hident]
    exact Finset.add_mem_add (mem_ballOn_one hw) he
  obtain ⟨D, Rj, U, x, hD, hshrink, hne, hclosed, hU⟩ :=
    compress_closedBox_of_cover hA hunif hcovB j
  refine ⟨D, Rj, U, x, hD, hshrink, hne, hclosed, fun i => (hU i).trans ?_⟩
  refine Finset.add_subset_add Finset.Subset.rfl (Finset.add_subset_add ?_ Finset.Subset.rfl)
  refine (signedBall_add_subset (zero_mem_ballOn W 1) (neg_ballOn W 1)
    (zero_mem_ballOn E rE) (neg_ballOn E rE) (49 ^ j)).trans ?_
  refine Finset.add_subset_add ?_ ?_
  · simpa [mul_one] using ballOn_ballOn_subset W (49 ^ j) 1
  · exact ballOn_ballOn_subset E (49 ^ j) rE

/-- Pascal domination contradiction for a compressed cover: given a nonempty sum-closed triple
box inside `{x i} + F` where `F = ballOn W (49 ^ j) + ballOn E (49 ^ j * rE) + ballOn (D ∪ Rj)
(49 ^ j)`, if `log |ballOn W (60 * 49 ^ j * s)| + log |ballOn E (60 * 49 ^ j * rE * s)| + log
|ballOn (D ∪ Rj) (60 * 49 ^ j * s)| < log P` AND the half-radius bound `2 * (log |ballOn W (20
* 49 ^ j * s)| + ...) < 20 * s * log (3 / 2)` hold (with `s ≥ 1`), we obtain a contradiction.
-/
theorem contradiction_of_compressed_box {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]
    {W E DR : Finset H} {U : Fin 3 → Finset H} {x : Fin 3 → H}
    {rW rE rDR k : ℕ} (hk : 1 ≤ k)
    (hne : ∀ i, (U i).Nonempty)
    (hclosed : ClosedBox U)
    (hsub : ∀ i, U i ⊆ {x i} + (ballOn W rW + ballOn E rE + ballOn DR rDR))
    (hdom : 2 * (Real.log ((ballOn W (k * rW)).card : ℝ) +
        Real.log ((ballOn E (k * rE)).card : ℝ) +
        Real.log ((ballOn DR (k * rDR)).card : ℝ)) <
      (k : ℝ) * Real.log (3 / 2 : ℝ))
    (hP : Real.log ((ballOn W (3 * k * rW)).card : ℝ) +
        Real.log ((ballOn E (3 * k * rE)).card : ℝ) +
        Real.log ((ballOn DR (3 * k * rDR)).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ)) :
    False := by
  let F := ballOn W rW + ballOn E rE + ballOn DR rDR
  have hnsmul_card : ∀ m : ℕ,
      (m • F).card ≤ (ballOn W (m * rW)).card *
        (ballOn E (m * rE)).card * (ballOn DR (m * rDR)).card := by
    intro m
    have hm_sub : m • F ⊆ ballOn W (m * rW) + ballOn E (m * rE) +
      ballOn DR (m * rDR) := by
      dsimp only [F]
      refine (nsmul_add_subset m _ _).trans ?_
      rw [nsmul_ballOn]
      refine Finset.add_subset_add ?_ Finset.Subset.rfl
      refine (nsmul_add_subset m _ _).trans ?_
      rw [nsmul_ballOn, nsmul_ballOn]
    calc (m • F).card
        ≤ (ballOn W (m * rW) + ballOn E (m * rE) + ballOn DR (m * rDR)).card :=
          Finset.card_le_card hm_sub
      _ ≤ (ballOn W (m * rW) + ballOn E (m * rE)).card *
          (ballOn DR (m * rDR)).card := Finset.card_add_le
      _ ≤ (ballOn W (m * rW)).card * (ballOn E (m * rE)).card *
          (ballOn DR (m * rDR)).card :=
          Nat.mul_le_mul_right _ Finset.card_add_le
  have hball_pos : ∀ (S : Finset H) (r : ℕ), 0 < ((ballOn S r).card : ℝ) := fun S r =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_ballOn S r⟩)
  have hF0 : (0 : H) ∈ F := by
    dsimp only [F]
    simpa using Finset.add_mem_add
      (Finset.add_mem_add (zero_mem_ballOn W rW) (zero_mem_ballOn E rE))
      (zero_mem_ballOn DR rDR)
  have hmF_pos : ∀ m : ℕ, 0 < ((m • F).card : ℝ) := fun m =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_multiple hF0 m⟩)
  have hlog_le : ∀ m : ℕ, Real.log ((m • F).card : ℝ) ≤
      Real.log ((ballOn W (m * rW)).card : ℝ) +
      Real.log ((ballOn E (m * rE)).card : ℝ) +
      Real.log ((ballOn DR (m * rDR)).card : ℝ) := by
    intro m
    have hc : ((m • F).card : ℝ) ≤ ((ballOn W (m * rW)).card : ℝ) *
        ((ballOn E (m * rE)).card : ℝ) * ((ballOn DR (m * rDR)).card : ℝ) := by
      exact_mod_cast hnsmul_card m
    refine (Real.log_le_log (hmF_pos m) hc).trans_eq ?_
    rw [Real.log_mul (mul_ne_zero (hball_pos W _).ne' (hball_pos E _).ne') (hball_pos DR _).ne',
      Real.log_mul (hball_pos W _).ne' (hball_pos E _).ne']
  have hdom_nat : (3 - 1) ^ k * (k • F).card ^ (3 - 1) < 3 ^ k := by
    have hlogk : 2 * Real.log ((k • F).card : ℝ) < (k : ℝ) * Real.log (3 / 2 : ℝ) :=
      (mul_le_mul_of_nonneg_left (hlog_le k) (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hdom
    have hreal : ((2 : ℝ) ^ k) * ((k • F).card : ℝ) ^ 2 < (3 : ℝ) ^ k := by
      have hm_sub : Real.log (((2 : ℝ) ^ k) * ((k • F).card : ℝ) ^ 2) <
        Real.log ((3 : ℝ) ^ k) := by
        rw [Real.log_mul (by positivity) (by have := hmF_pos k; positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]
        rw [Real.log_div (by norm_num) (by norm_num)] at hlogk
        push_cast
        linarith
      exact (Real.log_lt_log_iff (by have := hmF_pos k; positivity) (by positivity)).mp hm_sub
    exact_mod_cast hreal
  have hminFac : (Nat.card H).minFac ≤ ((3 * k) • F).card :=
    closedBox_minFac_le (by decide) F U x hne hsub hclosed hk hdom_nat
  have hminPos : (0 : ℝ) < ((Nat.card H).minFac : ℝ) :=
    Nat.cast_pos.mpr (Nat.minFac_pos _)
  have hlog_min : Real.log ((Nat.card H).minFac : ℝ) ≤ Real.log (((3 * k) • F).card : ℝ) :=
    Real.log_le_log hminPos (by exact_mod_cast hminFac)
  linarith [hlog_min, hlog_le (3 * k), hP]

end

end TripleSums
