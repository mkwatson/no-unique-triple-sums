/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Sampling
public import TripleSums.Probability

/-!
We construct a set that meets the prescribed fibres at two scales. (Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped BigOperators
open Finset Function

noncomputable section

/-! ### `Spread` and `common_sample` -/

section Sampling

variable {W α ι : Type*} [Fintype W] [Fintype α] [Fintype ι] {k : ℕ} [NeZero k]

/-- Uniform prescription-probability bound for multi-list second-moment capture. -/
def Spread (P : FinLaw W) (p : FinLaw α) (a : W → ι → α) (k : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Finset ι) (x : ι → α),
    P.mean (fun w => ∏ i ∈ T, p.hit (a w i) (x i)) ≤ C * (k : ℝ) ^ T.card

open scoped Classical in
omit [NeZero k] in
lemma spread_of_prob (P : FinLaw W) (p : FinLaw α) (a : W → ι → α) (C : ℝ)
    (prob : ∀ (T : Finset ι) (x : ι → α),
      (∑ w ∈ univ.filter (fun w => ∀ i ∈ T, a w i = x i), P.p w) ≤
        C * (k : ℝ) ^ T.card * ∏ i ∈ T, p.p (x i)) :
    Spread P p a k C := by
  intro T x
  have h (w : W) : (∏ i ∈ T, p.hit (a w i) (x i)) =
      if ∀ i ∈ T, a w i = x i then (∏ i ∈ T, p.p (x i))⁻¹ else 0 := by
    split
    · rename_i he
      rw [← prod_inv_distrib]
      exact prod_congr rfl fun i hi => by simp [FinLaw.hit, he i hi]
    · rename_i hn
      push Not at hn
      obtain ⟨i, hi, hne⟩ := hn
      exact prod_eq_zero hi (by simp [FinLaw.hit, hne])
  have hp : 0 < ∏ i ∈ T, p.p (x i) := prod_pos fun _ _ => p.positive _
  unfold FinLaw.mean
  simp_rw [h, mul_ite, mul_zero]
  rw [← sum_filter, ← sum_mul, ← div_eq_mul_inv, div_le_iff₀ hp]
  exact prob T x

open scoped Classical in
private def lists (ι : Type*) [Fintype ι] (k : ℕ) (p : FinLaw α) :
    FinLaw (ι → Fin k → α) where
  p z := ∏ i, (p.iid k).p (z i)
  positive _ := prod_pos fun _ _ => (p.iid k).positive _
  total := by
    rw [← Fintype.prod_sum (fun (_ : ι) (z : Fin k → α) => (p.iid k).p z)]
    simp only [FinLaw.total, prod_const_one]

private def density (P : FinLaw W) (p : FinLaw α) (a : W → ι →
    α) (z : ι → Fin k → α) : ℝ :=
  P.mean (fun w => ∏ i, p.score (z i) (a w i))

open scoped Classical in
private lemma density_average (P : FinLaw W) (p : FinLaw α) (a : W → ι → α) :
    (lists ι k p).mean (density P p a) = 1 := by
  unfold density
  rw [FinLaw.exchange]
  conv_rhs => rw [← P.const 1]
  apply P.eq
  intro w
  have e (i : ι) : (p.iid k).mean (fun x => p.score x (a w i)) = 1 := by
    simpa only [FinLaw.const, mul_one] using
      (p.plant_mean (a w i) (fun _ : Fin k → α => 1)).symm
  simp only [FinLaw.mean, lists, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (x : Fin k → α) => (p.iid k).p x * p.score x (a w i))]
  exact prod_eq_one fun i _ => e i

open scoped Classical in
private lemma score_pair (p : FinLaw α) (u v : ι → α) :
    (lists ι k p).mean (fun z => (∏ i, p.score (z i) (u i)) * ∏ i, p.score (z i) (v i)) ≤
      ∏ i, (1 + (k : ℝ)⁻¹ * p.hit (u i) (v i)) := by
  classical
  let f (i : ι) (x : Fin k → α) := p.score x (u i) * p.score x (v i)
  have he : (lists ι k p).mean (fun z => ∏ i, f i (z i)) =
      ∏ i, (p.iid k).mean (f i) := by
    simp only [FinLaw.mean, lists, ← prod_mul_distrib]
    exact (Fintype.prod_sum (fun i x => (p.iid k).p x * f i x)).symm
  simp_rw [← prod_mul_distrib]
  rw [he]
  apply prod_le_prod₀
  · exact fun i _ => (p.iid k).nonneg fun x =>
      mul_nonneg (p.score_nonneg x _) (p.score_nonneg x _)
  · intro i _
    have e := p.overlap (k := k) (u i) (v i)
    rw [p.plant_mean (u i) (fun x => p.score x (v i))] at e
    exact e

private lemma all_overlaps {P : FinLaw W} {p : FinLaw α} {a : W → ι → α} {C : ℝ}
    (h : Spread P p a k C) (x : ι → α) :
    P.mean (fun w => ∏ i, (1 + (k : ℝ)⁻¹ * p.hit (a w i) (x i))) ≤
      2 ^ Fintype.card ι * C := by
  classical
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let sc (w : W) (i : ι) := (k : ℝ)⁻¹ * p.hit (a w i) (x i)
  have expand (w) : (∏ i, (1 + (k : ℝ)⁻¹ * p.hit (a w i) (x i))) =
      ∑ T ∈ (univ : Finset ι).powerset, ∏ i ∈ T, sc w i := by
    simpa only [sc, prod_const_one, mul_one, add_comm] using
      (prod_add (sc w) (fun _ => 1) univ)
  unfold FinLaw.mean
  simp_rw [expand, mul_sum]
  rw [sum_comm]
  calc
    ∑ T ∈ (univ : Finset ι).powerset, ∑ w : W, P.p w * ∏ i ∈ T, sc w i
        ≤ ∑ _T ∈ (univ : Finset ι).powerset, C := by
      apply sum_le_sum
      intro T _
      simp only [sc, prod_mul_distrib, prod_const]
      change P.mean (fun w => ((k : ℝ)⁻¹) ^ T.card * ∏ i ∈ T, p.hit (a w i) (x i)) ≤ _
      rw [FinLaw.mul_left]
      apply (mul_le_mul_of_nonneg_left (h T x) (by positivity)).trans_eq
      rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
    _ = _ := by simp

open scoped Classical in
private lemma second_moment {P : FinLaw W} {p : FinLaw α} {a : W → ι → α} {C : ℝ}
    (h : Spread P p a k C) :
    (lists ι k p).mean (fun z => density P p a z ^ 2) ≤ 2 ^ Fintype.card ι * C := by
  unfold density
  have hsq (z : ι → Fin k → α) :
      P.mean (fun w => ∏ i, p.score (z i) (a w i)) ^ 2 =
        P.mean (fun u => P.mean (fun v =>
          (∏ i, p.score (z i) (a u i)) * (∏ i, p.score (z i) (a v i)))) := by
    rw [sq, ← FinLaw.mul_right]
    apply P.eq
    intro u
    rw [FinLaw.mul_left]
  simp_rw [hsq]
  rw [FinLaw.exchange]
  calc
    P.mean (fun u => (lists ι k p).mean (fun z => P.mean (fun v =>
        (∏ i, p.score (z i) (a u i)) * (∏ i, p.score (z i) (a v i)))))
        = P.mean (fun u => P.mean (fun v => (lists ι k p).mean (fun z =>
            (∏ i, p.score (z i) (a u i)) * (∏ i, p.score (z i) (a v i))))) := by
      apply P.eq; intro u; exact FinLaw.exchange ..
    _ ≤ P.mean (fun u => P.mean (fun v => ∏ i,
      (1 + (k : ℝ)⁻¹ * p.hit (a u i) (a v i)))) := by
      apply P.mono; intro u; apply P.mono; intro v; exact score_pair p (a u) (a v)
    _ ≤ P.mean (fun _ => (2 : ℝ) ^ Fintype.card ι * C) := by
      apply P.mono; intro u
      have hsym : ∀ v, (∏ i, (1 + (k : ℝ)⁻¹ * p.hit (a u i) (a v i))) =
          (∏ i, (1 + (k : ℝ)⁻¹ * p.hit (a v i) (a u i))) := by
        intro v
        refine prod_congr rfl fun i _ => ?_
        unfold FinLaw.hit
        by_cases he : a u i = a v i
        · simp [he]
        · simp [he, Ne.symm he]
      simp_rw [hsym]
      exact all_overlaps h (a u)
    _ = 2 ^ Fintype.card ι * C := P.const _

open scoped Classical in
private lemma density_zero (P : FinLaw W) (p : FinLaw α) (a : W → ι → α)
    (z : ι → Fin k → α) (hz : ¬ covered a z) : density P p a z = 0 := by
  unfold density
  rw [← P.const 0]
  apply P.eq
  intro w
  have h : ¬ ∀ j, a w j ∈ picked z := fun e => hz ⟨w, e⟩
  push Not at h
  obtain ⟨j, hj⟩ := h
  apply prod_eq_zero (mem_univ j)
  unfold FinLaw.score
  rw [← (FinLaw.uniform k).const 0]
  apply FinLaw.eq
  intro i
  have ne : z j i ≠ a w j := fun e => hj (mem_image.mpr ⟨(j, i), mem_univ _, e⟩)
  simp [FinLaw.hit, ne]

open scoped Classical in
/-- Common small sample capturing a positive fraction of a family of `Spread` laws. -/
theorem common_sample {γ : Type*} (S : Finset γ) (p : FinLaw α)
    (V : γ → Type*) [∀ i, Fintype (V i)] (P : ∀ i, FinLaw (V i))
    (a : ∀ i, V i → ι → α) {C : ℝ} (hC : 0 < C)
    (hs : ∀ i ∈ S, Spread (P i) p (a i) k C) :
    ∃ (U : Finset α) (T : Finset γ), U.card ≤ Fintype.card ι * k ∧ T ⊆ S ∧
      (S.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι * C * (T.card : ℝ) ∧
      ∀ i ∈ T, ∃ w, ∀ j, a i w j ∈ U := by
  classical
  let Q := lists ι k p
  let b : ℝ := (2 : ℝ) ^ Fintype.card ι * C
  have hb : 0 < b := by unfold b; positivity
  have hcap (i : γ) (hi : i ∈ S) :
      1 ≤ b * Q.mean (fun z => if covered (a i) z then (1 : ℝ) else 0) := by
    let f := density (k := k) (P i) p (a i)
    let g := fun z : ι → Fin k → α => if covered (a i) z then (1 : ℝ) else 0
    have le : Q.mean (fun z => 2 * b * f z) ≤ Q.mean (fun z => f z ^ 2 + b ^ 2 * g z) := by
      apply Q.mono
      intro z
      by_cases h : covered (a i) z
      · simp only [g, ite_eq_left h, mul_one]
        nlinarith [sq_nonneg (f z - b)]
      · simp [g, f, density_zero (P i) p (a i) z h, h]
    rw [FinLaw.mul_left, FinLaw.add, FinLaw.mul_left,
      show Q.mean f = 1 from density_average (P i) p (a i)] at le
    have hQ_le : Q.mean (fun z => f z ^ 2) ≤ b := second_moment (hs i hi)
    change 1 ≤ b * Q.mean g
    apply le_of_mul_le_mul_left _ hb
    nlinarith only [le, hQ_le]
  obtain ⟨z, hm⟩ := Q.simultaneous S (fun i u => b * if covered (a i) u then (1 : ℝ) else 0)
    (fun _ => 1) fun i hi => by
      rw [FinLaw.mul_left]
      exact hcap i hi
  let T := S.filter fun i => covered (a i) z
  refine ⟨picked z, T, card_image_le.trans (by simp), filter_subset _ _, ?_,
    fun i hi => (mem_filter.mp hi).2⟩
  simp only [← mul_sum, sum_const, nsmul_eq_mul, mul_one] at hm
  have hT : (∑ i ∈ S, if covered (a i) z then (1 : ℝ) else 0) = (T.card : ℝ) := by
    simp [T]
  rw [hT] at hm
  exact hm

end Sampling

/-! ### Optimal partition pivot (`Joint.pivot`) and heavy-fibre extraction -/

section Pivot

variable {I : Type} [Fintype I]

/-- Disjoint nonempty block collection. -/
def apart (A : Finset (Finset I)) : Prop :=
  (∀ S ∈ A, S.Nonempty) ∧ (A : Set (Finset I)).PairwiseDisjoint id

omit [Fintype I] in
private lemma apart.sub {A B : Finset (Finset I)} (h : apart A) (s : B ⊆ A) : apart B :=
  ⟨fun S hS => h.1 S (s hS), fun _ hi _ hj ne => h.2 (s hi) (s hj) ne⟩

open scoped Classical in
omit [Fintype I] in
private lemma apart.adjoin {A : Finset (Finset I)} (h : apart A) {S : Finset I} (hs : S.Nonempty)
    (d : ∀ T ∈ A, Disjoint S T) : apart (insert S A) ∧ S ∉ A := by
  have n : S ∉ A := fun t => hs.ne_empty (disjoint_self.mp (d S t))
  refine ⟨⟨fun T ht => ?_, ?_⟩, n⟩
  · rcases mem_insert.mp ht with rfl | e
    · exact hs
    · exact h.1 T e
  · rw [coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨h.2, fun T ht _ => d T ht⟩

open scoped Classical in
omit [Fintype I] in
private lemma apart.join {A B : Finset (Finset I)} (h : apart A) (g : apart B)
    (d : ∀ S ∈ B, ∀ T ∈ A, Disjoint S T) : apart (B ∪ A) ∧ Disjoint B A := by
  have dis : Disjoint B A := disjoint_left.mpr fun S s t =>
    (g.1 S s).ne_empty (disjoint_self.mp (d S s S t))
  refine ⟨⟨fun S hs => (mem_union.mp hs).elim (g.1 S) (h.1 S), ?_⟩, dis⟩
  intro S hs T ht ne
  rcases mem_union.mp hs with s | s <;> rcases mem_union.mp ht with t | t
  · exact g.2 s t ne
  · exact d S s T t
  · exact (d T t S s).symm
  · exact h.2 s t ne

open scoped Classical in
private def singletons (V : Finset I) : Finset (Finset I) :=
  V.image fun i => ({i} : Finset I)

omit [Fintype I] in
private lemma apart_singletons (V : Finset I) : apart (singletons V) := by
  classical
  constructor
  · intro S h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact singleton_nonempty _
  · intro S s T t ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp s
    obtain ⟨j, _, rfl⟩ := mem_image.mp t
    exact disjoint_singleton.mpr fun e => ne (by rw [e])

open scoped Classical in
private def Optimal (f : Finset I → ℝ) (A : Finset (Finset I)) : Prop :=
  apart A ∧ ∀ B, apart B → ∏ S ∈ B, f S ≤ ∏ S ∈ A, f S

omit [Fintype I] in
private lemma optimal_exists [Finite I] (f : Finset I → ℝ) : ∃ A, Optimal f A := by
  classical
  let := Fintype.ofFinite I
  let D := univ.filter (apart (I := I))
  have ne : D.Nonempty := ⟨_, mem_filter.mpr ⟨mem_univ _, apart_singletons univ⟩⟩
  obtain ⟨A, hA, top⟩ := D.exists_max_image (fun U => ∏ S ∈ U, f S) ne
  exact ⟨A, (mem_filter.mp hA).2, fun B hb => top B (mem_filter.mpr ⟨mem_univ _, hb⟩)⟩

open scoped Classical in
omit [Fintype I] in
private lemma optimal_compare {f : Finset I → ℝ} {A U B : Finset (Finset I)}
    (a : Optimal f A) (pos : ∀ S, S.Nonempty → 0 < f S)
    (s : U ⊆ A) (b : apart B) (d : ∀ S ∈ B, ∀ T ∈ A \ U, Disjoint S T) :
    ∏ S ∈ B, f S ≤ ∏ S ∈ U, f S := by
  have u := a.1.sub (sdiff_subset (s := A) (t := U))
  obtain ⟨e, v⟩ := u.join b d
  have l := a.2 _ e
  rw [prod_union v, ← prod_sdiff (f := f) s, mul_comm (∏ S ∈ A \ U, f S)] at l
  exact le_of_mul_le_mul_right l (prod_pos fun S h => pos S (u.1 S h))

open scoped Classical in
/-- Joint pivot lemma (`HFold.Joint.pivot`): a strict surplus of positive-weight coordinates
leaves a singleton `{i}` in an optimal partition `A`, yielding multiplicative upper bounds for
every union of blocks with `{i}`. -/
theorem pivot (σ : I → ℤ) {f : Finset I → ℝ} (more : 0 < ∑ i, σ i)
    (pos : ∀ S, S.Nonempty → 0 < f S) (one : ∀ i, 1 < f {i})
    (small : ∀ S : Finset I, 0 < ∑ i ∈ S, σ i → 2 ≤ S.card →
      f S < ∏ i ∈ S, f {i}) :
    ∃ i, 0 < σ i ∧ ∃ B : Finset (Finset I),
      insert i (B.biUnion id) = univ ∧ apart B ∧ i ∉ B.biUnion id ∧
      ∀ U ⊆ B, f (insert i (U.biUnion id)) ≤ f {i} * ∏ T ∈ U, f T := by
  classical
  obtain ⟨A, a⟩ := optimal_exists f
  have hcov : A.biUnion id = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra no
    have d (T) (t : T ∈ A) : Disjoint {i} T :=
      disjoint_singleton_left.mpr fun hi => no (mem_biUnion.mpr ⟨T, t, hi⟩)
    obtain ⟨b, n⟩ := a.1.adjoin (singleton_nonempty i) d
    have l := a.2 _ b
    rw [prod_insert n] at l
    exact (one i).not_ge (le_of_mul_le_mul_right (l.trans_eq (one_mul _).symm)
      (prod_pos fun S h => pos S (a.1.1 S h)))
  rw [← hcov, sum_biUnion a.1.2] at more
  have ex : ∃ S ∈ A, 0 < ∑ i ∈ S, σ i := by
    by_contra! n
    exact more.not_ge (sum_nonpos n)
  obtain ⟨S, s, h⟩ := ex
  have e : S.card = 1 := by
    have := card_pos.mpr (a.1.1 S s)
    by_contra n
    have hsp : ∏ i ∈ S, f {i} ≤ f S := by
      have l := optimal_compare a pos (singleton_subset_iff.mpr s) (apart_singletons S) (by
        intro U hu T ht
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
        obtain ⟨t, hn⟩ := mem_sdiff.mp ht
        have d : Disjoint S T := a.1.2 s t fun eq => hn (mem_singleton.mpr eq.symm)
        exact disjoint_singleton_left.mpr fun p => disjoint_left.mp d hi p)
      rwa [prod_singleton, singletons, prod_image (by intro i _ j _ eq; simpa using eq)] at l
    exact (small S h (by omega)).not_ge hsp
  obtain ⟨i, rfl⟩ := card_eq_one.mp e
  rw [sum_singleton] at h
  refine ⟨i, h, A.erase {i}, ?_, a.1.sub (erase_subset _ _), ?_, ?_⟩
  · have z := congrArg (fun V : Finset (Finset I) => V.biUnion id) (insert_erase s)
    change (insert {i} (A.erase {i})).biUnion id = A.biUnion id at z
    rw [biUnion_insert, hcov] at z
    simpa using z
  · intro hi
    obtain ⟨S, t, p⟩ := mem_biUnion.mp hi
    have d : Disjoint S {i} := a.1.2 (mem_erase.mp t).2 s (mem_erase.mp t).1
    exact disjoint_left.mp d p (mem_singleton_self _)
  · intro U u
    have hmer : f ((insert {i} U).biUnion id) ≤ ∏ T ∈ insert {i} U, f T := by
      have hb : apart {(insert {i} U).biUnion id} := by
        refine ⟨by simp, ?_⟩
        intro V hv T ht ne
        exact False.elim (ne ((mem_singleton.mp hv).trans (mem_singleton.mp ht).symm))
      have l := optimal_compare a pos (insert_subset s (u.trans (erase_subset _ _))) hb (by
        intro V hv T ht
        rw [mem_singleton.mp hv]
        apply disjoint_left.mpr
        intro j hj hmem
        obtain ⟨R, hR, hp⟩ := mem_biUnion.mp hj
        obtain ⟨hTA, hTn⟩ := mem_sdiff.mp ht
        have d : Disjoint R T :=
          a.1.2 (insert_subset s (u.trans (erase_subset _ _)) hR) hTA fun eq => hTn (eq ▸ hR)
        exact disjoint_left.mp d hp hmem)
      rwa [prod_singleton] at l
    rw [prod_insert (fun e => notMem_erase _ _ (u e)), biUnion_insert] at hmer
    simpa using hmer

open scoped Classical in
/-- Real-valued heavy-fibre extraction (`Cuts.heavy` for arbitrary real upper bound `H > 0`).
-/
lemma heavy_fibres {W α : Type*} [Fintype α] (S : Finset W) (f : W → α)
    {M D H : ℝ} (hM : 0 < M) (hD : 0 < D)
    (hsize : M ≤ D * (S.card : ℝ))
    (hlight : ∀ x : α, ((S.filter fun w =>
      f w = x).card : ℝ) * (Fintype.card α : ℝ) ≤ H * M) :
    ∃ X : Finset α, (Fintype.card α : ℝ) ≤ 2 * D * H * (X.card : ℝ) ∧
      ∀ x ∈ X, M ≤ 2 * D * (Fintype.card α : ℝ) * ((S.filter fun w =>
        f w = x).card : ℝ) := by
  let m : ℝ := (Fintype.card α : ℝ)
  let c (x : α) : ℝ := ((S.filter fun w => f w = x).card : ℝ)
  let X : Finset α := univ.filter fun x => M ≤ 2 * D * m * c x
  refine ⟨X, ?_, fun x hx => (mem_filter.mp hx).2⟩
  have hstep (x : α) : 2 * D * m * c x ≤ M + if x ∈ X then 2 * D * H * M else 0 := by
    split_ifs with hx
    · have hl : c x * m ≤ H * M := hlight x
      nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * D)]
    · have hlt : 2 * D * m * c x < M := lt_of_not_ge fun h =>
        hx (mem_filter.mpr ⟨mem_univ _, h⟩)
      linarith
  have hsum := sum_le_sum (s := (univ : Finset α)) fun x _ => hstep x
  have hfib : (∑ x : α, c x) = (S.card : ℝ) := by
    have hnat : (∑ x : α, (S.filter fun w => f w = x).card) = S.card :=
      (card_eq_sum_card_fiberwise (f := f) (fun _ _ => mem_univ _)).symm
    dsimp [c]
    exact_mod_cast hnat
  rw [← mul_sum, hfib, sum_add_distrib, ← sum_filter,
    show univ.filter (fun x : α => x ∈ X) = X by ext; simp,
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at hsum
  apply le_of_mul_le_mul_right _ hM
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hsize hm0]

end Pivot

/-! ### Two-scale imbalanced hitting -/

section TwoScale

variable {I W α : Type} [Fintype I] [Fintype W] [Fintype α]

open scoped Classical in
/-- Mask a tuple `L w : I → α` to a subset `S ⊆ I`. -/
def mask (L : W → I → α) (S : Finset I) (w : W) (i : I) : Option α :=
  if i ∈ S then some (L w i) else none

omit [Fintype I] [Fintype W] [Fintype α] in
lemma mask_eq {L : W → I → α} {S : Finset I} {w z : W} :
    mask L S w = mask L S z ↔ ∀ i ∈ S, L w i = L z i := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [mask, hi] using this
  · intro h
    funext i
    by_cases hi : i ∈ S <;> simp [mask, hi, h]

open scoped Classical in
/-- Empirical frequency of the `S`-projection of `w` inside `W`. -/
def freq (L : W → I → α) (w : W) (S : Finset I) : ℝ :=
  ((univ.filter fun z : W => mask L S z = mask L S w).card : ℝ) / (Fintype.card W : ℝ)

/-- Two-scale boosted frequency using base scale `q₁`. -/
def boost₁ (q₁ : ℕ) (L : W → I → α) (w : W) (S : Finset I) : ℝ :=
  freq L w S + if S.card = 1 then 1 / (q₁ : ℝ) ^ 2 else 0

open scoped Classical in
/-- Two-scale density test inequalities at scales `(q₁, q₂)`. -/
def TwoScaleTests (q₁ q₂ : ℕ) (L : W → I →
    α) (w : W) (i : I) (B : Finset (Finset I)) : Prop :=
  insert i (B.biUnion id) = univ ∧
  ∀ U ⊆ B, freq L w (insert i (U.biUnion id)) ≤
    (2 / (q₁ : ℝ) ^ 2) * (4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)) ^ U.card * ∏ S ∈ U,
      boost₁ q₁ L w S

/-- Core arithmetic inequalities for `q₁ = ⌊√(M / C₁)⌋` and `q₂ = ⌊√ρ *
  q₁⌋`. -/
theorem two_scale_pivot_bounds (a b : ℕ)
    (hmore : b < a) (hcard : 2 ≤ a + b)
    (M : ℕ) (C₁ ρ : ℝ) (hC₁ : 1 ≤ C₁) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hM : 4 * C₁ / ρ ≤ (M : ℝ)) :
    let q₁ : ℕ := Nat.floor (Real.sqrt ((M : ℝ) / C₁))
    let q₂ : ℕ := Nat.floor (Real.sqrt ρ * (q₁ : ℝ))
    1 ≤ q₂ ∧ q₂ ≤ q₁ ∧
    (4 : ℝ) * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (a + b - 1) / (ρ * (M : ℝ) ^ a) ≤ 4 ∧
    (4 : ℝ) * (q₁ : ℝ) ^ 2 * (C₁ / (M : ℝ) + 1 / (q₁ : ℝ) ^ 2) ≤ 8 := by
  intro q₁ q₂
  have hC₁pos : 0 < C₁ := by linarith
  have hMpos : 0 < (M : ℝ) := by
    have : 0 < 4 * C₁ / ρ := by positivity
    linarith
  have h4div : 4 / ρ ≤ (M : ℝ) / C₁ := by
    rw [div_le_div_iff₀ hρ0 hC₁pos]
    have := (div_le_iff₀ hρ0).mp hM
    linarith
  have hq₁_le : (q₁ : ℝ) ≤ Real.sqrt ((M : ℝ) / C₁) := Nat.floor_le (Real.sqrt_nonneg _)
  have hq₁_sq : (q₁ : ℝ) ^ 2 ≤ (M : ℝ) / C₁ := by
    calc
      (q₁ : ℝ) ^ 2 ≤ Real.sqrt ((M : ℝ) / C₁) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hq₁_le 2
      _ = (M : ℝ) / C₁ := Real.sq_sqrt (by positivity)
  have hq₁_sq_le_M : (q₁ : ℝ) ^ 2 ≤ (M : ℝ) := by
    have hdiv : (M : ℝ) / C₁ ≤ (M : ℝ) := div_le_self hMpos.le hC₁
    linarith
  have hq₁_gt : Real.sqrt ((M : ℝ) / C₁) - 1 < (q₁ : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.sqrt ((M : ℝ) / C₁))]
  have hsqrt_ge : 2 / Real.sqrt ρ ≤ Real.sqrt ((M : ℝ) / C₁) := by
    have hsqrtρ_eq : (2 / Real.sqrt ρ) ^ 2 = 4 / ρ := by
      rw [div_pow, Real.sq_sqrt hρ0.le]; norm_num
    rw [← Real.sqrt_sq (show 0 ≤ 2 / Real.sqrt ρ by positivity), hsqrtρ_eq]
    exact Real.sqrt_le_sqrt h4div
  have hsqrtρ_le : Real.sqrt ρ ≤ 1 := by
    calc
      Real.sqrt ρ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hρ1
      _ = 1 := Real.sqrt_one
  have hq₁_ge2 : (2 : ℝ) ≤ Real.sqrt ((M : ℝ) / C₁) := by
    have : 2 ≤ 2 / Real.sqrt ρ := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hρ0)]
      linarith
    linarith
  have hq₁_ge1 : 1 ≤ q₁ := by
    have : (1 : ℝ) < (q₁ : ℝ) := by linarith
    exact_mod_cast this.le
  have hprod_ge1 : 1 ≤ Real.sqrt ρ * (q₁ : ℝ) := by
    have hsqrtρ_lt : 2 - Real.sqrt ρ < Real.sqrt ρ * (q₁ : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hq₁_gt (Real.sqrt_pos.mpr hρ0)
      have hsqrtρ_eq' : Real.sqrt ρ * (2 / Real.sqrt ρ) = 2 := by
        field_simp [(Real.sqrt_pos.mpr hρ0).ne']
      have hconst_le : 2 ≤ Real.sqrt ρ * Real.sqrt ((M : ℝ) / C₁) := by
        rw [← hsqrtρ_eq']
        exact mul_le_mul_of_nonneg_left hsqrt_ge (Real.sqrt_nonneg _)
      linarith
    linarith
  have hq₂_ge1 : 1 ≤ q₂ := Nat.le_floor (by exact_mod_cast hprod_ge1)
  have hq₂_le_real : (q₂ : ℝ) ≤ Real.sqrt ρ * (q₁ : ℝ) :=
    Nat.floor_le (by positivity)
  have hq₂_le_q₁ : q₂ ≤ q₁ := by
    have : (q₂ : ℝ) ≤ (q₁ : ℝ) := by
      calc
        (q₂ : ℝ) ≤ Real.sqrt ρ * (q₁ : ℝ) := hq₂_le_real
        _ ≤ 1 * (q₁ : ℝ) := mul_le_mul_of_nonneg_right hsqrtρ_le (Nat.cast_nonneg _)
        _ = (q₁ : ℝ) := one_mul _
    exact_mod_cast this
  have hq₂_sq : (q₂ : ℝ) ^ 2 ≤ ρ * (q₁ : ℝ) ^ 2 := by
    calc
      (q₂ : ℝ) ^ 2 ≤ (Real.sqrt ρ * (q₁ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hq₂_le_real 2
      _ = ρ * (q₁ : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hρ0.le]
  have hq₂_sq_le_ρM : (q₂ : ℝ) ^ 2 ≤ ρ * (M : ℝ) :=
    hq₂_sq.trans (mul_le_mul_of_nonneg_left hq₁_sq_le_M hρ0.le)
  have hq₂_sq_le_M : (q₂ : ℝ) ^ 2 ≤ (M : ℝ) :=
    hq₂_sq_le_ρM.trans (by nlinarith)
  have ha2 : 2 ≤ a := by omega
  have hexp : a + b - 1 ≤ 2 * a - 2 := by omega
  have hq₂_ge1_real : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_ge1
  have hpow : (q₂ : ℝ) ^ (a + b - 1) ≤ (q₂ : ℝ) ^ (2 * a - 2) :=
    pow_le_pow_right₀ hq₂_ge1_real hexp
  have hpow2 : (q₂ : ℝ) ^ (2 * a - 2) = ((q₂ : ℝ) ^ 2) ^ (a - 1) := by
    rw [← pow_mul]
    congr 1
    omega
  have hbound3 : (4 : ℝ) * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (a + b -
    1) / (ρ * (M : ℝ) ^ a) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hq₂_le : ((q₂ : ℝ) ^ 2) ^ (a - 1) ≤ ρ * (M : ℝ) * (M : ℝ) ^ (a - 2) := by
      have ha1 : a - 1 = (a - 2) + 1 := by omega
      rw [ha1, pow_succ']
      exact mul_le_mul hq₂_sq_le_ρM (pow_le_pow_left₀ (by positivity) hq₂_sq_le_M (a - 2))
        (by positivity) (by positivity)
    have hMa : (M : ℝ) * (M : ℝ) * (M : ℝ) ^ (a - 2) = (M : ℝ) ^ a := by
      calc
        (M : ℝ) * (M : ℝ) * (M : ℝ) ^ (a - 2) = (M : ℝ) ^ 2 * (M : ℝ) ^ (a - 2) := by ring
        _ = (M : ℝ) ^ (2 + (a - 2)) := (pow_add _ _ _).symm
        _ = (M : ℝ) ^ a := by congr 1; omega
    calc
      (4 : ℝ) * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (a + b - 1)
          ≤ 4 * (M : ℝ) * ((q₂ : ℝ) ^ 2) ^ (a - 1) := by
        rw [← hpow2]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq₁_sq_le_M (by norm_num)) hpow
          (by positivity) (by positivity)
      _ ≤ 4 * (M : ℝ) * (ρ * (M : ℝ) * (M : ℝ) ^ (a - 2)) :=
        mul_le_mul_of_nonneg_left hq₂_le (by positivity)
      _ = 4 * (ρ * ((M : ℝ) * (M : ℝ) * (M : ℝ) ^ (a - 2))) := by ring
      _ = 4 * (ρ * (M : ℝ) ^ a) := by rw [hMa]
  have hbound4 : (4 : ℝ) * (q₁ : ℝ) ^ 2 * (C₁ / (M : ℝ) + 1 /
    (q₁ : ℝ) ^ 2) ≤ 8 := by
    have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (show 0 < q₁ by omega)
    have hmul : (q₁ : ℝ) ^ 2 * (C₁ / (M : ℝ)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hMpos]
      exact (le_div_iff₀ hC₁pos).mp hq₁_sq
    have hcancel : (q₁ : ℝ) ^ 2 * (1 / (q₁ : ℝ) ^ 2) = 1 := by field_simp
    linarith [mul_add (4 : ℝ) ((q₁ : ℝ) ^ 2 * (C₁ / (M : ℝ))) ((q₁ :
      ℝ) ^ 2 * (1 / (q₁ : ℝ) ^ 2))]
  exact ⟨hq₂_ge1, hq₂_le_q₁, hbound3, hbound4⟩

open scoped Classical in
/-- Ticket space for `L : W → I → α`. -/
abbrev words (L : W → I → α) (S : Finset I) : Finset (I → Option α) :=
  univ.image (mask L S)

/-- A coordinate set together with a word attained on that set. -/
abbrev Ticket (L : W → I → α) : Type :=
  Σ S : Finset I, ↥(words L S)

open scoped Classical in
/-- The ticket obtained by restricting row `w` to the coordinates in `S`. -/
def ticket (L : W → I → α) (w : W) (S : Finset I) : Ticket L :=
  ⟨S, ⟨mask L S w, mem_image_of_mem _ (mem_univ _)⟩⟩

open scoped Classical in
private def ticketWeight (q₁ : ℕ) (L : W → I → α) (t : Ticket L) : ℝ :=
  ((univ.filter fun w : W => mask L t.1 w = t.2.val).card : ℝ) / (Fintype.card W : ℝ) +
    if t.1.card = 1 then 1 / (q₁ : ℝ) ^ 2 else 0

omit [Fintype α] in
private lemma ticketWeight_eq (q₁ : ℕ) (L : W → I → α) (w : W) (S : Finset I) :
    ticketWeight q₁ L (ticket L w S) = boost₁ q₁ L w S := rfl

omit [Fintype α] in
private lemma ticketWeight_pos [Nonempty W] {q₁ : ℕ} (hq₁ : 0 < q₁) (L : W → I → α)
    (t : Ticket L) : 0 < ticketWeight q₁ L t := by
  classical
  obtain ⟨S, b⟩ := t
  obtain ⟨w, _, he⟩ := mem_image.mp b.prop
  have hcard : 0 < (univ.filter fun z : W => mask L S z = b.val).card :=
    card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have hW : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  unfold ticketWeight
  split_ifs <;> positivity

private lemma singleton_words_card (L : W → I → α) (S : Finset I) (hs : S.card = 1) :
    (words L S).card ≤ Fintype.card α := by
  classical
  obtain ⟨i, rfl⟩ := card_eq_one.mp hs
  let f (a : α) (j : I) : Option α := if j = i then some a else none
  have sub : words L {i} ⊆ univ.image f := by
    intro b h
    obtain ⟨w, _, rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨L w i, mem_univ _, ?_⟩
    funext j
    by_cases e : j = i <;> simp [f, mask, e]
  exact (card_le_card sub).trans (card_image_le.trans_eq card_univ)

/-- Reference distribution on tickets with total weight at most `(1 + K) * 2^|I|` whenever `|α|
≤ K * q₁^2`. -/
lemma ticket_reference [Nonempty W] (L : W → I → α) {q₁ : ℕ} (hq₁ : 0 < q₁)
    {K : ℝ} (hK : 0 ≤ K) (hsz : (Fintype.card α : ℝ) ≤ K * (q₁ : ℝ) ^ 2) :
    ∃ p : FinLaw (Ticket L),
      ∀ w S, boost₁ q₁ L w S ≤ (1 + K) * (Fintype.card (Finset I) :
        ℝ) * p.p (ticket L w S) := by
  classical
  let D : ℝ := ∑ t : Ticket L, ticketWeight q₁ L t
  have hne : Nonempty (Ticket L) := ⟨ticket L (Classical.arbitrary W) ∅⟩
  have hDpos : 0 < D := sum_pos (fun t _ => ticketWeight_pos hq₁ L t) univ_nonempty
  have hDle : D ≤ (1 + K) * (Fintype.card (Finset I) : ℝ) := by
    unfold D
    rw [Fintype.sum_sigma]
    calc
      ∑ S : Finset I, ∑ b : ↥(words L S), ticketWeight q₁ L ⟨S, b⟩
          ≤ ∑ _S : Finset I, (1 + K) := by
        apply sum_le_sum
        intro S _
        let X := words L S
        have hfib : (∑ b : X, (univ.filter fun w : W => mask L S w = b.val).card) =
            Fintype.card W := by
          apply (Finset.sum_attach X (fun b => (univ.filter fun w : W =>
            mask L S w = b).card)).trans
          exact (card_eq_sum_card_fiberwise (s := univ) (t := X) (f := mask L S)
            fun _ h => mem_image_of_mem _ h).symm.trans card_univ
        change ∑ b : X, (((univ.filter fun w : W => mask L S w = b.val).card : ℝ) /
            (Fintype.card W : ℝ) + if S.card = 1 then 1 / (q₁ : ℝ) ^ 2 else 0) ≤ 1 + K
        simp only [sum_add_distrib, ← Finset.sum_div, ← Nat.cast_sum, sum_const, card_univ,
          nsmul_eq_mul, Fintype.card_coe]
        have hW : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := W)
        rw [hfib, div_self hW]
        split_ifs with hleft
        · have hs : ((words L S).card : ℝ) ≤ K * (q₁ : ℝ) ^ 2 :=
            (Nat.cast_le.mpr (singleton_words_card L S hleft)).trans hsz
          have hq₁pos : (0 : ℝ) < (q₁ : ℝ) ^ 2 := by positivity
          have : ((X.card : ℝ) * (1 / (q₁ : ℝ) ^ 2)) ≤ K := by
            rw [mul_one_div, div_le_iff₀ hq₁pos]
            exact hs
          linarith
        · linarith
      _ = (1 + K) * (Fintype.card (Finset I) : ℝ) := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        ring
  let p : FinLaw (Ticket L) :=
    ⟨fun t => ticketWeight q₁ L t / D, fun t => div_pos (ticketWeight_pos hq₁ L t) hDpos, by
      rw [← Finset.sum_div]; exact div_self hDpos.ne'⟩
  refine ⟨p, fun w S => ?_⟩
  rw [← ticketWeight_eq]
  have hmul : ticketWeight q₁ L (ticket L w S) = D * p.p (ticket L w S) := by
    simp [p, mul_div_cancel₀ _ hDpos.ne']
  rw [hmul]
  exact mul_le_mul_of_nonneg_right hDle (p.positive _).le

omit [Fintype α] in
private lemma read_marks (L : W → I → α) (U : Finset (Ticket L)) :
    ∃ M : Finset α, M.card ≤ U.card * Fintype.card I ∧
      ∀ w S, ticket L w S ∈ U → ∀ i ∈ S, L w i ∈ M := by
  classical
  have pick (t : Ticket L) : ∃ w : W, mask L t.1 w = t.2.val := by
    obtain ⟨w, _, e⟩ := mem_image.mp t.2.prop
    exact ⟨w, e⟩
  choose a ha using pick
  refine ⟨U.biUnion fun t => univ.image (L (a t)), ?_, ?_⟩
  · apply card_biUnion_le.trans
    exact (sum_le_sum fun t _ => (card_image_le (s := univ) (f := L (a t))).trans_eq
      card_univ).trans_eq (by rw [sum_const, smul_eq_mul])
  · intro w S h i hi
    apply mem_biUnion.mpr
    exact ⟨_, h, mem_image.mpr ⟨i, mem_univ _, mask_eq.mp (ha (ticket L w S)) i hi⟩⟩

open scoped Classical in
/-- Generalized two-scale hitting theorem on an arbitrary finite label space `α`. Setting `K =
4 * C₁` gives the two-scale bound. Setting `K = 4 * M_pool / (c_h * m)` gives the pool-overhead
variant. -/
theorem general_two_scale_hit [Nonempty W] (L : W → I → α) (σ : I → ℤ)
    (more : 0 < ∑ i, σ i)
    {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    {K D_fib : ℝ} (hK : 0 < K) (hD_fib : 0 < D_fib)
    (hsz_α : (Fintype.card α : ℝ) ≤ K * (q₁ : ℝ) ^ 2)
    (hslice : ∀ (i : I), 0 < σ i → ∀ (w : W),
      freq L w {i} * (q₁ : ℝ) ^ 2 ≤ 1)
    (hsurplus : ∀ (w : W) (S : Finset I), 0 < ∑ i ∈ S, σ i → 2 ≤ S.card →
      (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (S.card - 1) * freq L w S ≤ 1)
    (hfib_ub : ∀ (i : I), 0 < σ i → ∀ (x : α),
      ((univ.filter fun w : W => L w i = x).card : ℝ) * (Fintype.card α : ℝ) ≤
        D_fib * (Fintype.card W : ℝ)) :
    let typesI := Fintype.card (Finset I)
    let choicesI := Fintype.card (I × Finset (Finset I))
    let k_samp := Nat.ceil ((1 + K) * (typesI : ℝ) * (4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)))
    ∃ i : I, 0 < σ i ∧ ∃ M Y : Finset α,
      M.card ≤ typesI * k_samp * Fintype.card I ∧
      (Fintype.card α : ℝ) ≤
        (2 * (choicesI : ℝ) * D_fib) *
          ((2 : ℝ) ^ typesI * (4 * (choicesI : ℝ) * K)) * (Y.card : ℝ) ∧
      ∀ x ∈ Y, ∃ w : W, L w i = x ∧ ∀ j : I, j ≠ i → L w j ∈ M := by
  intro typesI choicesI k_samp
  have hq₁r : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq₂r : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  -- Apply `pivot` to each `w : W`.
  have htests (w : W) : ∃ i, 0 < σ i ∧ ∃ B : Finset (Finset I),
    TwoScaleTests q₁ q₂ L w i B := by
    let f (S : Finset I) : ℝ := 4 * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (S.card -
      1) * boost₁ q₁ L w S
    have hpos (S : Finset I) (_ : S.Nonempty) : 0 < f S := by
      have hcard_pos : 0 < (univ.filter fun z : W => mask L S z = mask L S w).card :=
        card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      have hfp : 0 < freq L w S := div_pos (Nat.cast_pos.mpr hcard_pos) hWpos
      unfold f boost₁
      split_ifs <;> positivity
    have hlb (j : I) : 4 ≤ f {j} := by
      have hcard_pos : 0 < (univ.filter fun z : W => mask L {j} z = mask L {j} w).card :=
        card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      have hfp : 0 < freq L w {j} := div_pos (Nat.cast_pos.mpr hcard_pos) hWpos
      dsimp [f, boost₁]
      rw [card_singleton]
      simp only [Nat.sub_self, pow_zero, mul_one]
      have hcancel : 4 * (q₁ : ℝ) ^ 2 * (1 / (q₁ : ℝ) ^ 2) = 4 := by field_simp
      rw [mul_add, hcancel]
      linarith [mul_pos (show (0 : ℝ) < 4 * (q₁ : ℝ) ^ 2 by positivity) hfp]
    have hsmall (S : Finset I) (hs : 0 < ∑ j ∈ S, σ j) (hc : 2 ≤ S.card) :
        f S < ∏ j ∈ S, f {j} := by
      have hle4 : f S ≤ 4 := by
        dsimp [f, boost₁]
        rw [ite_eq_right (by omega : S.card ≠ 1), add_zero]
        have := hsurplus w S hs hc
        nlinarith
      apply lt_of_le_of_lt hle4
      apply lt_of_lt_of_le _ (Finset.prod_le_prod₀ (s := S) (f := fun _ => (4 : ℝ))
        (by intros; norm_num) (fun j _ => hlb j))
      rw [prod_const]
      exact lt_of_lt_of_le (by norm_num : (4 : ℝ) < 4 ^ 2) (pow_le_pow_right₀ (by norm_num) hc)
    obtain ⟨i, hi, B, hcov, hapart, hnotmem, hmerge⟩ :=
      pivot σ more hpos (fun j => lt_of_lt_of_le (by norm_num) (hlb j)) hsmall
    refine ⟨i, hi, B, hcov, fun U hU => ?_⟩
    have hz : i ∉ U.biUnion id := fun t => hnotmem (biUnion_subset_biUnion_of_subset_left id hU t)
    have hjoint := hmerge U hU
    let D := insert i (U.biUnion id)
    have hub : f {i} ≤ 8 := by
      have hs := hslice i hi w
      dsimp [f, boost₁]
      rw [card_singleton]
      simp only [Nat.sub_self, pow_zero, mul_one]
      have hcancel : 4 * (q₁ : ℝ) ^ 2 * (1 / (q₁ : ℝ) ^ 2) = 4 := by field_simp
      rw [mul_add, hcancel]
      linarith
    have hfact : ∏ S ∈ U, f S =
        (4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)) ^ U.card * (q₂ : ℝ) ^ (U.biUnion id).card *
          ∏ S ∈ U, boost₁ q₁ L w S := by
      have hS (S : Finset I) (hSU : S ∈ U) :
          f S = (4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)) * (q₂ : ℝ) ^ S.card *
            boost₁ q₁ L w S := by
        have hSne : 1 ≤ S.card := card_pos.mpr (hapart.1 S (hU hSU))
        have hpow : (q₂ : ℝ) ^ S.card = (q₂ : ℝ) * (q₂ : ℝ) ^ (S.card - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hSne, pow_succ']
        dsimp [f]
        rw [hpow]
        field_simp [hq₂r.ne']
      rw [prod_congr rfl hS, prod_mul_distrib, prod_mul_distrib, prod_const,
        Finset.prod_pow_eq_pow_sum, card_biUnion (hapart.sub hU).2]
      rfl
    have hfpos : 0 < ∏ S ∈ U, f S := prod_pos fun S hS => hpos S (hapart.1 S (hU hS))
    have htop := hjoint.trans (mul_le_mul_of_nonneg_right hub hfpos.le)
    rw [hfact] at htop
    have hlo : 4 * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (D.card - 1) * freq L w D ≤ f D :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by split_ifs <;> positivity))
        (by positivity)
    have hcomb := hlo.trans htop
    have hDcard : D.card - 1 = (U.biUnion id).card := by
      dsimp [D]
      rw [card_insert_of_notMem hz]
      omega
    rw [hDcard] at hcomb
    have hpos_fac : 0 < 4 * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (U.biUnion id).card := by positivity
    apply le_of_mul_le_mul_left _ hpos_fac
    calc
      4 * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (U.biUnion id).card * freq L w D
          ≤ 8 * ((4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)) ^ U.card * (q₂ :
            ℝ) ^ (U.biUnion id).card *
              ∏ S ∈ U, boost₁ q₁ L w S) := hcomb
      _ = 4 * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (U.biUnion id).card *
            (2 / (q₁ : ℝ) ^ 2 * (4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)) ^ U.card *
              ∏ S ∈ U, boost₁ q₁ L w S) := by
        field_simp [hq₁r.ne']
        ring
  -- Pigeonhole over `(i, B)`.
  obtain ⟨i₀, _, _⟩ := htests (Classical.arbitrary W)
  have : Nonempty I := ⟨i₀⟩
  let bucket (a : I × Finset (Finset I)) : Finset W :=
    univ.filter fun w => 0 < σ a.1 ∧ TwoScaleTests q₁ q₂ L w a.1 a.2
  have hcover : (univ : Finset W) ⊆ univ.biUnion bucket := by
    intro w _
    obtain ⟨j, hj, B, hB⟩ := htests w
    exact mem_biUnion.mpr ⟨(j, B), mem_univ _, mem_filter.mpr ⟨mem_univ _, hj, hB⟩⟩
  obtain ⟨ab, _, hmax⟩ := exists_max_image (univ : Finset (I × Finset (Finset I)))
    (fun a => (bucket a).card) univ_nonempty
  have hcard_le := (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum hmax))
  rw [card_univ, sum_const, smul_eq_mul, card_univ] at hcard_le
  let i := ab.1
  let B := ab.2
  let S := bucket ab
  have hSne : S.Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hcard_le))
  obtain ⟨w₀, hw₀⟩ := hSne
  have hi : 0 < σ i := (mem_filter.mp hw₀).2.1
  have hvalid : ∀ w ∈ S, TwoScaleTests q₁ q₂ L w i B := fun w hw => (mem_filter.mp hw).2.2
  -- Extract heavy `i`-fibres `X ⊆ α`.
  have hchoices_pos : (0 : ℝ) < (choicesI : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := I × Finset (Finset I))
  have hSsize : (Fintype.card W : ℝ) ≤ (choicesI : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hcard_le
  have hSlight (x : α) :
      ((S.filter fun w => L w i = x).card : ℝ) * (Fintype.card α : ℝ) ≤
        D_fib * (Fintype.card W : ℝ) := by
    have hsub : S.filter (fun w => L w i = x) ⊆ univ.filter (fun w => L w i = x) :=
      filter_subset_filter _ (subset_univ _)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
      (Nat.cast_nonneg _)).trans (hfib_ub i hi x)
  obtain ⟨X, hXcard, hXfib⟩ :=
    heavy_fibres S (fun w => L w i) hWpos hchoices_pos hSsize hSlight
  -- Reference ticket law and `Spread` on each heavy fibre `F x`.
  obtain ⟨p, href⟩ := ticket_reference L hq₁ hK.le hsz_α
  have htypes_pos : (0 : ℝ) < (typesI : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Finset I)
  have hk_pos : 0 < k_samp := by
    apply Nat.ceil_pos.mpr
    positivity
  have : NeZero k_samp := ⟨hk_pos.ne'⟩
  have hk_ge : (1 + K) * (typesI : ℝ) * (4 * (q₁ : ℝ) ^ 2 / (q₂ :
    ℝ)) ≤ (k_samp : ℝ) :=
    Nat.le_ceil _
  let F (x : α) : Finset W := S.filter fun w => L w i = x
  let V (x : X) : Type := ↥(F x.val)
  have instV (x : X) : Nonempty (V x) := by
    have hpos : 0 < (F x.val).card := by
      by_contra hzero
      have he : (F x.val).card = 0 := by omega
      have hx := hXfib x.val x.prop
      simp only [F, he, Nat.cast_zero, mul_zero] at hx
      linarith
    exact Nonempty.to_subtype (card_pos.mp hpos)
  let obs (x : X) (w : V x) (T : B) : Ticket L := ticket L w.val T.val
  have hspread (x : X) :
      Spread (FinLaw.flat (V x)) p (obs x) k_samp (4 * (choicesI : ℝ) * K) := by
    apply spread_of_prob
    intro T b
    let E := (univ : Finset (V x)).filter fun w => ∀ R ∈ T, obs x w R = b R
    simp only [FinLaw.flat, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    have hVcard : (Fintype.card (V x) : ℝ) = ((F x.val).card : ℝ) := by
      dsimp only [V]
      exact_mod_cast Fintype.card_coe (F x.val)
    rw [hVcard]
    suffices hmain : (E.card : ℝ) / ((F x.val).card : ℝ) ≤
        (4 * (choicesI : ℝ) * K) * (k_samp : ℝ) ^ T.card * ∏ R ∈ T, p.p (b R) by
      refine le_trans (le_of_eq ?_) hmain
      congr 1
      exact_mod_cast congrArg Finset.card (by ext w; simp [E] : _ = E)
    rcases E.eq_empty_or_nonempty with hE | ⟨w, hw⟩
    · rw [hE, card_empty, Nat.cast_zero, zero_div]
      have : 0 ≤ ∏ R ∈ T, p.p (b R) := prod_nonneg fun R _ => (p.positive _).le
      positivity
    · let U : Finset (Finset I) := T.image Subtype.val
      let Dset : Finset I := insert i (U.biUnion id)
      have hsub : E.image Subtype.val ⊆ univ.filter (fun z : W =>
        mask L Dset z = mask L Dset w.val) := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
        refine mem_filter.mpr ⟨mem_univ _, mask_eq.mpr fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl | hj
        · exact (mem_filter.mp z.prop).2.trans (mem_filter.mp w.prop).2.symm
        · obtain ⟨R, hR, hjR⟩ := mem_biUnion.mp hj
          obtain ⟨R', hR'T, rfl⟩ := mem_image.mp hR
          have heq := ((mem_filter.mp hz).2 R' hR'T).trans ((mem_filter.mp hw).2 R' hR'T).symm
          exact mask_eq.mp (congrArg (fun t : Ticket L => t.2.val) heq) j hjR
      have hEcard : (E.card : ℝ) ≤
          ((univ.filter fun z : W => mask L Dset z = mask L Dset w.val).card : ℝ) := by
        have := card_le_card hsub
        rw [card_image_of_injective _ Subtype.val_injective] at this
        exact_mod_cast this
      have hFpos : (0 : ℝ) < ((F x.val).card : ℝ) := by
        exact_mod_cast card_pos.mpr ⟨w.val, w.prop⟩
      have hfib_x : (Fintype.card W : ℝ) ≤ 2 * (choicesI : ℝ) * K *
        (q₁ : ℝ) ^ 2 * ((F x.val).card : ℝ) := by
        have hXfibSpec := hXfib x.val x.prop
        have hright : 2 * (choicesI : ℝ) * (Fintype.card α : ℝ) * ((F x.val).card : ℝ) ≤
            2 * (choicesI : ℝ) * (K * (q₁ : ℝ) ^ 2) * ((F x.val).card : ℝ) := by
          gcongr
        linarith
      have hbound : (E.card : ℝ) / ((F x.val).card : ℝ) ≤
          freq L w.val Dset * (2 * (choicesI : ℝ) * K * (q₁ : ℝ) ^ 2) := by
        unfold freq
        rw [div_le_iff₀ hFpos]
        calc
          (E.card : ℝ)
              ≤ ((univ.filter fun z : W =>
                mask L Dset z = mask L Dset w.val).card : ℝ) := hEcard
          _ = (((univ.filter fun z : W => mask L Dset z = mask L Dset w.val).card : ℝ) /
                (Fintype.card W : ℝ)) * (Fintype.card W : ℝ) := by field_simp [hWpos.ne']
          _ ≤ (((univ.filter fun z : W => mask L Dset z = mask L Dset w.val).card : ℝ) /
                (Fintype.card W : ℝ)) * (2 * (choicesI : ℝ) * K *
                  (q₁ : ℝ) ^ 2 * ((F x.val).card : ℝ)) := by
            gcongr
          _ = _ := by ring
      have hUsub : U ⊆ B := by
        intro R hR
        obtain ⟨R', _, rfl⟩ := mem_image.mp hR
        exact R'.prop
      have htest := (hvalid w.val (mem_filter.mp w.prop).1).2 U hUsub
      have hUcard : U.card = T.card := card_image_of_injective _ Subtype.val_injective
      rw [hUcard] at htest
      have hprod : ∏ R ∈ U, boost₁ q₁ L w.val R ≤
          ((1 + K) * (typesI : ℝ)) ^ T.card * ∏ R ∈ T, p.p (b R) := by
        unfold U
        rw [prod_image Subtype.val_injective.injOn, ← prod_const, ← prod_mul_distrib]
        apply Finset.prod_le_prod₀
        · intro R _
          rw [← ticketWeight_eq]; exact (ticketWeight_pos hq₁ L _).le
        · intro R hRT
          rw [← (mem_filter.mp hw).2 R hRT]
          exact href w.val R.val
      have hpow_le :
          (4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)) ^ T.card * ((1 + K) * (typesI : ℝ)) ^ T.card ≤
            (k_samp : ℝ) ^ T.card := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) T.card
      have hcancel_q1 : (2 / (q₁ : ℝ) ^ 2) * (2 * (choicesI : ℝ) * K * (q₁ : ℝ) ^ 2) =
          4 * (choicesI : ℝ) * K := by
        have hne : (q₁ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hq₁r.ne'
        rw [div_mul_eq_mul_div, show 2 * (2 * (choicesI : ℝ) * K * (q₁ : ℝ) ^ 2) =
          (4 * (choicesI : ℝ) * K) * (q₁ : ℝ) ^ 2 by ring, mul_div_cancel_right₀ _ hne]
      calc
        (E.card : ℝ) / ((F x.val).card : ℝ)
            ≤ freq L w.val Dset * (2 * (choicesI : ℝ) * K * (q₁ : ℝ) ^ 2) := hbound
        _ ≤ ((2 / (q₁ : ℝ) ^ 2) * (4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)) ^ T.card *
              (((1 + K) * (typesI : ℝ)) ^ T.card * ∏ R ∈ T, p.p (b R))) *
              (2 * (choicesI : ℝ) * K * (q₁ : ℝ) ^ 2) := by
          have hmul := htest.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
          exact mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = ((2 / (q₁ : ℝ) ^ 2) * (2 * (choicesI : ℝ) * K * (q₁ : ℝ) ^ 2)) *
              ((4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)) ^ T.card * ((1 + K) *
                (typesI : ℝ)) ^ T.card) *
              ∏ R ∈ T, p.p (b R) := by ring
        _ = (4 * (choicesI : ℝ) * K) *
              ((4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)) ^ T.card * ((1 + K) *
                (typesI : ℝ)) ^ T.card) *
              ∏ R ∈ T, p.p (b R) := by rw [hcancel_q1]
        _ ≤ (4 * (choicesI : ℝ) * K) * (k_samp : ℝ) ^ T.card * ∏ R ∈ T, p.p (b R) := by
          have hpp : 0 ≤ ∏ R ∈ T, p.p (b R) := prod_nonneg fun R _ => (p.positive _).le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hpp
  -- Common sample across all heavy fibres `X`.
  obtain ⟨U_tick, Y_sub, hUcard, _, hYcard, hYhit⟩ :=
    common_sample (univ : Finset X) p V (fun x => FinLaw.flat (V x)) obs
      (by positivity : 0 < 4 * (choicesI : ℝ) * K)
      fun x _ => hspread x
  obtain ⟨M_set, hMcard, hMread⟩ := read_marks L U_tick
  have hBcard : Fintype.card B ≤ typesI := by
    rw [Fintype.card_coe]; exact card_le_univ _
  refine ⟨i, hi, M_set, Y_sub.image Subtype.val, ?_, ?_, ?_⟩
  · exact hMcard.trans (Nat.mul_le_mul_right _ (hUcard.trans (Nat.mul_le_mul_right _ hBcard)))
  · rw [card_univ, Fintype.card_coe] at hYcard
    rw [card_image_of_injective _ Subtype.val_injective]
    have hpow2 : (2 : ℝ) ^ Fintype.card B ≤ (2 : ℝ) ^ typesI :=
      pow_le_pow_right₀ (by norm_num) hBcard
    have hYcard' : (X.card : ℝ) ≤
        ((2 : ℝ) ^ typesI * (4 * (choicesI : ℝ) * K)) * (Y_sub.card : ℝ) :=
      hYcard.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow2 (by positivity)) (Nat.cast_nonneg _))
    calc
      (Fintype.card α : ℝ)
          ≤ 2 * (choicesI : ℝ) * D_fib * (X.card : ℝ) := hXcard
      _ ≤ 2 * (choicesI : ℝ) * D_fib *
            (((2 : ℝ) ^ typesI * (4 * (choicesI : ℝ) * K)) * (Y_sub.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hYcard' (by positivity)
      _ = (2 * (choicesI : ℝ) * D_fib) *
            ((2 : ℝ) ^ typesI * (4 * (choicesI : ℝ) * K)) * (Y_sub.card : ℝ) := by ring
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw⟩ := hYhit y hy
    refine ⟨w.val, (mem_filter.mp w.prop).2, fun j hj => ?_⟩
    have hc := (hvalid w.val (mem_filter.mp w.prop).1).1
    have hj_mem : j ∈ insert i (B.biUnion id) := hc.symm ▸ mem_univ j
    obtain ⟨T, hTB, hjT⟩ := mem_biUnion.mp ((mem_insert.mp hj_mem).resolve_left hj)
    exact hMread w.val T (hw ⟨T, hTB⟩) j hjT

open scoped Classical in
/-- Two-scale imbalanced hitting. Given `0 ≤ l < h'`, a finite set `U` of size `M`, a dense
subset `W ⊆ (Fin h' → U)` of size `|W| ≥ ρ *
  M ^ h'` with uniform single-coordinate slice bound
`≤ C₁ * ρ * M ^ (h' - 1)`, and arbitrary auxiliary labels `aux : W → Fin l →
  U`, there exist an
input coordinate `i : Fin h'`, a mark set `M_hit ⊆ U` of size `O_{h', l,
  C₁}(√(M / ρ))`, and a
covered subset `Y ⊆ U` of size `Ω_{h', l, C₁}(M)` (independent of `ρ`). -/
theorem two_scale_hit {U : Type} [Fintype U] {h' l : ℕ} (hl : l < h')
    (W : Finset (Fin h' → U)) (aux : (Fin h' → U) → Fin l → U)
    {ρ C₁ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hC₁ : 1 ≤ C₁)
    (hW_dense : ρ * (Fintype.card U : ℝ) ^ h' ≤ (W.card : ℝ))
    (hW_slice : ∀ (a : Fin h') (x : U),
      ((W.filter fun w => w a = x).card : ℝ) ≤ C₁ * ρ * (Fintype.card U : ℝ) ^ (h' - 1)) :
    let I := Fin h' ⊕ Fin l
    let typesI := Fintype.card (Finset I)
    let choicesI := Fintype.card (I × Finset (Finset I))
    ∃ i : Fin h', ∃ M_hit Y : Finset U,
      (M_hit.card : ℝ) ≤
        max (2 * Real.sqrt (C₁ * (Fintype.card U : ℝ) / ρ))
          ((typesI : ℝ) * (Fintype.card I : ℝ) *
            ((1 + 4 * C₁) * (typesI : ℝ) * (16 * Real.sqrt ((Fintype.card U :
              ℝ) / (C₁ * ρ))) + 1)) ∧
      (Fintype.card U : ℝ) ≤
        max C₁ ((2 * (choicesI : ℝ) * C₁) *
          ((2 : ℝ) ^ typesI * (16 * (choicesI : ℝ) * C₁))) * (Y.card : ℝ) ∧
      ∀ x ∈ Y, ∃ w ∈ W, w i = x ∧ (∀ a : Fin h', a ≠ i → w a ∈ M_hit) ∧
        (∀ b : Fin l, aux w b ∈ M_hit) := by
  intro I typesI choicesI
  have hh' : 0 < h' := by omega
  have hC₁pos : 0 < C₁ := by linarith
  by_cases hM0 : Fintype.card U = 0
  · refine ⟨⟨0, hh'⟩, ∅, ∅, ?_, ?_, by simp⟩
    · simp only [card_empty, Nat.cast_zero, le_max_iff]
      left; positivity
    · simp [hM0]
  have hMpos_nat : 0 < Fintype.card U := Nat.pos_of_ne_zero hM0
  have hMpos : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hMpos_nat
  have hWne : W.Nonempty := by
    apply card_pos.mp
    have : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (by positivity) hW_dense
    exact_mod_cast this
  -- Case 1: small regime `M < 4 * C₁ / ρ` (mark all of `U`).
  by_cases hsmall : (Fintype.card U : ℝ) < 4 * C₁ / ρ
  · let i0 : Fin h' := ⟨0, hh'⟩
    let Y : Finset U := W.image fun w => w i0
    refine ⟨i0, univ, Y, ?_, ?_, ?_⟩
    · refine le_trans ?_ (le_max_left _ _)
      rw [card_univ]
      have hsq : ((Fintype.card U : ℝ)) ^ 2 ≤ (2 * Real.sqrt (C₁ *
        (Fintype.card U : ℝ) / ρ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq]
        have hleft : (Fintype.card U : ℝ) * (Fintype.card U : ℝ) ≤
            (4 * C₁ / ρ) * (Fintype.card U : ℝ) :=
          mul_le_mul_of_nonneg_right hsmall.le hMpos.le
        have hright : (4 * C₁ / ρ) * (Fintype.card U : ℝ) =
            2 ^ 2 * (C₁ * (Fintype.card U : ℝ) / ρ) := by ring
        linarith
      nlinarith [Real.sqrt_nonneg (C₁ * (Fintype.card U : ℝ) / ρ)]
    · have hYcover : (W.card : ℝ) ≤ (Y.card : ℝ) * (C₁ * ρ *
        (Fintype.card U : ℝ) ^ (h' - 1)) := by
        have hfib : W.card = ∑ x ∈ Y, (W.filter fun w => w i0 = x).card :=
          card_eq_sum_card_fiberwise fun w hw => mem_image_of_mem _ hw
        calc
          (W.card : ℝ) = ∑ x ∈ Y, ((W.filter fun w =>
            w i0 = x).card : ℝ) := by exact_mod_cast hfib
          _ ≤ ∑ _x ∈ Y, (C₁ * ρ * (Fintype.card U : ℝ) ^ (h' - 1)) :=
            sum_le_sum fun x _ => hW_slice i0 x
          _ = (Y.card : ℝ) * (C₁ * ρ * (Fintype.card U : ℝ) ^ (h' - 1)) := by
            simp [nsmul_eq_mul]
      have hMle : (Fintype.card U : ℝ) ≤ C₁ * (Y.card : ℝ) := by
        have hfac_pos : 0 < ρ * (Fintype.card U : ℝ) ^ (h' - 1) := by positivity
        apply le_of_mul_le_mul_right _ hfac_pos
        have hpow : (Fintype.card U : ℝ) * (Fintype.card U : ℝ) ^ (h' - 1) =
            (Fintype.card U : ℝ) ^ h' := by
          conv_rhs => rw [← Nat.sub_add_cancel hh', pow_succ']
        calc
          (Fintype.card U : ℝ) * (ρ * (Fintype.card U : ℝ) ^ (h' - 1))
              = ρ * (Fintype.card U : ℝ) ^ h' := by rw [← hpow]; ring
          _ ≤ (W.card : ℝ) := hW_dense
          _ ≤ (Y.card : ℝ) * (C₁ * ρ * (Fintype.card U : ℝ) ^ (h' - 1)) := hYcover
          _ = C₁ * (Y.card : ℝ) * (ρ * (Fintype.card U : ℝ) ^ (h' - 1)) := by ring
      exact hMle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    · intro x hx
      obtain ⟨w, hwW, rfl⟩ := mem_image.mp hx
      exact ⟨w, hwW, rfl, fun _ _ => mem_univ _, fun _ => mem_univ _⟩
  -- Case 2: main two-scale regime `4 * C₁ / ρ ≤ M`.
  push Not at hsmall
  let q₁ : ℕ := Nat.floor (Real.sqrt ((Fintype.card U : ℝ) / C₁))
  let q₂ : ℕ := Nat.floor (Real.sqrt ρ * (q₁ : ℝ))
  -- Derive `1 ≤ q₂ ≤ q₁` directly for all `h' ≥ 1`.
  have hq₁_le : (q₁ : ℝ) ≤ Real.sqrt ((Fintype.card U : ℝ) / C₁) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hq₁_sq : (q₁ : ℝ) ^ 2 ≤ (Fintype.card U : ℝ) / C₁ := by
    calc
      (q₁ : ℝ) ^ 2 ≤ Real.sqrt ((Fintype.card U : ℝ) / C₁) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hq₁_le 2
      _ = (Fintype.card U : ℝ) / C₁ := Real.sq_sqrt (by positivity)
  have h4div : 4 / ρ ≤ (Fintype.card U : ℝ) / C₁ := by
    rw [div_le_div_iff₀ hρ0 hC₁pos]
    have := (div_le_iff₀ hρ0).mp hsmall
    linarith
  have hsqrt_ge : 2 / Real.sqrt ρ ≤ Real.sqrt ((Fintype.card U : ℝ) / C₁) := by
    have hleft : (2 / Real.sqrt ρ) ^ 2 = 4 / ρ := by
      rw [div_pow, Real.sq_sqrt hρ0.le]; norm_num
    rw [← Real.sqrt_sq (show 0 ≤ 2 / Real.sqrt ρ by positivity), hleft]
    exact Real.sqrt_le_sqrt h4div
  have hsqrtρ_le : Real.sqrt ρ ≤ 1 := by
    calc Real.sqrt ρ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hρ1
      _ = 1 := Real.sqrt_one
  have hq₁_gt : Real.sqrt ((Fintype.card U : ℝ) / C₁) - 1 < (q₁ : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.sqrt ((Fintype.card U : ℝ) / C₁))]
  have hq₁_ge_half : Real.sqrt ((Fintype.card U : ℝ) / C₁) / 2 ≤ (q₁ : ℝ) := by
    have hge2 : (2 : ℝ) ≤ Real.sqrt ((Fintype.card U : ℝ) / C₁) := by
      have : 2 ≤ 2 / Real.sqrt ρ := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hρ0)]; linarith
      linarith
    linarith
  have hq₁_pos : 0 < q₁ := by
    have : (0 : ℝ) < (q₁ : ℝ) := lt_of_lt_of_le (by positivity) hq₁_ge_half
    exact_mod_cast this
  have hprod_ge1 : 1 ≤ Real.sqrt ρ * (q₁ : ℝ) := by
    have hleft : Real.sqrt ρ * (Real.sqrt ((Fintype.card U : ℝ) / C₁) /
      2) ≤ Real.sqrt ρ * (q₁ : ℝ) :=
      mul_le_mul_of_nonneg_left hq₁_ge_half (Real.sqrt_nonneg _)
    have hright : (1 : ℝ) ≤ Real.sqrt ρ * (Real.sqrt ((Fintype.card U : ℝ) / C₁) / 2) := by
      have hmul' := mul_le_mul_of_nonneg_left hsqrt_ge (Real.sqrt_nonneg ρ)
      have hsqrtρ_eq : Real.sqrt ρ * (2 / Real.sqrt ρ) = 2 := by
        field_simp [(Real.sqrt_pos.mpr hρ0).ne']
      linarith
    linarith
  have hq₂_pos : 0 < q₂ := Nat.le_floor (by exact_mod_cast hprod_ge1)
  have hq₂_ge_half : Real.sqrt ρ * (q₁ : ℝ) / 2 ≤ (q₂ : ℝ) := by
    have hgt : Real.sqrt ρ * (q₁ : ℝ) - 1 < (q₂ : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.sqrt ρ * (q₁ : ℝ))]
    have hge2 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_pos
    by_cases hbig : 2 ≤ Real.sqrt ρ * (q₁ : ℝ)
    · linarith
    · linarith
  have hsz_U : (Fintype.card U : ℝ) ≤ 4 * C₁ * (q₁ : ℝ) ^ 2 := by
    have hsq : ((Fintype.card U : ℝ) / C₁) / 4 ≤ (q₁ : ℝ) ^ 2 := by
      calc
        ((Fintype.card U : ℝ) / C₁) / 4 = (Real.sqrt ((Fintype.card U :
          ℝ) / C₁) / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
        _ ≤ (q₁ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hq₁_ge_half 2
    have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 4 * C₁ by positivity)
    have heq : 4 * C₁ * ((Fintype.card U : ℝ) / C₁ / 4) = (Fintype.card U : ℝ) := by
      field_simp [hC₁pos.ne']
    linarith
  let σ : I → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hmore : 0 < ∑ j : I, σ j := by
    simp [I, σ, Fintype.sum_sum_type]
    omega
  have : Nonempty ↥W := Nonempty.to_subtype hWne
  let L : ↥W → I → U := fun w => Sum.elim w.val (aux w.val)
  have hW_card_coe : (Fintype.card ↥W : ℝ) = (W.card : ℝ) := by
    exact_mod_cast Fintype.card_coe W
  have hslice_cond (j : I) (hj : 0 < σ j) (w : ↥W) : freq L w {j} * (q₁ : ℝ) ^ 2 ≤ 1 := by
    cases j with
    | inr b => simp [σ] at hj
    | inl a =>
      unfold freq
      have hcnt : ((univ.filter fun z : ↥W =>
        mask L {Sum.inl a} z = mask L {Sum.inl a} w).card : ℝ) ≤
          ((W.filter fun z => z a = w.val a).card : ℝ) := by
        have hsub : (univ.filter fun z : ↥W => mask L {Sum.inl a} z = mask L {Sum.inl a} w).image
            Subtype.val ⊆ W.filter fun z => z a = w.val a := by
          intro z hz
          obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
          refine mem_filter.mpr ⟨z'.prop, ?_⟩
          exact mask_eq.mp (mem_filter.mp hz').2 (Sum.inl a) (mem_singleton_self _)
        have hle := card_le_card hsub
        rw [card_image_of_injective _ Subtype.val_injective] at hle
        exact_mod_cast hle
      rw [hW_card_coe]
      have hWpos : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (by positivity) hW_dense
      rw [div_mul_eq_mul_div, div_le_one hWpos]
      have hpow : (Fintype.card U : ℝ) ^ (h' - 1) * (Fintype.card U : ℝ) =
          (Fintype.card U : ℝ) ^ h' := by
        conv_rhs => rw [← Nat.sub_add_cancel hh', pow_succ]
      calc
        ((univ.filter fun z : ↥W =>
          mask L {Sum.inl a} z = mask L {Sum.inl a} w).card : ℝ) * (q₁ : ℝ) ^ 2
            ≤ (C₁ * ρ * (Fintype.card U : ℝ) ^ (h' - 1)) * ((Fintype.card U : ℝ) / C₁) :=
          mul_le_mul (hcnt.trans (hW_slice a (w.val a))) hq₁_sq (by positivity) (by positivity)
        _ = ρ * ((Fintype.card U : ℝ) ^ (h' - 1) * (Fintype.card U : ℝ)) := by
          field_simp [hC₁pos.ne']
        _ = ρ * (Fintype.card U : ℝ) ^ h' := by rw [hpow]
        _ ≤ (W.card : ℝ) := hW_dense
  have hsurplus_cond (w : ↥W) (S : Finset I) (hs : 0 < ∑ j ∈ S, σ j) (hcard : 2 ≤ S.card) :
      (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (S.card - 1) * freq L w S ≤ 1 := by
    let a := S.toLeft.card
    let b := S.toRight.card
    have hab : a + b = S.card := card_toLeft_add_card_toRight
    have hba : b < a := by
      rw [sum_sum_eq_sum_toLeft_add_sum_toRight] at hs
      simp only [σ, Sum.elim_inl, Sum.elim_inr, sum_const, nsmul_eq_mul, mul_one, mul_neg] at hs
      omega
    have ha_le : a ≤ h' := (card_le_univ S.toLeft).trans_eq (Fintype.card_fin h')
    have hpiv := two_scale_pivot_bounds a b hba (by omega)
      (Fintype.card U) C₁ ρ hC₁ hρ0 hρ1 hsmall
    -- Fixing `a` input coordinates leaves at most `M ^ (h' - a)` tuples in `W`.
    have hfib_card :
        (univ.filter fun z : ↥W => mask L S z = mask L S w).card ≤
          Fintype.card U ^ (h' - a) := by
      let g (z : ↥W) : ↥(S.toLeftᶜ) → U := fun j => z.val j.val
      have hinj : Set.InjOn g (univ.filter fun z : ↥W => mask L S z = mask L S w) := by
        intro z₁ hz₁ z₂ hz₂ hge
        apply Subtype.ext
        funext j
        by_cases hj : j ∈ S.toLeft
        · have hleft := mask_eq.mp (mem_filter.mp hz₁).2 (Sum.inl j) (mem_toLeft.mp hj)
          have hright := mask_eq.mp (mem_filter.mp hz₂).2 (Sum.inl j) (mem_toLeft.mp hj)
          exact hleft.trans hright.symm
        · exact congrFun hge ⟨j, mem_compl.mpr hj⟩
      have hcard_im := card_image_of_injOn hinj
      have hle := hcard_im.symm.le.trans (card_le_univ _)
      rw [Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin] at hle
      exact hle
    unfold freq
    rw [hW_card_coe]
    have hWpos : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (by positivity) hW_dense
    have hfreq_le : ((univ.filter fun z : ↥W =>
      mask L S z = mask L S w).card : ℝ) / (W.card : ℝ) ≤
        1 / (ρ * (Fintype.card U : ℝ) ^ a) := by
      rw [div_le_div_iff₀ hWpos (by positivity), one_mul]
      have hpow : (Fintype.card U : ℝ) ^ (h' - a) * (Fintype.card U : ℝ) ^ a =
          (Fintype.card U : ℝ) ^ h' := by
        rw [← pow_add, Nat.sub_add_cancel ha_le]
      calc
        ((univ.filter fun z : ↥W => mask L S z = mask L S w).card : ℝ) *
            (ρ * (Fintype.card U : ℝ) ^ a)
            ≤ (Fintype.card U : ℝ) ^ (h' - a) * (ρ * (Fintype.card U : ℝ) ^ a) := by
          gcongr
          exact_mod_cast hfib_card
        _ = ρ * ((Fintype.card U : ℝ) ^ (h' - a) * (Fintype.card U : ℝ) ^ a) := by ring
        _ = ρ * (Fintype.card U : ℝ) ^ h' := by rw [hpow]
        _ ≤ (W.card : ℝ) := hW_dense
    have hdiv := hpiv.2.2.1
    rw [hab] at hdiv
    change 4 * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (S.card - 1) / (ρ *
      (Fintype.card U : ℝ) ^ a) ≤ 4 at hdiv
    have hle1 : (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (S.card - 1) / (ρ *
      (Fintype.card U : ℝ) ^ a) ≤ 1 := by
      have : 4 * ((q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (S.card - 1) / (ρ *
        (Fintype.card U : ℝ) ^ a)) =
          4 * (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (S.card - 1) / (ρ *
            (Fintype.card U : ℝ) ^ a) := by ring
      linarith
    calc
      (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (S.card - 1) *
          (((univ.filter fun z : ↥W => mask L S z = mask L S w).card : ℝ) / (W.card : ℝ))
          ≤ (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (S.card - 1) * (1 / (ρ *
            (Fintype.card U : ℝ) ^ a)) := by
        gcongr
      _ = (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ (S.card - 1) / (ρ *
        (Fintype.card U : ℝ) ^ a) := by ring
      _ ≤ 1 := hle1
  have hfib_ub (j : I) (hj : 0 < σ j) (x : U) :
      ((univ.filter fun w : ↥W => L w j = x).card : ℝ) * (Fintype.card U : ℝ) ≤
        C₁ * (Fintype.card ↥W : ℝ) := by
    cases j with
    | inr b => simp [σ] at hj
    | inl a =>
      have hcnt : ((univ.filter fun w : ↥W => L w (Sum.inl a) = x).card : ℝ) ≤
          ((W.filter fun w => w a = x).card : ℝ) := by
        have hsub : (univ.filter fun w : ↥W => L w (Sum.inl a) = x).image Subtype.val ⊆
            W.filter fun w => w a = x := by
          intro z hz
          obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
          exact mem_filter.mpr ⟨z'.prop, (mem_filter.mp hz').2⟩
        have hle := card_le_card hsub
        rw [card_image_of_injective _ Subtype.val_injective] at hle
        exact_mod_cast hle
      rw [hW_card_coe]
      have hpow : (Fintype.card U : ℝ) ^ (h' - 1) * (Fintype.card U : ℝ) =
          (Fintype.card U : ℝ) ^ h' := by
        conv_rhs => rw [← Nat.sub_add_cancel hh', pow_succ]
      calc
        ((univ.filter fun w : ↥W => L w (Sum.inl a) = x).card : ℝ) * (Fintype.card U : ℝ)
            ≤ (C₁ * ρ * (Fintype.card U : ℝ) ^ (h' - 1)) * (Fintype.card U : ℝ) :=
          mul_le_mul_of_nonneg_right (hcnt.trans (hW_slice a x)) (Nat.cast_nonneg _)
        _ = C₁ * (ρ * ((Fintype.card U : ℝ) ^ (h' - 1) * (Fintype.card U : ℝ))) := by ring
        _ = C₁ * (ρ * (Fintype.card U : ℝ) ^ h') := by rw [hpow]
        _ ≤ C₁ * (W.card : ℝ) := mul_le_mul_of_nonneg_left hW_dense hC₁pos.le
  obtain ⟨j, hj, M_hit, Y, hMcard, hYcard, hhit⟩ :=
    general_two_scale_hit L σ hmore hq₁_pos hq₂_pos (by positivity : 0 < 4 * C₁) hC₁pos
      hsz_U hslice_cond hsurplus_cond hfib_ub
  cases j with
  | inr b => simp [σ] at hj
  | inl i =>
    refine ⟨i, M_hit, Y, ?_, ?_, ?_⟩
    · refine le_trans ?_ (le_max_right _ _)
      have hqratio : 4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ) ≤
          16 * Real.sqrt ((Fintype.card U : ℝ) / (C₁ * ρ)) := by
        have hleft : 4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ) ≤ 8 * (q₁ : ℝ) / Real.sqrt ρ := by
          rw [div_le_div_iff₀ (by exact_mod_cast hq₂_pos) (Real.sqrt_pos.mpr hρ0)]
          have hq₁pos_r : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
          nlinarith [mul_le_mul_of_nonneg_left hq₂_ge_half (show 0 ≤
            8 * (q₁ : ℝ) by positivity)]
        have hright : Real.sqrt ((Fintype.card U : ℝ) / C₁) / Real.sqrt ρ =
            Real.sqrt ((Fintype.card U : ℝ) / (C₁ * ρ)) := by
          rw [← Real.sqrt_div (by positivity), div_div]
        calc
          4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)
              ≤ 8 * (q₁ : ℝ) / Real.sqrt ρ := hleft
          _ ≤ 8 * Real.sqrt ((Fintype.card U : ℝ) / C₁) / Real.sqrt ρ := by gcongr
          _ = 8 * Real.sqrt ((Fintype.card U : ℝ) / (C₁ * ρ)) := by rw [mul_div_assoc, hright]
          _ ≤ 16 * Real.sqrt ((Fintype.card U : ℝ) / (C₁ * ρ)) := by
            have : 0 ≤ Real.sqrt ((Fintype.card U : ℝ) / (C₁ * ρ)) := Real.sqrt_nonneg _
            linarith
      have hceil_le :
          ((Nat.ceil ((1 + 4 * C₁) * (typesI : ℝ) * (4 * (q₁ :
            ℝ) ^ 2 / (q₂ : ℝ))) : ℕ) : ℝ) ≤
            (1 + 4 * C₁) * (typesI : ℝ) * (16 * Real.sqrt ((Fintype.card U :
              ℝ) / (C₁ * ρ))) + 1 := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ (1 + 4 * C₁) * (typesI : ℝ) *
            (4 * (q₁ : ℝ) ^ 2 / (q₂ : ℝ)) by positivity)
        have hmul := mul_le_mul_of_nonneg_left hqratio
          (show 0 ≤ (1 + 4 * C₁) * (typesI : ℝ) by positivity)
        linarith
      have hMcast : (M_hit.card : ℝ) ≤ (typesI : ℝ) *
          ((Nat.ceil ((1 + 4 * C₁) * (typesI : ℝ) * (4 * (q₁ :
            ℝ) ^ 2 / (q₂ : ℝ))) : ℕ) : ℝ) *
          (Fintype.card I : ℝ) := by exact_mod_cast hMcard
      calc
        (M_hit.card : ℝ)
            ≤ (typesI : ℝ) * (Fintype.card I : ℝ) *
              ((Nat.ceil ((1 + 4 * C₁) * (typesI : ℝ) * (4 * (q₁ :
                ℝ) ^ 2 / (q₂ : ℝ))) : ℕ) : ℝ) := by
          linarith
        _ ≤ (typesI : ℝ) * (Fintype.card I : ℝ) *
              ((1 + 4 * C₁) * (typesI : ℝ) * (16 * Real.sqrt ((Fintype.card U :
                ℝ) / (C₁ * ρ))) + 1) := by
          gcongr
    · have hY' : (Fintype.card U : ℝ) ≤
          (2 * (choicesI : ℝ) * C₁) * ((2 : ℝ) ^ typesI * (16 *
            (choicesI : ℝ) * C₁)) * (Y.card : ℝ) := by
        convert hYcard using 2
        ring
      exact hY'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
    · intro x hx
      obtain ⟨w, hwi, hrest⟩ := hhit x hx
      exact ⟨w.val, w.prop, hwi,
        fun a ha => hrest (Sum.inl a) (fun h => ha (Sum.inl.inj h)),
        fun b => hrest (Sum.inr b) (by simp)⟩

end TwoScale

end
end TripleSums
