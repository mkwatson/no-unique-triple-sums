/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.SplitAbsorption

/-!
We absorb single letters of a split core while keeping the two sets of error terms separate.
(Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

section TwoPoolBall

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

/-- Two-pool error ball `r • E₀ + signedBall r P`. -/
def cost2Ball (E₀ P : Finset H) (r : ℕ) : Finset H :=
  r • E₀ + signedBall r P

lemma mem_cost2Ball_iff {E₀ P : Finset H} {r : ℕ} {x : H} :
    x ∈ cost2Ball E₀ P r ↔ Cost2 E₀ P r x := Iff.rfl

lemma zero_mem_cost2Ball {E₀ : Finset H} (hE₀_mem : (0 : H) ∈ E₀) (P : Finset H) (r : ℕ) :
    (0 : H) ∈ cost2Ball E₀ P r :=
  Cost2.zero hE₀_mem P r

lemma neg_cost2Ball {E₀ P : Finset H} (hsym : ∀ x ∈ E₀, -x ∈ E₀) (r : ℕ) :
    -cost2Ball E₀ P r = cost2Ball E₀ P r := by
  ext x
  simp only [Finset.mem_neg, mem_cost2Ball_iff]
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy.neg hsym, fun h => ⟨-x, h.neg hsym, neg_neg x⟩⟩

lemma two_nsmul_cost2Ball_subset (E₀ P : Finset H) (r : ℕ) :
    (2 : ℕ) • cost2Ball E₀ P r ⊆ cost2Ball E₀ P (2 * r) := by
  intro x hx
  rw [two_nsmul] at hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
  have h : Cost2 E₀ P (r + r) (u + v) := Cost2.plus hu hv
  rwa [← two_mul] at h

lemma twoPool_card_near_exceptional_le
    {E₀ Q Z Bad : Finset H} {r : ℕ} (hsym : ∀ x ∈ E₀, -x ∈ E₀)
    [DecidablePred fun y => ∃ a ∈ Bad, Cost2 E₀ Q r (y - a)]
    (hsep : ∀ a ∈ Z, ∀ b ∈ Z, Cost2 E₀ Q (2 * r) (a - b) → a = b) :
    (Z.filter fun y => ∃ a ∈ Bad, Cost2 E₀ Q r (y - a)).card ≤ Bad.card := by
  classical
  let Z' := Z.filter fun y => ∃ a ∈ Bad, Cost2 E₀ Q r (y - a)
  have hpick : ∀ y : H, ∃ a : H, y ∈ Z' → a ∈ Bad ∧ Cost2 E₀ Q r (y - a) := by
    intro y
    by_cases hy : y ∈ Z'
    · obtain ⟨a, ha, herr⟩ := (Finset.mem_filter.mp hy).2
      exact ⟨a, fun _ => ⟨ha, herr⟩⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose f hf using hpick
  refine Finset.card_le_card_of_injOn f (fun y hy => (hf y hy).1) ?_
  intro a ha b hb hab
  have haZ : a ∈ Z := (Finset.mem_filter.mp ha).1
  have hbZ : b ∈ Z := (Finset.mem_filter.mp hb).1
  have hsub : Cost2 E₀ Q (r + r) ((a - f a) - (b - f b)) := (hf a ha).2.minus hsym (hf b hb).2
  rw [hab, show a - f b - (b - f b) = a - b by abel, ← two_mul] at hsub
  exact hsep a haZ b hbZ hsub

end TwoPoolBall

/-! ### Constant-radius two-pool triple projection (`6 * r`) -/

section TwoPoolProj

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

private lemma ofFn_perm_multiset3 {α : Type*} (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → α) :
    (↑(List.ofFn fun i => b (σ i)) : Multiset α) = ↑(List.ofFn b) := by
  have hfun (f : Fin 3 → α) :
      (↑(List.ofFn f) : Multiset α) = (Finset.univ : Finset (Fin 3)).val.map f := by
    have huniv :
        (Finset.univ : Finset (Fin 3)).val = (↑([(0 : Fin 3), 1, 2] : List (Fin 3))) := by
      decide
    rw [huniv]
    simp [List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [hfun, hfun]
  have hcomp : (fun i => b (σ i)) = b ∘ σ := rfl
  rw [hcomp, ← Multiset.map_map]
  have hmap : (Finset.univ : Finset (Fin 3)).val.map σ = (Finset.univ : Finset (Fin 3)).val := by
    have huniv_eq : (Finset.univ : Finset (Fin 3)).map σ.toEmbedding = Finset.univ := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
      exact ⟨σ.symm i, σ.apply_symm_apply i⟩
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using congrArg Finset.val huniv_eq
  rw [hmap]

private lemma exists_perm_of_multiset_eq3' {α : Type*} (f g : Fin 3 → α)
    (heq : (↑(List.ofFn f) : Multiset α) = ↑(List.ofFn g)) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, f (σ i) = g i := by
  classical
  have hf_eq : (↑(List.ofFn f) : Multiset α) = f 0 ::ₘ f 1 ::ₘ {f 2} := by
    simp [List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; rfl
  have hg_eq : (↑(List.ofFn g) : Multiset α) = g 0 ::ₘ g 1 ::ₘ {g 2} := by
    simp [List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; rfl
  rw [hf_eq, hg_eq] at heq
  have hmem0 : g 0 ∈ (f 0 ::ₘ f 1 ::ₘ {f 2} : Multiset α) :=
    heq ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem0
  have ha_eq : ∀ (a b c d : α), (a ::ₘ {b} : Multiset α) = c ::ₘ {d} →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d h
    have hc : c ∈ (a ::ₘ {b} : Multiset α) := h ▸ Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right c).mp h)⟩
    · refine Or.inr ⟨?_, rfl⟩
      have hswap2 : (a ::ₘ {c} : Multiset α) = c ::ₘ {a} :=
        Multiset.ext.mpr fun z => by simp [Multiset.count_cons, Multiset.count_singleton]; ring
      rw [hswap2] at h
      exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right c).mp h)
  rcases hmem0 with hzero | hzero | hzero
  · rw [← hzero] at heq
    have hrem := (Multiset.cons_inj_right (g 0)).mp heq
    rcases ha_eq (f 1) (f 2) (g 1) (g 2) hrem with ⟨hleft, heq_right'⟩ | ⟨hleft, heq_right'⟩
    · exact ⟨Equiv.refl _, fun i => by fin_cases i <;> simp [hzero.symm, hleft, heq_right']⟩
    · exact ⟨Equiv.swap 1 2, fun i => by
        fin_cases i <;> simp [Equiv.swap_apply_def, hzero.symm, hleft, heq_right']⟩
  · rw [← hzero, Multiset.cons_swap] at heq
    have hrem := (Multiset.cons_inj_right (g 0)).mp heq
    rcases ha_eq (f 0) (f 2) (g 1) (g 2) hrem with ⟨hleft, heq_right'⟩ | ⟨hleft, heq_right'⟩
    · exact ⟨Equiv.swap 0 1, fun i => by
        fin_cases i <;> simp [Equiv.swap_apply_def, hzero.symm, hleft, heq_right']⟩
    · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), fun i => by
        fin_cases i <;> simp [Equiv.swap_apply_def, hzero.symm, hleft, heq_right']⟩
  · have hswap : (f 0 ::ₘ f 1 ::ₘ {f 2} : Multiset α) = f 2 ::ₘ f 0 ::ₘ {f 1} :=
      Multiset.ext.mpr fun z => by
        simp only [Multiset.count_cons, Multiset.count_singleton]; ring
    rw [hswap, ← hzero] at heq
    have hrem := (Multiset.cons_inj_right (g 0)).mp heq
    rcases ha_eq (f 0) (f 1) (g 1) (g 2) hrem with ⟨hleft, heq_right'⟩ | ⟨hleft, heq_right'⟩
    · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), fun i => by
        fin_cases i <;> simp [Equiv.swap_apply_def, hzero.symm, hleft, heq_right']⟩
    · exact ⟨Equiv.swap 0 2, fun i => by
        fin_cases i <;> simp [Equiv.swap_apply_def, hzero.symm, hleft, heq_right']⟩

/-- Two-pool constant-radius triple projection (radius factor `6`). -/
theorem proj_constant_radius_twoPool
    {A R E₀ P : Finset H} {r : ℕ}
    (hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀)
    (hunif : Uniform A 3 2)
    (hcov : A ⊆ R + cost2Ball E₀ P r)
    (hnoBox : ∀ (U : Fin 3 → Finset H) (c : Fin 3 → H),
      (∀ i, (U i).Nonempty) →
      (∀ i, U i ⊆ {c i} + cost2Ball E₀ P r) →
      ¬ ClosedBox U)
    {x y₁ y₂ : H}
    (hx : (A ∩ ({x} + cost2Ball E₀ P r)).Nonempty)
    (hy₁ : (A ∩ ({y₁} + cost2Ball E₀ P r)).Nonempty)
    (hy₂ : (A ∩ ({y₂} + cost2Ball E₀ P r)).Nonempty) :
    ∃ r₀ r₁ r₂ : H, r₀ ∈ R ∧ r₁ ∈ R ∧ r₂ ∈ R ∧
      (r₀ ::ₘ r₁ ::ₘ {r₂} : Multiset H) ≠ (x ::ₘ y₁ ::ₘ {y₂} : Multiset H) ∧
      Cost2 E₀ P (6 * r) ((x + y₁ + y₂) - (r₀ + r₁ + r₂)) := by
  classical
  let c : Fin 3 → H := ![x, y₁, y₂]
  let U : Fin 3 → Finset H := fun i => A ∩ ({c i} + cost2Ball E₀ P r)
  have hne : ∀ i : Fin 3, (U i).Nonempty := fun i => by fin_cases i <;> assumption
  have hnc := hnoBox U c hne (fun _ => Finset.inter_subset_right)
  unfold ClosedBox at hnc
  push Not at hnc
  obtain ⟨a, haU, ha_uniq⟩ := hnc
  have haA : ∀ i : Fin 3, a i ∈ A := fun i => (Finset.mem_inter.mp (haU i)).1
  have haB : ∀ i : Fin 3, Cost2 E₀ P r (a i - c i) := fun i => by
    obtain ⟨u, hu, e, he, hsum⟩ := Finset.mem_add.mp (Finset.mem_inter.mp (haU i)).2
    rw [Finset.mem_singleton.mp hu] at hsum
    have : a i - c i = e := by rw [← hsum]; abel
    rwa [this]
  let ma : Multiset H := ↑(List.ofFn a)
  obtain ⟨W, hW2, hW⟩ := hunif (∑ i : Fin 3, a i) (sum_mem_nsmul_of_mem haA)
  obtain ⟨m₁, hm₁, m₂, hm₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
  obtain ⟨mb, hmbW, hmb_ne⟩ : ∃ mb ∈ W, mb ≠ ma := by
    by_cases hleft : m₁ = ma
    · exact ⟨m₂, hm₂, fun heq_right => hne12 (hleft.trans heq_right.symm)⟩
    · exact ⟨m₁, hm₁, hleft⟩
  obtain ⟨hmb_card, hmb_sub, hmb_sum⟩ := hW mb hmbW
  obtain ⟨l, rfl⟩ := Quotient.exists_rep mb
  have hl_len : l.length = 3 := by simpa using hmb_card
  let b : Fin 3 → H := fun i => l[i.val]'(hl_len.symm ▸ i.isLt)
  have hofFn_b : List.ofFn b = l := List.ext_getElem (by simp [hl_len]) (fun i hi _ => by
    have hi3 : i < 3 := by simpa [hl_len] using hi
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · omega)
  have hbA : ∀ i : Fin 3, b i ∈ A := fun i =>
    hmb_sub (b i) (Multiset.mem_coe.mpr (List.getElem_mem _))
  have hsum_eq : ∑ i : Fin 3, b i = ∑ i : Fin 3, a i := by
    have hsum_ofFn : ∑ i : Fin 3, b i = (List.ofFn b).sum := by
      have hlist : List.ofFn b = [b 0, b 1, b 2] := by
        simp only [List.ofFn_succ, List.ofFn_zero]; rfl
      rw [hlist, Fin.sum_univ_three]
      simp [add_assoc]
    calc ∑ i : Fin 3, b i = (List.ofFn b).sum := hsum_ofFn
      _ = l.sum := by rw [hofFn_b]
      _ = (l : Multiset H).sum := by simp
      _ = ∑ i : Fin 3, a i := hmb_sum
  have hdecode : ∀ i : Fin 3, ∃ r_i ∈ R, Cost2 E₀ P r (b i - r_i) := fun i => by
    obtain ⟨r_i, hr_i, e, he, hbi⟩ := Finset.mem_add.mp (hcov (hbA i))
    exact ⟨r_i, hr_i, by rwa [show b i - r_i = e by rw [← hbi]; abel]⟩
  choose rep hrepR hrep_err using hdecode
  refine ⟨rep 0, rep 1, rep 2, hrepR 0, hrepR 1, hrepR 2, ?_, ?_⟩
  · intro heq_ms
    have hms_eq : (↑(List.ofFn rep) : Multiset H) = ↑(List.ofFn c) := by
      have hleft : (↑(List.ofFn rep) : Multiset H) = rep 0 ::ₘ rep 1 ::ₘ {rep 2} := by
        simp [List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; rfl
      have hList_eq : (↑(List.ofFn c) : Multiset H) = x ::ₘ y₁ ::ₘ {y₂} := by
        simp [c, List.ofFn_succ]; rfl
      rw [hleft, hList_eq]; exact heq_ms
    obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_eq3' rep c hms_eq
    let b' : Fin 3 → H := fun i => b (σ i)
    have hb'U : ∀ i : Fin 3, b' i ∈ U i := fun i =>
      Finset.mem_inter.mpr ⟨hbA (σ i), Finset.mem_add.mpr
        ⟨c i, Finset.mem_singleton_self _, b (σ i) - rep (σ i), hrep_err (σ i), by
          rw [hσ i]; abel⟩⟩
    have hb'_sum : ∑ i : Fin 3, b' i = ∑ i : Fin 3, a i :=
      (Equiv.sum_comp σ b).trans hsum_eq
    have hb'_eq : b' = a := by
      by_contra hne
      exact ha_uniq b' hb'U hne hb'_sum
    apply hmb_ne
    change (l : Multiset H) = ↑(List.ofFn a)
    rw [← hofFn_b, ← ofFn_perm_multiset3 σ b]
    exact congrArg (fun f => (↑(List.ofFn f) : Multiset H)) hb'_eq
  · have hstep : ∀ i : Fin 3, Cost2 E₀ P (2 * r) (-(a i - c i) + (b i - rep i)) := fun i => by
      rw [two_mul]; exact ((haB i).neg hsymE₀).plus (hrep_err i)
    have htot : Cost2 E₀ P (2 * r + 2 * r + 2 * r)
        ((-(a 0 - c 0) + (b 0 - rep 0)) + (-(a 1 - c 1) + (b 1 - rep 1)) +
          (-(a 2 - c 2) + (b 2 - rep 2))) :=
      ((hstep 0).plus (hstep 1)).plus (hstep 2)
    have hsum3 : (-(a 0 - c 0) + (b 0 - rep 0)) + (-(a 1 - c 1) + (b 1 - rep 1)) +
        (-(a 2 - c 2) + (b 2 - rep 2)) = (x + y₁ + y₂) - (rep 0 + rep 1 + rep 2) := by
      have hleft : ∑ i : Fin 3, b i = b 0 + b 1 + b 2 := by simp [Fin.sum_univ_three, add_assoc]
      have hi_eq : ∑ i : Fin 3, a i = a 0 + a 1 + a 2 := by simp [Fin.sum_univ_three, add_assoc]
      rw [hleft, hi_eq] at hsum_eq
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc (-(a 0 - x) + (b 0 - rep 0)) + (-(a 1 - y₁) + (b 1 - rep 1)) +
            (-(a 2 - y₂) + (b 2 - rep 2))
          = (x + y₁ + y₂) - (a 0 + a 1 + a 2) + (b 0 + b 1 + b 2) -
            (rep 0 + rep 1 + rep 2) := by
            abel
        _ = (x + y₁ + y₂) - (rep 0 + rep 1 + rep 2) := by rw [hsum_eq]; abel
    rwa [hsum3, show 2 * r + 2 * r + 2 * r = 6 * r by ring] at htot

end TwoPoolProj

/-! ### Two-pool split-core absorption step with `CorePairProp` -/

section

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

private lemma unabsorbed_mem_two_pool_exceptions
    {V S S' E₀ Q Q₁ Q₂ : Finset H} {InCore : H → H → Prop} [DecidableRel InCore]
    (hcp : CorePairProp V InCore)
    (h0E₀ : (0 : H) ∈ E₀) (hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀)
    {r₁ r'₁ r'₂ : ℕ} {Bad1 Bad2 : Finset H}
    (hQQ₁ : Q ⊆ Q₁) (hQ₁Q₂ : Q₁ ⊆ Q₂)
    (hr1 : r₁ ≤ r'₁) (hr'₂_ge : 2 * r'₁ ≤ r'₂)
    (hiso : ∀ a ∈ S', ∀ b ∈ S, Cost2 E₀ Q₂ (10 * r'₂) (a - b) → a = b)
    {x y₁ y₂ : H}
    (hxZ : x ∈ S' \ (coreSumset V InCore + cost2Ball E₀ Q₂ (10 * r'₂)))
    (hy₁Z : y₁ ∈ S' \ (coreSumset V InCore + cost2Ball E₀ Q₂ (10 * r'₂)))
    (hy₂Z : y₂ ∈ S' \ (coreSumset V InCore + cost2Ball E₀ Q₂ (10 * r'₂)))
    (hy₁_noBad2 : ¬ ∃ a ∈ Bad2, Cost2 E₀ Q₂ r'₂ (y₁ - a))
    (hxy₁_not : ¬ Cost2 E₀ Q₁ r'₁ (x + y₁))
    (hproj : ∃ r₀ r₁' r₂' : H,
      r₀ ∈ coreSumset V InCore ∪ S ∧ r₁' ∈ coreSumset V InCore ∪ S ∧
      r₂' ∈ coreSumset V InCore ∪ S ∧
      (r₀ ::ₘ r₁' ::ₘ {r₂'} : Multiset H) ≠ (x ::ₘ y₁ ::ₘ {y₂} : Multiset H) ∧
      Cost2 E₀ Q r₁ ((x + y₁ + y₂) - (r₀ + r₁' + r₂')))
    (hCall1 : ∀ s : Multiset H, s.card ≤ 6 → (∀ a ∈ s, a ∈ V ∪ S) →
      Cost2 E₀ Q r₁ ((x + y₁) + y₂ - s.sum) →
      (∃ a ∈ Bad1, Cost2 E₀ Q₁ r'₁ (y₂ - a)) ∨
      (∃ a ∈ s, Cost2 E₀ Q₁ r'₁ (y₂ - a)) ∨
      (∃ w ≤ s, w.card + 2 ≤ s.card ∧ Cost2 E₀ Q₁ r'₁ ((x + y₁) - w.sum)))
    (hCall2 : ∀ s : Multiset H, s.card ≤ 5 → (∀ a ∈ s, a ∈ V ∪ S) →
      Cost2 E₀ Q₁ r'₁ (x + y₁ - s.sum) →
      (∃ a ∈ Bad2, Cost2 E₀ Q₂ r'₂ (y₁ - a)) ∨
      (∃ a ∈ s, Cost2 E₀ Q₂ r'₂ (y₁ - a)) ∨
      (∃ w ≤ s, w.card + 2 ≤ s.card ∧ Cost2 E₀ Q₂ r'₂ (x - w.sum))) :
    ∃ a ∈ Bad1, Cost2 E₀ Q₁ r'₁ (y₂ - a) := by
  classical
  let P_core := coreSumset V InCore
  have hxS' : x ∈ S' := (Finset.mem_sdiff.mp hxZ).1
  have hy₁S' : y₁ ∈ S' := (Finset.mem_sdiff.mp hy₁Z).1
  have hy₂S' : y₂ ∈ S' := (Finset.mem_sdiff.mp hy₂Z).1
  have hcontraZ : ∀ z ∈ S' \ (P_core + cost2Ball E₀ Q₂ (10 * r'₂)),
      ∀ p ∈ P_core, ∀ r' ≤ 10 * r'₂, Cost2 E₀ Q₂ r' (z - p) → False :=
    fun z hz p hp r' hr' herr => (Finset.mem_sdiff.mp hz).2
      (Finset.mem_add.mpr ⟨p, hp, z - p, herr.up h0E₀ Subset.rfl hr', by abel⟩)
  have hcontraSingle : ∀ z ∈ S' \ (P_core + cost2Ball E₀ Q₂ (10 * r'₂)),
      ∀ a ∈ V, ∀ r' ≤ 10 * r'₂, Cost2 E₀ Q₂ r' (z - a) → False :=
    fun z hz a ha r' hr' herr => hcontraZ z hz a (mem_coreSumset_of_mem_V hcp ha) r' hr' herr
  obtain ⟨r₀, r₁', r₂', hr₀, hr₁', hr₂', hne_tri, herr_tri⟩ := hproj
  have hno_pair : ¬ (y₁ ::ₘ {y₂} : Multiset H) ≤
    (r₀ ::ₘ r₁' ::ₘ {r₂'} : Multiset H) := by
    intro hle
    obtain ⟨rem, hrem⟩ := exists_add_of_le hle
    have hrem_card : rem.card = 1 := by
      have := congrArg Multiset.card hrem; simp at this; omega
    obtain ⟨r', hr'eq⟩ := Multiset.card_eq_one.mp hrem_card
    subst hr'eq
    have hsum_eq : r₀ + r₁' + r₂' = y₁ + y₂ + r' := by
      have := congrArg Multiset.sum hrem
      simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton] at this
      rw [← this]; abel
    have hx_err : Cost2 E₀ Q r₁ (x - r') := by
      have : x - r' = (x + y₁ + y₂) - (r₀ + r₁' + r₂') := by rw [hsum_eq]; abel
      rwa [this]
    have hr'_mem : r' ∈ P_core ∪ S := by
      have hm : r' ∈ (r₀ ::ₘ r₁' ::ₘ {r₂'} : Multiset H) := by rw [hrem]; simp
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> assumption
    rcases Finset.mem_union.mp hr'_mem with hr'P | hr'S
    · exact hcontraZ x hxZ r' hr'P r₁ (by omega) (hx_err.up h0E₀
        (hQQ₁.trans hQ₁Q₂) le_rfl)
    · have hxeq : x = r' :=
        hiso x hxS' r' hr'S (hx_err.up h0E₀ (hQQ₁.trans hQ₁Q₂) (by omega))
      apply hne_tri
      rw [hrem, ← hxeq]
      ext z; simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
  let mkParts (r : H) (hr : r ∈ P_core ∪ S) :
      { p : List (H × H) × Multiset H //
        (∀ q ∈ p.1, q.1 ∈ V ∧ q.2 ∈ V ∧ InCore q.1 q.2) ∧
        (∀ s ∈ p.2, s ∈ S ∧ s ∉ P_core) ∧
        p.1.length + p.2.card = 1 ∧
        (p.1.map fun q => q.1 + q.2).sum + p.2.sum = r ∧
        (p.2 ≠ 0 → p.2 = {r}) } :=
    if hP : r ∈ P_core then
      let hex := Finset.mem_image.mp hP
      let q := hex.choose
      have hq := hex.choose_spec
      ⟨([q], 0), by
        refine ⟨?_, by simp, by simp, by simpa [q] using hq.2, by simp⟩
        intro q' hq'
        rw [List.mem_singleton.mp hq']
        obtain ⟨hqV, hinc⟩ := Finset.mem_filter.mp hq.1
        obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hqV
        exact ⟨hleft, hright, hinc⟩⟩
    else
      ⟨([], {r}), by
        refine ⟨by simp, ?_, by simp, by simp, fun _ => rfl⟩
        intro s hs
        rw [Multiset.mem_singleton.mp hs]
        exact ⟨(Finset.mem_union.mp hr).resolve_left hP, hP⟩⟩
  let p0 := mkParts r₀ hr₀; let p1 := mkParts r₁' hr₁'; let p2 := mkParts r₂' hr₂'
  let pairs : List (H × H) := p0.1.1 ++ p1.1.1 ++ p2.1.1
  let LS : Multiset H := p0.1.2 + p1.1.2 + p2.1.2
  let LV : Multiset H := (pairs.flatMap fun q => [q.1, q.2] : List H)
  let σ : Multiset H := LV + LS
  have hpairs_ok : ∀ q ∈ pairs, q.1 ∈ V ∧ q.2 ∈ V ∧ InCore q.1 q.2 := by
    intro q hq; simp only [pairs, List.mem_append] at hq
    rcases hq with (h | h) | h
    · exact p0.2.1 q h
    · exact p1.2.1 q h
    · exact p2.2.1 q h
  have hLS_ok : ∀ s ∈ LS, s ∈ S ∧ s ∉ P_core := by
    intro s hs; simp only [LS, Multiset.mem_add] at hs
    rcases hs with (h | h) | h
    · exact p0.2.2.1 s h
    · exact p1.2.2.1 s h
    · exact p2.2.2.1 s h
  have hLS_le_tri : LS ≤ (r₀ ::ₘ r₁' ::ₘ {r₂'} : Multiset H) := by
    have hle1 : ∀ (r : H) (hr : r ∈ P_core ∪ S),
      (mkParts r hr).1.2 ≤ ({r} : Multiset H) := by
      intro r hr
      by_cases hzero : (mkParts r hr).1.2 = 0
      · rw [hzero]; exact Multiset.zero_le _
      · rw [(mkParts r hr).2.2.2.2.2 hzero]
    simpa [LS, Multiset.singleton_add] using
      add_le_add (add_le_add (hle1 r₀ hr₀) (hle1 r₁' hr₁')) (hle1 r₂' hr₂')
  have hlen_sum : pairs.length + LS.card = 3 := by
    have hzero := p0.2.2.2.1; have hleft := p1.2.2.2.1; have hright := p2.2.2.2.1
    simp only [pairs, LS, List.length_append, Multiset.card_add]; omega
  have hLV_card : LV.card = 2 * pairs.length := by
    simp only [LV, Multiset.coe_card, List.length_flatMap]
    have : ∀ l : List (H × H),
        (l.map fun q => ([q.1, q.2] : List H).length).sum = 2 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.length_cons, List.length_nil]; omega
    exact this pairs
  have hLV_sub : ∀ a ∈ LV, a ∈ V := by
    intro a ha
    simp only [LV, Multiset.mem_coe, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    obtain ⟨q, hqp, rfl | rfl⟩ := ha
    · exact (hpairs_ok q hqp).1
    · exact (hpairs_ok q hqp).2.1
  have hσ_sub : ∀ a ∈ σ, a ∈ V ∪ S := fun a ha => by
    rcases Multiset.mem_add.mp ha with h | h
    · exact Finset.mem_union_left _ (hLV_sub a h)
    · exact Finset.mem_union_right _ (hLS_ok a h).1
  have hLV_sum : LV.sum = (pairs.map fun q => q.1 + q.2).sum := by
    simp only [LV, Multiset.sum_coe]
    have : ∀ l : List (H × H),
        (l.flatMap fun q => [q.1, q.2]).sum = (l.map fun q => q.1 + q.2).sum := fun l => by
      induction l with
      | nil => simp
      | cons a l ih => simp [ih, add_assoc]
    exact this pairs
  have hσ_sum : σ.sum = r₀ + r₁' + r₂' := by
    simp only [σ, Multiset.sum_add, hLV_sum, pairs, LS, List.map_append, List.sum_append]
    have hzero := p0.2.2.2.2.1; have hleft := p1.2.2.2.2.1; have hright := p2.2.2.2.2.1
    calc (p0.1.1.map fun q => q.1 + q.2).sum + (p1.1.1.map fun q => q.1 + q.2).sum +
          (p2.1.1.map fun q => q.1 + q.2).sum + (p0.1.2.sum + p1.1.2.sum + p2.1.2.sum)
        = ((p0.1.1.map fun q => q.1 + q.2).sum + p0.1.2.sum) +
          ((p1.1.1.map fun q => q.1 + q.2).sum + p1.1.2.sum) +
          ((p2.1.1.map fun q => q.1 + q.2).sum + p2.1.2.sum) := by abel
      _ = r₀ + r₁' + r₂' := by rw [hzero, hleft, hright]
  have hcall1_err : Cost2 E₀ Q r₁ ((x + y₁) + y₂ - σ.sum) := by rwa [hσ_sum]
  set k_s := LS.card
  have hσ_card : σ.card = 6 - k_s := by simp only [σ, Multiset.card_add, hLV_card]; omega
  have hsum_le1_core : ∀ w : Multiset H, w.card ≤ 1 → (∀ a ∈ w,
    a ∈ V) → w.sum ∈ P_core := by
    intro w hwc hwV
    by_cases hzero : w.card = 0
    · rw [Multiset.card_eq_zero.mp hzero, Multiset.sum_zero]; exact zero_mem_coreSumset hcp
    · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (by omega : w.card = 1)
      rw [Multiset.sum_singleton]
      exact mem_coreSumset_of_mem_V hcp (hwV a (Multiset.mem_singleton_self a))
  have htwo_pair_split : pairs.length = 2 →
      ∀ (w₁ w₂ : Multiset H), w₁.card = 2 → w₂.card = 2 → w₁ + w₂ = LV →
      w₁.sum ∈ P_core ∨ w₂.sum ∈ P_core := by
    intro hlen2 w₁ w₂ hw1 hw2 hadd
    rcases pairs with _ | ⟨q₁, _ | ⟨q₂, _ | _⟩⟩ <;> simp at hlen2
    obtain ⟨x₁, y₁', rfl⟩ := Multiset.card_eq_two.mp hw1
    obtain ⟨x₂, y₂', rfl⟩ := Multiset.card_eq_two.mp hw2
    have hq1 := hpairs_ok q₁ (by simp); have hq2 := hpairs_ok q₂ (by simp)
    have hms : ({q₁.1, q₁.2, q₂.1, q₂.2} : Multiset H) = {x₁, y₁', x₂, y₂'} := by
      have hLV2 : LV = {q₁.1, q₁.2, q₂.1, q₂.2} := by
        simp [LV, Multiset.insert_eq_cons]
        rfl
      have hw12 : ({x₁, y₁'} : Multiset H) + {x₂, y₂'} = {x₁, y₁', x₂, y₂'} := by
        ext z
        simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
          Multiset.count_singleton]; ring
      rw [← hLV2, ← hadd, hw12]
    have hmemV : ∀ z ∈ ({x₁, y₁', x₂, y₂'} : Multiset H), z ∈ V := fun z hz => by
      rw [← hms] at hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hq1.1
      · exact hq1.2.1
      · exact hq2.1
      · exact hq2.2.1
    rcases hcp.twoPairs q₁.1 q₁.2 q₂.1 q₂.2 hq1.1 hq1.2.1 hq2.1 hq2.2.1 hq1.2.2 hq2.2.2
        x₁ y₁' x₂ y₂' hms with hok1 | hok2
    · exact Or.inl (by simpa [Multiset.insert_eq_cons] using
        add_mem_coreSumset (hmemV x₁ (by simp)) (hmemV y₁' (by simp)) hok1)
    · exact Or.inr (by simpa [Multiset.insert_eq_cons] using
        add_mem_coreSumset (hmemV x₂ (by simp)) (hmemV y₂' (by simp)) hok2)
  have hthree_pair_split : pairs.length = 3 →
      ∀ (w₁ w₂ w₃ : Multiset H), w₁.card = 2 → w₂.card = 2 → w₃.card = 2 →
      w₁ + w₂ + w₃ = LV → w₁.sum ∉ P_core →
      w₂.sum ∈ P_core ∨ w₃.sum ∈ P_core := by
    intro hlen3 w₁ w₂ w₃ hw1 hw2 hw3 hadd hnot1
    rcases pairs with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, _ | _⟩⟩⟩ <;> simp at hlen3
    obtain ⟨x₁, y₁', rfl⟩ := Multiset.card_eq_two.mp hw1
    obtain ⟨x₂, y₂', rfl⟩ := Multiset.card_eq_two.mp hw2
    obtain ⟨x₃, y₃', rfl⟩ := Multiset.card_eq_two.mp hw3
    have hq1 := hpairs_ok q₁ (by simp); have hq2 := hpairs_ok q₂ (by simp)
    have hq3 := hpairs_ok q₃ (by simp)
    have hms : ({q₁.1, q₁.2, q₂.1, q₂.2, q₃.1, q₃.2} : Multiset H) =
        {x₁, y₁', x₂, y₂', x₃, y₃'} := by
      have hLV3 : LV = {q₁.1, q₁.2, q₂.1, q₂.2, q₃.1, q₃.2} := by
        simp [LV, Multiset.insert_eq_cons]; rfl
      have hw123 : ({x₁, y₁'} : Multiset H) + {x₂, y₂'} + {x₃, y₃'} =
          {x₁, y₁', x₂, y₂', x₃, y₃'} := by
        ext z
        simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
          Multiset.count_singleton]; ring
      rw [← hLV3, ← hadd, hw123]
    have hmemV : ∀ z ∈ ({x₁, y₁', x₂, y₂', x₃, y₃'} : Multiset H),
      z ∈ V := fun z hz => by
      rw [← hms] at hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hq1.1
      · exact hq1.2.1
      · exact hq2.1
      · exact hq2.2.1
      · exact hq3.1
      · exact hq3.2.1
    have hnot_inc1 : ¬ InCore x₁ y₁' := fun hinc => hnot1 (by
      simpa [Multiset.insert_eq_cons] using add_mem_coreSumset
        (hmemV x₁ (by simp)) (hmemV y₁' (by simp)) hinc)
    rcases hcp.threePairs q₁.1 q₁.2 q₂.1 q₂.2 q₃.1 q₃.2 hq1.1 hq1.2.1
      hq2.1 hq2.2.1 hq3.1 hq3.2.1
        hq1.2.2 hq2.2.2 hq3.2.2 x₁ y₁' x₂ y₂' x₃ y₃' hms hnot_inc1 with hok2 | hok3
    · exact Or.inl (by simpa [Multiset.insert_eq_cons] using
        add_mem_coreSumset (hmemV x₂ (by simp)) (hmemV y₂' (by simp)) hok2)
    · exact Or.inr (by simpa [Multiset.insert_eq_cons] using
        add_mem_coreSumset (hmemV x₃ (by simp)) (hmemV y₃' (by simp)) hok3)
  have hone_pair_core : pairs.length = 1 → LV.sum ∈ P_core := by
    intro hlen1
    rcases pairs with _ | ⟨q₁, _ | _⟩ <;> simp at hlen1
    have hq1 := hpairs_ok q₁ (by simp)
    simpa [LV] using add_mem_coreSumset hq1.1 hq1.2.1 hq1.2.2
  have hLS_notV : ∀ s ∈ LS, s ∉ V := fun s hs hsV =>
    (hLS_ok s hs).2 (mem_coreSumset_of_mem_V hcp hsV)
  have excludeMatch (a : H) (haσ : a ∈ σ) (hay₂ : Cost2 E₀ Q₁ r'₁ (y₂ -
    a)) : False := by
    rcases Multiset.mem_add.mp haσ with haV | haS
    · exact hcontraSingle y₂ hy₂Z a (hLV_sub a haV) r'₁ (by omega)
        (hay₂.up h0E₀ hQ₁Q₂ le_rfl)
    · have hy₂_eq : y₂ = a :=
        hiso y₂ hy₂S' a (hLS_ok a haS).1 (hay₂.up h0E₀ hQ₁Q₂ (by omega))
      let LS' := LS.erase a
      let σ' := LV + LS'
      have hσ'_card : σ'.card = 5 - k_s := by
        have hleft : LS'.card = k_s - 1 := Multiset.card_erase_of_mem haS
        have hks1 : 1 ≤ k_s := Multiset.card_pos_iff_exists_mem.mpr ⟨a, haS⟩
        simp only [σ', Multiset.card_add, hLV_card, hleft]; omega
      have hσ'_sub : ∀ b ∈ σ', b ∈ V ∪ S := fun b hb => by
        rcases Multiset.mem_add.mp hb with h | h
        · exact Finset.mem_union_left _ (hLV_sub b h)
        · exact Finset.mem_union_right _ (hLS_ok b (Multiset.mem_of_mem_erase h)).1
      have hcall2_err : Cost2 E₀ Q₁ r'₁ (x + y₁ - σ'.sum) := by
        have hsum_eq' : σ.sum = σ'.sum + a := by
          have hLS_eq : LS.sum = a + LS'.sum := by
            conv_lhs => rw [← Multiset.cons_erase haS]
            exact Multiset.sum_cons a LS'
          simp only [σ, σ', Multiset.sum_add, hLS_eq]; abel
        have heq : x + y₁ - σ'.sum = (x + y₁) + y₂ - σ.sum := by
          rw [hsum_eq', hy₂_eq]
          abel
        rw [heq]; exact hcall1_err.up h0E₀ hQQ₁ hr1
      rcases hCall2 σ' (by omega) hσ'_sub hcall2_err with
        hbad2 | ⟨b, hbσ', hby₁⟩ | ⟨w, hwσ', hwc, hwerr⟩
      · exact hy₁_noBad2 hbad2
      · rcases Multiset.mem_add.mp hbσ' with hbV | hbS
        · exact hcontraSingle y₁ hy₁Z b (hLV_sub b hbV) r'₂ (by omega) hby₁
        · have hy₁_eq : y₁ = b :=
            hiso y₁ hy₁S' b (hLS_ok b (Multiset.mem_of_mem_erase hbS)).1
            (hby₁.up h0E₀ Subset.rfl (by omega))
          apply hno_pair
          have hpair_le : (y₁ ::ₘ {y₂} : Multiset H) ≤ LS := by
            have hswap_ba : (b ::ₘ {a} : Multiset H) = a ::ₘ {b} :=
              Multiset.ext.mpr fun z => by
                simp only [Multiset.count_cons, Multiset.count_singleton]; ring
            rw [hy₁_eq, hy₂_eq, hswap_ba, ← Multiset.cons_erase haS]
            exact Multiset.cons_le_cons a (Multiset.singleton_le.mpr hbS)
          exact hpair_le.trans hLS_le_tri
      · by_cases hwV : ∀ u ∈ w, u ∈ V
        · by_cases hw1 : w.card ≤ 1
          · exact hcontraZ x hxZ w.sum (hsum_le1_core w hw1 hwV) r'₂ (by omega) hwerr
          · have hks1 : k_s = 1 := by
              have : 1 ≤ k_s := Multiset.card_pos_iff_exists_mem.mpr ⟨a, haS⟩; omega
            have hLS1 : LS.card = 1 := hks1
            have hLS'0 : LS' = 0 := Multiset.card_eq_zero.mp (by
              dsimp only [LS']; rw [Multiset.card_erase_of_mem haS, hLS1]; rfl)
            have hσ'LV : σ' = LV := by simp [σ', hLS'0]
            rw [hσ'LV] at hwσ' hcall2_err
            have hw2 : w.card = 2 := by omega
            have hrem2 : (LV - w).card = 2 := by
              rw [Multiset.card_sub hwσ', hLV_card]; omega
            rcases htwo_pair_split (by omega) w (LV - w) hw2 hrem2
                (add_tsub_cancel_of_le hwσ') with hwP | hremP
            · exact hcontraZ x hxZ w.sum hwP r'₂ (by omega) hwerr
            · have hy₁_err : Cost2 E₀ Q₂ (r'₁ + r'₂) (y₁ - (LV - w).sum) := by
                have heq : y₁ - (LV - w).sum = (x + y₁ - LV.sum) - (x - w.sum) := by
                  have hsum_w : w.sum + (LV - w).sum = LV.sum := by
                    rw [← Multiset.sum_add, add_tsub_cancel_of_le hwσ']
                  rw [← hsum_w]; abel
                rw [heq]; exact (hcall2_err.up h0E₀ hQ₁Q₂ le_rfl).minus hsymE₀ hwerr
              exact hcontraZ y₁ hy₁Z (LV - w).sum hremP (r'₁ + r'₂) (by omega) hy₁_err
        · push Not at hwV
          obtain ⟨s₀, hs₀w, hs₀nV⟩ := hwV
          have hs₀LS' : s₀ ∈ LS' :=
            (Multiset.mem_add.mp (Multiset.subset_of_le hwσ' hs₀w)).resolve_left
              fun h => hs₀nV (hLV_sub s₀ h)
          have hLS'_pos : 1 ≤ LS'.card := Multiset.card_pos_iff_exists_mem.mpr ⟨s₀,
            hs₀LS'⟩
          have hLS'_card : LS'.card = k_s - 1 := Multiset.card_erase_of_mem haS
          have hw_pos : 1 ≤ w.card := Multiset.card_pos_iff_exists_mem.mpr ⟨s₀, hs₀w⟩
          have hks2 : k_s = 2 := by omega
          obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp (by omega : w.card = 1)
          have hbs₀ : b = s₀ := by
            rw [hb] at hs₀w
            exact (Multiset.mem_singleton.mp hs₀w).symm
          rw [hb, hbs₀, Multiset.sum_singleton] at hwerr
          have hx_eq : x = s₀ :=
            hiso x hxS' s₀ (hLS_ok s₀ (Multiset.mem_of_mem_erase hs₀LS')).1
            (hwerr.up h0E₀ Subset.rfl (by omega))
          have hLS'_eq : LS' = {s₀} := by
            obtain ⟨c, hc⟩ := Multiset.card_eq_one.mp (by omega : LS'.card = 1)
            rw [hc] at hs₀LS'; rw [hc, Multiset.mem_singleton.mp hs₀LS']
          have hy₁_err : Cost2 E₀ Q₁ r'₁ (y₁ - LV.sum) := by
            have heq : y₁ - LV.sum = x + y₁ - σ'.sum := by
              simp only [σ', hLS'_eq, Multiset.sum_add, Multiset.sum_singleton, hx_eq]; abel
            rwa [heq]
          exact hcontraZ y₁ hy₁Z LV.sum (hone_pair_core (by omega)) r'₁ (by omega)
            (hy₁_err.up h0E₀ hQ₁Q₂ le_rfl)
  have excludeMiss (L₁ : Multiset H) (hL₁σ : L₁ ≤ σ)
      (hL₁card : L₁.card + 2 ≤ σ.card) (hL₁err : Cost2 E₀ Q₁ r'₁ ((x +
        y₁) - L₁.sum)) : False := by
    have hL₁_pos : 1 ≤ L₁.card := by
      by_contra hzero
      have he0 : L₁ = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [he0, Multiset.sum_zero, sub_zero] at hL₁err
      exact hxy₁_not hL₁err
    let L₁V := L₁.filter (· ∈ V); let L₁S := L₁.filter (· ∉ V)
    have hL₁_split : L₁ = L₁V + L₁S := (Multiset.filter_add_not (· ∈ V) L₁).symm
    have hL₁V_le : L₁V ≤ LV := by
      rw [Multiset.le_iff_count]; intro a
      by_cases haV : a ∈ V
      · have hleft := Multiset.le_iff_count.mp hL₁σ a
        have hzero : LS.count a = 0 := Multiset.count_eq_zero.mpr fun haS => hLS_notV a haS haV
        simp only [L₁V, Multiset.count_filter, haV, ↓reduceIte]
        simpa [σ, Multiset.count_add, hzero] using hleft
      · simp only [L₁V, Multiset.count_filter, haV, ↓reduceIte]; exact Nat.zero_le _
    have hL₁S_le : L₁S ≤ LS := by
      rw [Multiset.le_iff_count]; intro a
      by_cases haV : a ∈ V
      · simp only [L₁S, Multiset.count_filter, haV, not_true_eq_false, ↓reduceIte]
        exact Nat.zero_le _
      · have hleft := Multiset.le_iff_count.mp hL₁σ a
        have hzero : LV.count a = 0 := Multiset.count_eq_zero.mpr fun ha => haV (hLV_sub a ha)
        simp only [L₁S, Multiset.count_filter, haV, not_false_eq_true, ↓reduceIte]
        simpa [σ, Multiset.count_add, hzero] using hleft
    have hL₁_card_add : L₁V.card + L₁S.card = L₁.card := by
      rw [← Multiset.card_add, ← hL₁_split]
    have hm_le_ks : L₁S.card ≤ k_s := Multiset.card_le_card hL₁S_le
    have hL₁_sub : ∀ a ∈ L₁, a ∈ V ∪ S := fun a ha =>
      hσ_sub a (Multiset.subset_of_le hL₁σ ha)
    let L₂ := σ - L₁
    have hy₂_err : Cost2 E₀ Q₁ (2 * r'₁) (y₂ - L₂.sum) := by
      have hsum_12 : L₁.sum + L₂.sum = σ.sum := by
        rw [← Multiset.sum_add, add_tsub_cancel_of_le hL₁σ]
      have heq : y₂ - L₂.sum = ((x + y₁) + y₂ - σ.sum) - (x + y₁ - L₁.sum) := by
        rw [← hsum_12]; abel
      rw [heq, two_mul]
      exact (hcall1_err.up h0E₀ hQQ₁ hr1).minus hsymE₀ hL₁err
    by_cases hm0 : L₁S.card = 0
    · have hL₁V_all : ∀ a ∈ L₁, a ∈ V := fun a ha => by
        rw [hL₁_split] at ha
        rcases Multiset.mem_add.mp ha with h | h
        · exact (Multiset.mem_filter.mp h).2
        · rw [Multiset.card_eq_zero.mp hm0] at h; simp at h
      rcases hCall2 L₁ (by omega) hL₁_sub hL₁err with
        hbad2 | ⟨b, hbL₁, hby₁⟩ | ⟨w, hwL₁, hwc, hwerr⟩
      · exact hy₁_noBad2 hbad2
      · exact hcontraSingle y₁ hy₁Z b (hL₁V_all b hbL₁) r'₂ (by omega) hby₁
      · by_cases hw1 : w.card ≤ 1
        · exact hcontraZ x hxZ w.sum
            (hsum_le1_core w hw1 fun a ha => hL₁V_all a (Multiset.subset_of_le hwL₁ ha))
            r'₂ (by omega) hwerr
        · have hw2 : w.card = 2 := by omega
          have hks0 : k_s = 0 := by omega
          have hLS0 : LS = 0 := Multiset.card_eq_zero.mp hks0
          have hσLV : σ = LV := by simp [σ, hLS0]
          have hrem_w : (L₁ - w).card = 2 := by rw [Multiset.card_sub hwL₁]; omega
          have hL2c : L₂.card = 2 := by
            dsimp only [L₂]; rw [Multiset.card_sub hL₁σ, hσ_card]; omega
          have h3part : w + (L₁ - w) + L₂ = LV := by
            rw [add_tsub_cancel_of_le hwL₁, ← hσLV]; exact add_tsub_cancel_of_le hL₁σ
          have hw_notP : w.sum ∉ P_core := fun hwP =>
            hcontraZ x hxZ w.sum hwP r'₂ (by omega) hwerr
          rcases hthree_pair_split (by omega) w (L₁ - w) L₂ hw2 hrem_w hL2c h3part hw_notP with
            h1wP | hL2P
          · have hy₁_err : Cost2 E₀ Q₂ (r'₁ + r'₂) (y₁ - (L₁ - w).sum) := by
              have hsum_w : w.sum + (L₁ - w).sum = L₁.sum := by
                rw [← Multiset.sum_add, add_tsub_cancel_of_le hwL₁]
              have heq : y₁ - (L₁ - w).sum = (x + y₁ - L₁.sum) - (x - w.sum) := by
                rw [← hsum_w]; abel
              rw [heq]; exact (hL₁err.up h0E₀ hQ₁Q₂ le_rfl).minus hsymE₀ hwerr
            exact hcontraZ y₁ hy₁Z (L₁ - w).sum h1wP (r'₁ + r'₂) (by omega) hy₁_err
          · exact hcontraZ y₂ hy₂Z L₂.sum hL2P (2 * r'₁) (by omega)
              (hy₂_err.up h0E₀ hQ₁Q₂ le_rfl)
    · by_cases hm1 : L₁S.card = 1
      · obtain ⟨s₀, hs₀_eq⟩ := Multiset.card_eq_one.mp hm1
        have hs₀LS : s₀ ∈ LS :=
          Multiset.subset_of_le hL₁S_le (hs₀_eq ▸ Multiset.mem_singleton_self s₀)
        have hs₀S : s₀ ∈ S := (hLS_ok s₀ hs₀LS).1
        have hL₁V_core : L₁V.sum ∈ P_core := by
          by_cases hle1 : L₁V.card ≤ 1
          · exact hsum_le1_core L₁V hle1 fun a ha => (Multiset.mem_filter.mp ha).2
          · have hL1V2 : L₁V.card = 2 := by omega
            have hks1 : k_s = 1 := by omega
            have hLS_eq : L₁S = LS := Multiset.eq_of_le_of_card_le hL₁S_le (by omega)
            have hL₂_eq : L₂ = LV - L₁V := by
              rw [Multiset.ext]; intro a
              have hleft : L₂ = LV + LS - (L₁V + LS) := by
                dsimp only [L₂, σ]
                rw [hL₁_split, hLS_eq]
              simp only [hleft, Multiset.count_sub, Multiset.count_add]; omega
            have hL₂c2 : L₂.card = 2 := by
              rw [hL₂_eq, Multiset.card_sub hL₁V_le, hLV_card]
              omega
            have hadd2 : L₁V + L₂ =
              LV := by rw [hL₂_eq]; exact add_tsub_cancel_of_le hL₁V_le
            rcases htwo_pair_split (by omega) L₁V L₂ hL1V2 hL₂c2 hadd2 with hok | hL2P
            · exact hok
            · exact (hcontraZ y₂ hy₂Z L₂.sum hL2P (2 * r'₁) (by omega)
                (hy₂_err.up h0E₀ hQ₁Q₂ le_rfl)).elim
        rcases hCall2 L₁ (by omega) hL₁_sub hL₁err with
          hbad2 | ⟨b, hbL₁, hby₁⟩ | ⟨w, hwL₁, hwc, hwerr⟩
        · exact hy₁_noBad2 hbad2
        · rw [hL₁_split] at hbL₁
          rcases Multiset.mem_add.mp hbL₁ with hbV | hbS
          · exact hcontraSingle y₁ hy₁Z b (Multiset.mem_filter.mp hbV).2 r'₂
              (by omega) hby₁
          · rw [hs₀_eq, Multiset.mem_singleton] at hbS; subst b
            have hy₁_eq : y₁ = s₀ :=
              hiso y₁ hy₁S' s₀ hs₀S (hby₁.up h0E₀ Subset.rfl (by omega))
            have hx_err : Cost2 E₀ Q₁ r'₁ (x - L₁V.sum) := by
              have heq : x - L₁V.sum = x + y₁ - L₁.sum := by
                rw [hL₁_split, hs₀_eq, Multiset.sum_add, Multiset.sum_singleton, hy₁_eq]; abel
              rwa [heq]
            exact hcontraZ x hxZ L₁V.sum hL₁V_core r'₁ (by omega)
              (hx_err.up h0E₀ hQ₁Q₂ le_rfl)
        · by_cases hwV : ∀ u ∈ w, u ∈ V
          · exact hcontraZ x hxZ w.sum (hsum_le1_core w (by omega) hwV) r'₂ (by omega) hwerr
          · push Not at hwV
            obtain ⟨u, huw, hunV⟩ := hwV
            have hu_eq : u = s₀ := by
              have huL₁ := Multiset.subset_of_le hwL₁ huw
              rw [hL₁_split] at huL₁
              rcases Multiset.mem_add.mp huL₁ with h | h
              · exact (hunV (Multiset.mem_filter.mp h).2).elim
              · exact Multiset.mem_singleton.mp (hs₀_eq ▸ h)
            subst u
            have hw1 : w.card = 1 := by
              have : 1 ≤ w.card := Multiset.card_pos_iff_exists_mem.mpr ⟨s₀, huw⟩; omega
            obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp hw1
            have hbs₀ : b = s₀ := by rw [hb] at huw; exact (Multiset.mem_singleton.mp huw).symm
            rw [hb, hbs₀, Multiset.sum_singleton] at hwerr
            have hx_eq : x = s₀ := hiso x hxS' s₀ hs₀S (hwerr.up h0E₀ Subset.rfl (by omega))
            have hy₁_err : Cost2 E₀ Q₁ r'₁ (y₁ - L₁V.sum) := by
              have heq : y₁ - L₁V.sum = x + y₁ - L₁.sum := by
                rw [hL₁_split, hs₀_eq, Multiset.sum_add, Multiset.sum_singleton, hx_eq]; abel
              rwa [heq]
            exact hcontraZ y₁ hy₁Z L₁V.sum hL₁V_core r'₁ (by omega)
              (hy₁_err.up h0E₀ hQ₁Q₂ le_rfl)
      · have hks2 : k_s = 2 := by omega
        have hL₁V0 : L₁V = 0 := Multiset.card_eq_zero.mp (by omega)
        have hLS_eq : L₁S = LS := Multiset.eq_of_le_of_card_le hL₁S_le (by omega)
        have hL₁_eq : L₁ = LS := by rw [hL₁_split, hL₁V0, zero_add, hLS_eq]
        have hL₂_eq : L₂ = LV := by
          dsimp only [L₂, σ]; rw [hL₁_eq]; exact add_tsub_cancel_right LV LS
        rw [hL₂_eq] at hy₂_err
        exact hcontraZ y₂ hy₂Z LV.sum (hone_pair_core (by omega)) (2 * r'₁) (by omega)
          (hy₂_err.up h0E₀ hQ₁Q₂ le_rfl)
  rcases hCall1 σ (by omega) hσ_sub hcall1_err with
    hbad1 | ⟨a, haσ, hay₂⟩ | ⟨L₁, hL₁σ, hL₁card, hL₁err⟩
  · exact hbad1
  · exact (excludeMatch a haσ hay₂).elim
  · exact (excludeMiss L₁ hL₁σ hL₁card hL₁err).elim

/-- Two-pool unabsorbed count bound for one split-core round. -/
theorem twoPool_unabsorbed_card_le
    {V S S' E₀ Q Q₁ Q₂ : Finset H} {InCore : H → H → Prop} [DecidableRel InCore]
    (hcp : CorePairProp V InCore)
    (h0E₀ : (0 : H) ∈ E₀) (hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀)
    {r₁ r'₁ r'₂ m₁ m₂ : ℕ}
    (hS'S : S' ⊆ S) (hQQ₁ : Q ⊆ Q₁) (hQ₁Q₂ : Q₁ ⊆ Q₂)
    (hr1 : r₁ ≤ r'₁) (hr'₁_eq : 2 * r₁ + 6 + 1 ≤ r'₁) (hr'₂_eq :
      2 * r'₁ + 5 + 1 ≤ r'₂)
    (hiso : ∀ x ∈ S', ∀ y ∈ S, Cost2 E₀ Q₂ (10 * r'₂) (x - y) → x = y)
    (hproj : ∀ x ∈ S', ∀ y₁ ∈ S', ∀ y₂ ∈ S',
      ∃ r₀ r₁' r₂' : H, r₀ ∈ coreSumset V InCore ∪ S ∧
        r₁' ∈ coreSumset V InCore ∪ S ∧
        r₂' ∈ coreSumset V InCore ∪ S ∧
        (r₀ ::ₘ r₁' ::ₘ {r₂'} : Multiset H) ≠ (x ::ₘ y₁ ::ₘ {y₂} :
          Multiset H) ∧
        Cost2 E₀ Q r₁ ((x + y₁ + y₂) - (r₀ + r₁' + r₂')))
    (hM1 : ∀ x ∈ S', ∀ y₁ ∈ S', ∀ n ≤ 6,
      Matches 6 (V ∪ S) E₀ Q Q₁ r₁ m₁ n (x + y₁))
    (hM2 : ∀ x ∈ S', ∀ n ≤ 5,
      Matches 5 (V ∪ S) E₀ Q₁ Q₂ r'₁ m₂ n x) :
    (S' \ (coreSumset V InCore + cost2Ball E₀ Q₂ (10 * r'₂))).card ≤
      7 * (2 * m₁ + 1) ^ 6 + 6 * (2 * m₂ + 1) ^ 5 + 1 := by
  classical
  let P_core := coreSumset V InCore
  let Z := S' \ (P_core + cost2Ball E₀ Q₂ (10 * r'₂))
  by_cases hZ0 : Z = ∅
  · change Z.card ≤ _; rw [hZ0]; simp
  obtain ⟨x, hxZ⟩ := Finset.nonempty_iff_ne_empty.mpr hZ0
  have hxS' : x ∈ S' := (Finset.mem_sdiff.mp hxZ).1
  have hsep_r'₂ : ∀ a ∈ Z, ∀ b ∈ Z, Cost2 E₀ Q₂ (2 * r'₂) (a - b) → a = b :=
    fun a ha b hb h => hiso a (Finset.mem_sdiff.mp ha).1 b (hS'S (Finset.mem_sdiff.mp hb).1)
      (h.up h0E₀ Subset.rfl (by omega))
  have hsep_r'₁ : ∀ a ∈ Z, ∀ b ∈ Z, Cost2 E₀ Q₁ (2 * r'₁) (a - b) → a = b :=
    fun a ha b hb h => hiso a (Finset.mem_sdiff.mp ha).1 b (hS'S (Finset.mem_sdiff.mp hb).1)
      (h.up h0E₀ hQ₁Q₂ (by omega))
  have hM2x : ∀ n : Fin 6, ∃ X : Finset H, X.card ≤ (2 * m₂ + 1) ^ n.val ∧
      ∀ y ∈ V ∪ S, ∀ s : Multiset H, s.card = n.val → (∀ a ∈ s, a ∈ V ∪ S) →
        Cost2 E₀ Q₁ r'₁ (x + y - s.sum) →
        (∃ a ∈ X, Cost2 E₀ Q₂ (2 * r'₁ + 5 + 1) (y - a)) ∨
        (∃ a ∈ s, Cost2 E₀ Q₂ (2 * r'₁ + 5 + 1) (y - a)) ∨
        (∃ w ≤ s, w.card + 2 ≤ n.val ∧ Cost2 E₀ Q₂ (2 * r'₁ + 5 + 1) (x - w.sum)) :=
    fun n => hM2 x hxS' n.val (by omega)
  choose X2 hX2card hX2use using hM2x
  let Bad2 : Finset H := Finset.univ.biUnion X2
  have hBad2_card : Bad2.card ≤ 6 * (2 * m₂ + 1) ^ 5 := by
    calc Bad2.card ≤ ∑ n : Fin 6, (X2 n).card := Finset.card_biUnion_le
      _ ≤ ∑ _n : Fin 6, (2 * m₂ + 1) ^ 5 := Finset.sum_le_sum fun n _ =>
          (hX2card n).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ = 6 * (2 * m₂ + 1) ^ 5 := by simp
  let Z_good1 := Z.filter fun y₁ =>
    (¬ ∃ a ∈ Bad2, Cost2 E₀ Q₂ r'₂ (y₁ - a)) ∧ ¬ Cost2 E₀ Q₁ r'₁ (x + y₁)
  by_cases hZg1 : Z_good1 = ∅
  · have hcovZ : Z ⊆ (Z.filter fun y₁ => ∃ a ∈ Bad2, Cost2 E₀ Q₂ r'₂ (y₁ - a)) ∪
        (Z.filter fun y₁ => Cost2 E₀ Q₁ r'₁ (x + y₁)) := by
      intro y₁ hy₁; by_contra hnot
      have hmem : y₁ ∈ Z_good1 := Finset.mem_filter.mpr ⟨hy₁,
        fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy₁, h⟩)),
        fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy₁, h⟩))⟩
      rw [hZg1] at hmem; exact Finset.notMem_empty _ hmem
    have hcard1 := twoPool_card_near_exceptional_le hsymE₀ hsep_r'₂ (Bad := Bad2)
    have hcard2 : (Z.filter fun y₁ => Cost2 E₀ Q₁ r'₁ (x + y₁)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨haZ, hxa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbZ, hxb⟩ := Finset.mem_filter.mp hb
      have hsub := hxa.minus hsymE₀ hxb
      rw [show x + a - (x + b) = a - b by abel, ← two_mul] at hsub
      exact hsep_r'₁ a haZ b hbZ hsub
    change Z.card ≤ _
    calc Z.card ≤ ((Z.filter fun y₁ => ∃ a ∈ Bad2, Cost2 E₀ Q₂ r'₂ (y₁ - a)) ∪
            (Z.filter fun y₁ => Cost2 E₀ Q₁ r'₁ (x + y₁))).card :=
              Finset.card_le_card hcovZ
      _ ≤ (Z.filter fun y₁ => ∃ a ∈ Bad2, Cost2 E₀ Q₂ r'₂ (y₁ - a)).card +
            (Z.filter fun y₁ => Cost2 E₀ Q₁ r'₁ (x + y₁)).card := Finset.card_union_le _ _
      _ ≤ Bad2.card + 1 := Nat.add_le_add hcard1 hcard2
      _ ≤ 6 * (2 * m₂ + 1) ^ 5 + 1 := Nat.add_le_add_right hBad2_card 1
      _ ≤ 7 * (2 * m₁ + 1) ^ 6 + 6 * (2 * m₂ + 1) ^ 5 + 1 := by omega
  obtain ⟨y₁, hy₁_g⟩ := Finset.nonempty_iff_ne_empty.mpr hZg1
  obtain ⟨hy₁Z, hy₁_noBad2, hxy₁_not⟩ := Finset.mem_filter.mp hy₁_g
  have hy₁S' : y₁ ∈ S' := (Finset.mem_sdiff.mp hy₁Z).1
  have hM1xy : ∀ n : Fin 7, ∃ X : Finset H, X.card ≤ (2 * m₁ + 1) ^ n.val ∧
      ∀ y ∈ V ∪ S, ∀ s : Multiset H, s.card = n.val → (∀ a ∈ s, a ∈ V ∪ S) →
        Cost2 E₀ Q r₁ ((x + y₁) + y - s.sum) →
        (∃ a ∈ X, Cost2 E₀ Q₁ (2 * r₁ + 6 + 1) (y - a)) ∨
        (∃ a ∈ s, Cost2 E₀ Q₁ (2 * r₁ + 6 + 1) (y - a)) ∨
        (∃ w ≤ s, w.card + 2 ≤ n.val ∧
          Cost2 E₀ Q₁ (2 * r₁ + 6 + 1) ((x + y₁) - w.sum)) :=
    fun n => hM1 x hxS' y₁ hy₁S' n.val (by omega)
  choose X1 hX1card hX1use using hM1xy
  let Bad1 : Finset H := Finset.univ.biUnion X1
  have hBad1_card : Bad1.card ≤ 7 * (2 * m₁ + 1) ^ 6 := by
    calc Bad1.card ≤ ∑ n : Fin 7, (X1 n).card := Finset.card_biUnion_le
      _ ≤ ∑ _n : Fin 7, (2 * m₁ + 1) ^ 6 := Finset.sum_le_sum fun n _ =>
          (hX1card n).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ = 7 * (2 * m₁ + 1) ^ 6 := by simp
  have hall_bad1 : Z ⊆ Z.filter fun y₂ => ∃ a ∈ Bad1, Cost2 E₀ Q₁ r'₁ (y₂ - a) := by
    intro y₂ hy₂Z
    have hy₂S' : y₂ ∈ S' := (Finset.mem_sdiff.mp hy₂Z).1
    refine Finset.mem_filter.mpr ⟨hy₂Z, unabsorbed_mem_two_pool_exceptions hcp h0E₀ hsymE₀
      hQQ₁ hQ₁Q₂ hr1 (by omega) hiso hxZ hy₁Z hy₂Z hy₁_noBad2 hxy₁_not
      (hproj x hxS' y₁ hy₁S' y₂ hy₂S') (fun s hs hsub herr =>
        ?_) (fun s hs hsub herr => ?_)⟩
    · have hlt : s.card < 7 := by omega
      rcases hX1use ⟨s.card,
        hlt⟩ y₂ (Finset.mem_union_right _ (hS'S hy₂S')) s rfl hsub herr with
        ⟨a, haX, hay⟩ | ⟨a, haS, hay⟩ | ⟨w, hw, hwc, hwe⟩
      · exact Or.inl ⟨a, Finset.mem_biUnion.mpr ⟨⟨s.card, hlt⟩, Finset.mem_univ _, haX⟩,
          hay.up h0E₀ Subset.rfl hr'₁_eq⟩
      · exact Or.inr (Or.inl ⟨a, haS, hay.up h0E₀ Subset.rfl hr'₁_eq⟩)
      · exact Or.inr (Or.inr ⟨w, hw, hwc, hwe.up h0E₀ Subset.rfl hr'₁_eq⟩)
    · have hlt : s.card < 6 := by omega
      rcases hX2use ⟨s.card,
        hlt⟩ y₁ (Finset.mem_union_right _ (hS'S hy₁S')) s rfl hsub herr with
        ⟨a, haX, hay⟩ | ⟨a, haS, hay⟩ | ⟨w, hw, hwc, hwe⟩
      · exact Or.inl ⟨a, Finset.mem_biUnion.mpr ⟨⟨s.card, hlt⟩, Finset.mem_univ _, haX⟩,
          hay.up h0E₀ Subset.rfl hr'₂_eq⟩
      · exact Or.inr (Or.inl ⟨a, haS, hay.up h0E₀ Subset.rfl hr'₂_eq⟩)
      · exact Or.inr (Or.inr ⟨w, hw, hwc, hwe.up h0E₀ Subset.rfl hr'₂_eq⟩)
  change Z.card ≤ _
  calc Z.card ≤ (Z.filter fun y₂ => ∃ a ∈ Bad1, Cost2 E₀ Q₁ r'₁ (y₂ - a)).card :=
        Finset.card_le_card hall_bad1
    _ ≤ Bad1.card := twoPool_card_near_exceptional_le hsymE₀ hsep_r'₁
    _ ≤ 7 * (2 * m₁ + 1) ^ 6 := hBad1_card
    _ ≤ 7 * (2 * m₁ + 1) ^ 6 + 6 * (2 * m₂ + 1) ^ 5 + 1 := by omega

end

/-! ### Iterated two-pool constant-radius split-core absorption -/

section TwoPoolIterated

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

private lemma absorb_two_pools
    {A V S₀ E₀ P₀ : Finset H} {InCore : H → H → Prop} [DecidableRel InCore]
    (hcp : CorePairProp V InCore) (hunif : Uniform A 3 2)
    (h0E₀ : (0 : H) ∈ E₀) (hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀)
    {c d q M_end r₀ : ℕ} (hc : 0 < c) (hd : 0 < d) (hr₀ : 1 ≤ r₀)
    (hMend : 4 * (7 * (2 * (7 * d ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d ^ 6) + 1) ^ 5 + 1) ≤ M_end)
    (hVS_cd : (V ∪ S₀).card ≤ c * d)
    (hVS_q : (V ∪ S₀).card ^ 11 * d ^ 7 < 4 ^ q)
    (hcov : A ⊆ (coreSumset V InCore ∪ S₀) + cost2Ball E₀ P₀ r₀)
    (hnoBox0 : ∀ (U : Fin 3 → Finset H) (x : Fin 3 → H),
      (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + cost2Ball E₀ P₀ r₀) →
      ¬ ClosedBox U) :
    ∃ (S_next Q₂ : Finset H) (r_next : ℕ),
      S_next ⊆ S₀ ∧ P₀ ⊆ Q₂ ∧ r₀ ≤ r_next ∧
      Q₂.card ≤ P₀.card + 26 * q * c ∧
      r_next ≤ 1000 * r₀ ∧
      A ⊆ (coreSumset V InCore ∪ S_next) + cost2Ball E₀ Q₂ r_next ∧
      (S_next.card ≤ M_end ∨ 8 * S_next.card ≤ 7 * S₀.card) := by
  classical
  obtain ⟨S₁, hS₁_def⟩ : ∃ S₁ : Finset H,
      S₁ = S₀.filter fun x => (A ∩ ({x} + cost2Ball E₀ P₀ r₀)).Nonempty := ⟨_, rfl⟩
  have hS₁_sub : S₁ ⊆ S₀ := hS₁_def ▸ Finset.filter_subset _ _
  have hS₁_fib : ∀ x ∈ S₁, (A ∩ ({x} + cost2Ball E₀ P₀ r₀)).Nonempty := by
    intro x hx; rw [hS₁_def] at hx; exact (Finset.mem_filter.mp hx).2
  have hcov₁ : A ⊆ (coreSumset V InCore ∪ S₁) + cost2Ball E₀ P₀ r₀ := by
    intro a ha
    obtain ⟨r, hr, e, he, hsum⟩ := Finset.mem_add.mp (hcov ha)
    rcases Finset.mem_union.mp hr with hrC | hrS
    · exact Finset.mem_add.mpr ⟨r, Finset.mem_union_left _ hrC, e, he, hsum⟩
    · have hrS₁ : r ∈ S₁ := hS₁_def ▸ Finset.mem_filter.mpr ⟨hrS,
        ⟨a, Finset.mem_inter.mpr
        ⟨ha, Finset.mem_add.mpr ⟨r, Finset.mem_singleton_self r, e, he, hsum⟩⟩⟩⟩
      exact Finset.mem_add.mpr ⟨r, Finset.mem_union_right _ hrS₁, e, he, hsum⟩
  by_cases hdone : S₁.card ≤ M_end
  · exact ⟨S₁, P₀, r₀, hS₁_sub, Subset.rfl, le_rfl,
      Nat.le_add_right _ _, by omega, hcov₁,
      Or.inl hdone⟩
  push Not at hdone
  obtain ⟨W, hW_def⟩ : ∃ W : Finset H, W = V ∪ S₁ := ⟨_, rfl⟩
  have h0W : (0 : H) ∈ W := hW_def ▸ Finset.mem_union_left _ hcp.h0V
  have hW_sub : W ⊆ V ∪ S₀ := hW_def ▸ Finset.union_subset_union_right hS₁_sub
  have hW_cd : W.card ≤ c * d := (Finset.card_le_card hW_sub).trans hVS_cd
  have hW_le : W.card ≤ (V ∪ S₀).card := Finset.card_le_card hW_sub
  have hS1W : S₁ ⊆ W := hW_def ▸ Finset.subset_union_right
  have hns : ∀ n : ℕ, (n • W).card ≤ W.card ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [succ_nsmul, pow_succ]
      exact Finset.card_add_le.trans (Nat.mul_le_mul_right _ ihn)
  have hq1 : ((S₁ + S₁) - (6 : ℕ) • W).card * d ^ 7 < 4 ^ q := by
    have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨0, h0W⟩
    have hcardS₁_le' : (S₁ + S₁).card ≤ W.card ^ 2 := by
      calc (S₁ + S₁).card ≤ S₁.card * S₁.card := Finset.card_add_le
        _ ≤ W.card * W.card :=
          Nat.mul_le_mul (Finset.card_le_card hS1W) (Finset.card_le_card hS1W)
        _ = W.card ^ 2 := (sq W.card).symm
    have hcardS₁_le : ((S₁ + S₁) - (6 : ℕ) • W).card ≤ W.card ^ 11 := by
      calc ((S₁ + S₁) - (6 : ℕ) • W).card ≤ (S₁ + S₁).card * ((6 : ℕ) • W).card :=
            Finset.card_sub_le
        _ ≤ W.card ^ 2 * W.card ^ 6 := Nat.mul_le_mul hcardS₁_le' (hns 6)
        _ = W.card ^ 8 := (pow_add W.card 2 6).symm
        _ ≤ W.card ^ 11 := Nat.pow_le_pow_right hWpos (by decide)
    exact (Nat.mul_le_mul_right _ (hcardS₁_le.trans (Nat.pow_le_pow_left
      hW_le 11))).trans_lt hVS_q
  obtain ⟨D₁, hD₁_card, hM1_raw⟩ :=
    matching 6 W (S₁ + S₁) E₀ P₀ h0E₀ hsymE₀ h0W hW_cd hc hd hq1 (r := 6 * r₀)
  obtain ⟨Q₁, hQ₁_def⟩ : ∃ Q₁ : Finset H, Q₁ = P₀ ∪ D₁ := ⟨_, rfl⟩
  obtain ⟨r'₁, hr'₁_def⟩ : ∃ r'₁ : ℕ, r'₁ = 2 * (6 * r₀) + 6 + 1 := ⟨_, rfl⟩
  have hq2 : (S₁ - (5 : ℕ) • W).card * d ^ 6 < 4 ^ q := by
    have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨0, h0W⟩
    have hcardS₁_le : (S₁ - (5 : ℕ) • W).card ≤ W.card ^ 11 := by
      calc (S₁ - (5 : ℕ) • W).card ≤ S₁.card * ((5 : ℕ) • W).card :=
        Finset.card_sub_le
        _ ≤ W.card * W.card ^ 5 := Nat.mul_le_mul (Finset.card_le_card hS1W) (hns 5)
        _ = W.card ^ 6 := (pow_succ' W.card 5).symm
        _ ≤ W.card ^ 11 := Nat.pow_le_pow_right hWpos (by decide)
    exact (Nat.mul_le_mul (hcardS₁_le.trans (Nat.pow_le_pow_left hW_le 11))
      (Nat.pow_le_pow_right hd (by decide))).trans_lt hVS_q
  obtain ⟨D₂, hD₂_card, hM2_raw⟩ :=
    matching 5 W S₁ E₀ Q₁ h0E₀ hsymE₀ h0W hW_cd hc hd hq2 (r := r'₁)
  obtain ⟨Q₂, hQ₂_def⟩ : ∃ Q₂ : Finset H, Q₂ = Q₁ ∪ D₂ := ⟨_, rfl⟩
  obtain ⟨r'₂, hr'₂_def⟩ : ∃ r'₂ : ℕ, r'₂ = 2 * r'₁ + 5 + 1 := ⟨_, rfl⟩
  have hP₀Q₁ : P₀ ⊆ Q₁ := hQ₁_def ▸ Finset.subset_union_left
  have hQ₁Q₂ : Q₁ ⊆ Q₂ := hQ₂_def ▸ Finset.subset_union_left
  have hP₀Q₂ : P₀ ⊆ Q₂ := hP₀Q₁.trans hQ₁Q₂
  have hQ₂_card : Q₂.card ≤ P₀.card + 26 * q * c := by
    have hcardQ₂_le : Q₂.card ≤ P₀.card + D₁.card + D₂.card := by
      rw [hQ₂_def, hQ₁_def]
      exact (Finset.card_union_le (P₀ ∪ D₁) D₂).trans
        (Nat.add_le_add_right (Finset.card_union_le P₀ D₁) D₂.card)
    calc Q₂.card ≤ P₀.card + D₁.card + D₂.card := hcardQ₂_le
      _ ≤ P₀.card + (7 * (q * (2 * c))) + (6 * (q * (2 * c))) :=
          Nat.add_le_add (Nat.add_le_add_left hD₁_card _) hD₂_card
      _ = P₀.card + 26 * q * c := by ring
  obtain ⟨B_iso, hB_iso_def⟩ : ∃ B_iso : Finset H,
    B_iso = cost2Ball E₀ Q₂ (10 * r'₂) := ⟨_, rfl⟩
  obtain ⟨excluded, hP_bad_def⟩ : ∃ excluded : Finset H,
      excluded = S₁.filter fun x => ∃ y ∈ S₁, y ≠ x ∧ x - y ∈ B_iso := ⟨_, rfl⟩
  have hP_bad_sub : excluded ⊆ S₁ := hP_bad_def ▸ Finset.filter_subset _ _
  have hS₁S₀_card : S₁.card ≤ S₀.card := Finset.card_le_card hS₁_sub
  by_cases hiso_bad : S₁.card < 4 * excluded.card
  · have h0B : (0 : H) ∈ B_iso := hB_iso_def ▸ zero_mem_cost2Ball h0E₀ Q₂ (10 * r'₂)
    have hnegB : -B_iso = B_iso := hB_iso_def ▸ neg_cost2Ball hsymE₀ (10 * r'₂)
    obtain ⟨S_next, hSnS₁, _, _, hSn_cov, hPbad_shrink⟩ :=
      exists_separated_net_shrink S₁ B_iso ∅ h0B hnegB
        (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim)
    refine ⟨S_next, Q₂, r₀ + 20 * r'₂, hSnS₁.trans hS₁_sub,
      hP₀Q₂, Nat.le_add_right _ _,
      hQ₂_card, by omega, ?_, Or.inr ?_⟩
    · intro a ha
      obtain ⟨r, hr, e, he, hsum⟩ := Finset.mem_add.mp (hcov₁ ha)
      rcases Finset.mem_union.mp hr with hrC | hrS₁
      · exact Finset.mem_add.mpr ⟨r, Finset.mem_union_left _ hrC, e,
          Cost2.up h0E₀ he hP₀Q₂ (Nat.le_add_right _ _), hsum⟩
      · obtain ⟨u, huSn, hru⟩ := hSn_cov r hrS₁
        have hru' : Cost2 E₀ Q₂ (20 * r'₂) (r - u) := by
          have hsub := two_nsmul_cost2Ball_subset E₀ Q₂ (10 * r'₂)
          rw [show 2 * (10 * r'₂) = 20 * r'₂ by ring] at hsub
          exact hsub (hB_iso_def ▸ hru)
        refine Finset.mem_add.mpr ⟨u, Finset.mem_union_right _ huSn, (r - u) + e, ?_, ?_⟩
        · rw [add_comm r₀]
          exact hru'.plus (Cost2.up h0E₀ he hP₀Q₂ le_rfl)
        · rw [← hsum]; abel
    · have hdiff := Finset.card_sdiff_add_card_eq_card hSnS₁
      have hPb : excluded.card ≤ 2 * (S₁ \ S_next).card := by rwa [hP_bad_def]
      omega
  · push Not at hiso_bad
    obtain ⟨S', hS'_def⟩ : ∃ S' : Finset H, S' = S₁ \ excluded := ⟨_, rfl⟩
    have hS'S₁ : S' ⊆ S₁ := hS'_def ▸ Finset.sdiff_subset
    have hiso' : ∀ x ∈ S', ∀ y ∈ S₁, Cost2 E₀ Q₂ (10 * r'₂) (x - y) → x = y := by
      intro x hx y hy hxy
      by_contra hne
      rw [hS'_def] at hx
      exact (Finset.mem_sdiff.mp hx).2 (hP_bad_def ▸ Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hx).1, y, hy, Ne.symm hne, hB_iso_def ▸ hxy⟩)
    have hproj : ∀ x ∈ S', ∀ y₁ ∈ S', ∀ y₂ ∈ S',
        ∃ r₀' r₁' r₂' : H, r₀' ∈ coreSumset V InCore ∪ S₁ ∧
          r₁' ∈ coreSumset V InCore ∪ S₁ ∧ r₂' ∈ coreSumset V InCore ∪ S₁ ∧
          (r₀' ::ₘ r₁' ::ₘ {r₂'} : Multiset H) ≠ (x ::ₘ y₁ ::ₘ {y₂} :
            Multiset H) ∧
          Cost2 E₀ P₀ (6 * r₀) ((x + y₁ + y₂) - (r₀' + r₁' + r₂')) :=
      fun x hx y₁ hy₁ y₂ hy₂ => proj_constant_radius_twoPool hsymE₀ hunif hcov₁ hnoBox0
        (hS₁_fib x (hS'S₁ hx)) (hS₁_fib y₁ (hS'S₁ hy₁)) (hS₁_fib y₂ (hS'S₁ hy₂))
    obtain ⟨Z, hZ_def⟩ : ∃ Z : Finset H,
        Z = S' \ (coreSumset V InCore + cost2Ball E₀ Q₂ (10 * r'₂)) := ⟨_, rfl⟩
    have hZ_sub : Z ⊆ S' := hZ_def ▸ Finset.sdiff_subset
    have hZ_card : Z.card ≤ 7 * (2 * (7 * d ^ 7) + 1) ^ 6 + 6 * (2 * (6 *
      d ^ 6) + 1) ^ 5 + 1 := by
      rw [hZ_def]
      exact twoPool_unabsorbed_card_le (r₁ := 6 * r₀) (r'₁ := r'₁) (r'₂ := r'₂)
        hcp h0E₀ hsymE₀ hS'S₁ hP₀Q₁ hQ₁Q₂
        (by omega) (by omega) (by omega) hiso' hproj
        (fun x hx y₁ hy₁ n hn => by
          rw [← hW_def, hQ₁_def]
          exact hM1_raw (x + y₁) (Finset.add_mem_add (hS'S₁ hx) (hS'S₁ hy₁)) n hn)
        (fun x hx n hn => by
          rw [← hW_def, hQ₂_def]
          exact hM2_raw x (hS'S₁ hx) n hn)
    obtain ⟨S_next, hSn_def⟩ : ∃ S_next : Finset H, S_next = excluded ∪ Z := ⟨_, rfl⟩
    have hSnS₁ : S_next ⊆ S₁ :=
      hSn_def ▸ Finset.union_subset hP_bad_sub (hZ_sub.trans hS'S₁)
    refine ⟨S_next, Q₂, r₀ + 10 * r'₂, hSnS₁.trans hS₁_sub,
      hP₀Q₂, Nat.le_add_right _ _,
      hQ₂_card, by omega, ?_, Or.inr ?_⟩
    · intro a ha
      obtain ⟨r, hr, e, he, hsum⟩ := Finset.mem_add.mp (hcov₁ ha)
      rcases Finset.mem_union.mp hr with hrC | hrS₁
      · exact Finset.mem_add.mpr ⟨r, Finset.mem_union_left _ hrC, e,
          Cost2.up h0E₀ he hP₀Q₂ (Nat.le_add_right _ _), hsum⟩
      · by_cases hrP : r ∈ excluded
        · exact Finset.mem_add.mpr ⟨r,
            Finset.mem_union_right _ (hSn_def ▸ Finset.mem_union_left _ hrP),
            e, Cost2.up h0E₀ he hP₀Q₂ (Nat.le_add_right _ _), hsum⟩
        · have hrS' : r ∈ S' := hS'_def ▸ Finset.mem_sdiff.mpr ⟨hrS₁, hrP⟩
          by_cases hrZ : r ∈ Z
          · exact Finset.mem_add.mpr ⟨r,
              Finset.mem_union_right _ (hSn_def ▸ Finset.mem_union_right _ hrZ),
              e, Cost2.up h0E₀ he hP₀Q₂ (Nat.le_add_right _ _), hsum⟩
          · have hrCore : r ∈ coreSumset V InCore + cost2Ball E₀ Q₂ (10 * r'₂) := by
              by_contra hnot; exact hrZ (hZ_def ▸ Finset.mem_sdiff.mpr ⟨hrS', hnot⟩)
            obtain ⟨p, hpC, e', he', hpe⟩ := Finset.mem_add.mp hrCore
            refine Finset.mem_add.mpr ⟨p, Finset.mem_union_left _ hpC, e' + e, ?_, ?_⟩
            · rw [add_comm r₀]
              exact Cost2.plus he' (Cost2.up h0E₀ he hP₀Q₂ le_rfl)
            · rw [← hsum, ← hpe]; abel
    · have hSn_le : S_next.card ≤ excluded.card + Z.card :=
        hSn_def ▸ Finset.card_union_le excluded Z
      omega

/-- Two-Pool Constant-Radius Split-Core Single-Letter Absorption: holding the symmetric base
ball `E₀` (`0 ∈ E₀`) fixed, runs at most `fuel` rounds of absorption on
  `S₀` modulo `coreSumset
V InCore + cost2Ball E₀ P r`, shrinking `S₀` by `7 / 8` per round down to `S_rem ⊆ S₀` with
`S_rem.card ≤ M_end ∨ 8 ^ fuel * S_rem.card ≤ 7 ^ fuel * S₀.card`,
  while adding at most `fuel *
(26 * q * c)` marks exclusively to Pool 1 (`P`) and scaling the radius by at most `1000 ^
fuel`. -/
theorem twoPool_split_core_single_letter_absorb
    {A V E₀ : Finset H} {InCore : H → H → Prop} [DecidableRel InCore]
    (hcp : CorePairProp V InCore) (hunif : Uniform A 3 2)
    (h0E₀ : (0 : H) ∈ E₀) (hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀)
    {c d q M_end fuel : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hMend : 4 * (7 * (2 * (7 * d ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d ^ 6) + 1) ^ 5 + 1) ≤ M_end) :
    ∀ (S₀ P₀ : Finset H) (r₀ : ℕ),
      1 ≤ r₀ →
      (V ∪ S₀).card ≤ c * d →
      (V ∪ S₀).card ^ 11 * d ^ 7 < 4 ^ q →
      A ⊆ (coreSumset V InCore ∪ S₀) + cost2Ball E₀ P₀ r₀ →
      (∀ (P' : Finset H) (r' : ℕ), P₀ ⊆ P' →
        P'.card ≤ P₀.card + fuel * (26 * q * c) →
        r' ≤ 1000 ^ fuel * r₀ →
        ∀ (U : Fin 3 → Finset H) (x : Fin 3 → H),
          (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + cost2Ball E₀ P' r') →
          ¬ ClosedBox U) →
      ∃ (S_rem P_fin : Finset H) (r_fin : ℕ),
        S_rem ⊆ S₀ ∧ P₀ ⊆ P_fin ∧ r₀ ≤ r_fin ∧
        P_fin.card ≤ P₀.card + fuel * (26 * q * c) ∧
        r_fin ≤ 1000 ^ fuel * r₀ ∧
        A ⊆ (coreSumset V InCore ∪ S_rem) + cost2Ball E₀ P_fin r_fin ∧
        (S_rem.card ≤ M_end ∨ 8 ^ fuel * S_rem.card ≤ 7 ^ fuel * S₀.card) := by
  induction fuel with
  | zero =>
    intro S₀ P₀ r₀ _ _ _ hcov _
    exact ⟨S₀, P₀, r₀, Subset.rfl, Subset.rfl, le_rfl, by simp, by simp,
      hcov, Or.inr (by simp)⟩
  | succ fuel ih =>
    intro S₀ P₀ r₀ hr₀ hVS_cd hVS_q hcov hnoBox
    have hnoBox0 : ∀ (U : Fin 3 → Finset H) (x : Fin 3 → H),
        (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + cost2Ball E₀ P₀ r₀) →
        ¬ ClosedBox U :=
      hnoBox P₀ r₀ Subset.rfl (Nat.le_add_right _ _)
        (by have : 1 ≤ 1000 ^ (fuel + 1) := Nat.one_le_pow _ 1000 (by decide); nlinarith)
    obtain ⟨S_next, Q₂, r_next, hSnS₀, hP₀Q₂, hr0_next, hQ₂_card,
      hr_next_le, hcov_next, hstep⟩ :=
      absorb_two_pools hcp hunif h0E₀ hsymE₀ hc hd hr₀ hMend hVS_cd hVS_q hcov hnoBox0
    rcases hstep with hdone | hshrink
    · refine ⟨S_next, Q₂, r_next, hSnS₀, hP₀Q₂, hr0_next, ?_,
        ?_, hcov_next, Or.inl hdone⟩
      · have : (fuel + 1) * (26 * q * c) = 26 * q * c + fuel * (26 * q * c) := by ring
        omega
      · calc r_next ≤ 1000 * r₀ := hr_next_le
          _ ≤ 1000 ^ (fuel + 1) * r₀ :=
              Nat.mul_le_mul_right r₀ (by
                calc 1000 = 1000 ^ 1 := (pow_one 1000).symm
                  _ ≤ 1000 ^ (fuel + 1) := Nat.pow_le_pow_right (by decide) (by omega))
    · have hSn_cd : (V ∪ S_next).card ≤ c * d :=
        (Finset.card_le_card (Finset.union_subset_union_right hSnS₀)).trans hVS_cd
      have hSn_q : (V ∪ S_next).card ^ 11 * d ^ 7 < 4 ^ q :=
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
          (Finset.card_le_card (Finset.union_subset_union_right hSnS₀)) 11)).trans_lt hVS_q
      have hnoBox_next : ∀ (P' : Finset H) (r' : ℕ), Q₂ ⊆ P' →
          P'.card ≤ Q₂.card + fuel * (26 * q * c) → r' ≤ 1000 ^ fuel * r_next →
          ∀ (U : Fin 3 → Finset H) (x : Fin 3 → H),
            (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + cost2Ball E₀ P' r') →
            ¬ ClosedBox U := by
        intro P' r' hQ2P' hP'card hr'
        refine hnoBox P' r' (hP₀Q₂.trans hQ2P') ?_ ?_
        · have : (fuel + 1) * (26 * q * c) = 26 * q * c + fuel * (26 * q * c) := by ring
          omega
        · calc r' ≤ 1000 ^ fuel * r_next := hr'
            _ ≤ 1000 ^ fuel * (1000 * r₀) := Nat.mul_le_mul_left _ hr_next_le
            _ = 1000 ^ (fuel + 1) * r₀ := by rw [pow_succ]; ring
      obtain ⟨S_rem, P_fin, r_fin, hSrSn, hQ2Pf, hrnf, hPfc, hrfc, hcov_fin, hterm⟩ :=
        ih S_next Q₂ r_next (hr₀.trans hr0_next) hSn_cd hSn_q hcov_next hnoBox_next
      refine ⟨S_rem, P_fin, r_fin, hSrSn.trans hSnS₀, hP₀Q₂.trans hQ2Pf,
        hr0_next.trans hrnf, ?_,
        ?_, hcov_fin, ?_⟩
      · have : (fuel + 1) * (26 * q * c) = 26 * q * c + fuel * (26 * q * c) := by ring
        omega
      · calc r_fin ≤ 1000 ^ fuel * r_next := hrfc
          _ ≤ 1000 ^ fuel * (1000 * r₀) := Nat.mul_le_mul_left _ hr_next_le
          _ = 1000 ^ (fuel + 1) * r₀ := by rw [pow_succ]; ring
      · rcases hterm with hsmall | hgeo
        · exact Or.inl hsmall
        · right
          calc 8 ^ (fuel + 1) * S_rem.card
              = 8 * (8 ^ fuel * S_rem.card) := by rw [pow_succ']; ring
            _ ≤ 8 * (7 ^ fuel * S_next.card) := Nat.mul_le_mul_left 8 hgeo
            _ = 7 ^ fuel * (8 * S_next.card) := by ring
            _ ≤ 7 ^ fuel * (7 * S₀.card) := Nat.mul_le_mul_left _ hshrink
            _ = 7 ^ (fuel + 1) * S₀.card := by rw [pow_succ]; ring

end TwoPoolIterated

end TripleSums
