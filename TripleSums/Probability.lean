/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Tactic

/-!
We prove bounds for overlap and simultaneous events under a probability law on a finite set.
(Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped BigOperators
open Finset Function

noncomputable section

/-- A strictly positive probability distribution on a finite type. -/
structure FinLaw (α : Type*) [Fintype α] where
  /-- Probability mass at each point. -/
  p : α → ℝ
  positive : ∀ x, 0 < p x
  total : ∑ x, p x = 1

namespace FinLaw

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Expectation of a real function under the finite law `P`. -/
def mean (P : FinLaw α) (f : α → ℝ) : ℝ := ∑ x, P.p x * f x
lemma eq (P : FinLaw α) {f g : α → ℝ} (h : ∀ x,
    f x = g x) : P.mean f = P.mean g := by rw [funext h]
lemma mono (P : FinLaw α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : P.mean f ≤ P.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.positive x).le
lemma nonneg (P : FinLaw α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ P.mean f :=
  sum_nonneg fun x _ => mul_nonneg (P.positive x).le (hf x)
lemma const (P : FinLaw α) (c : ℝ) : P.mean (fun _ => c) = c := by
  simp only [mean, ← sum_mul, P.total, one_mul]
lemma add (P : FinLaw α) (f g : α → ℝ) : P.mean (fun x =>
    f x + g x) = P.mean f + P.mean g := by
  simp_rw [mean, mul_add, sum_add_distrib]
lemma mul_right (P : FinLaw α) (f : α → ℝ) (c : ℝ) : P.mean (fun x =>
    f x * c) = P.mean f * c := by
  simp_rw [mean, sum_mul, mul_assoc]
lemma mul_left (P : FinLaw α) (c : ℝ) (f : α → ℝ) : P.mean (fun x =>
    c * f x) = c * P.mean f := by
  simp only [mul_comm c, mul_right]
lemma exchange (P : FinLaw α) (Q : FinLaw β) (f : α → β → ℝ) :
    P.mean (fun x => Q.mean (f x)) = Q.mean (fun y => P.mean (fun x => f x y)) := by
  unfold mean; simp_rw [mul_sum]; rw [Finset.sum_comm]; congr 1; funext y
  exact sum_congr rfl fun x _ => by ring
/-- Uniform distribution on a nonempty finite type. -/
def flat (α : Type*) [Fintype α] [Nonempty α] : FinLaw α where
  p _ := (Fintype.card α : ℝ)⁻¹
  positive _ := inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α := α))
  total := by
    have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [nsmul_eq_mul, hne]
/-- Product of two independent distributions. -/
def prod (P : FinLaw α) (Q : FinLaw β) : FinLaw (α × β) where
  p z := P.p z.1 * Q.p z.2
  positive z := mul_pos (P.positive z.1) (Q.positive z.2)
  total := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, Q.total, mul_one, P.total]
lemma prod_mean (P : FinLaw α) (Q : FinLaw β) (f : α × β → ℝ) :
    (P.prod Q).mean f = P.mean (fun x => Q.mean (fun y => f (x, y))) := by
  rw [mean, Fintype.sum_prod_type]; simp_rw [prod, mul_assoc, ← mul_sum]; rfl

/-- `k` i.i.d. draws from `P`. -/
def iid (k : ℕ) (P : FinLaw α) : FinLaw (Fin k → α) where
  p w := ∏ i, P.p (w i)
  positive w := prod_pos fun i _ => P.positive (w i)
  total := by
    calc
      ∑ w : Fin k → α, ∏ i, P.p (w i)
          = ∏ _ : Fin k, ∑ x : α, P.p x :=
        (Fintype.prod_sum (fun (_ : Fin k) (x : α) => P.p x)).symm
      _ = 1 := by simp [P.total]

/-- Uniform distribution on `Fin k` for `k ≠ 0`. -/
def uniform (k : ℕ) [NeZero k] : FinLaw (Fin k) := flat (Fin k)

/-- Independent uniform index and `k`-tuple of draws. -/
def sample (k : ℕ) [NeZero k] (P : FinLaw α) : FinLaw (Fin k × (Fin k → α)) :=
  (uniform k).prod (P.iid k)

open scoped Classical in
/-- Normalized indicator `1_{x = a} / P.p a`. -/
def hit (P : FinLaw α) (x a : α) : ℝ :=
  if x = a then (P.p a)⁻¹ else 0

lemma hit_nonneg (P : FinLaw α) (x a : α) : 0 ≤ P.hit x a := by
  unfold hit
  split_ifs
  · exact inv_nonneg.mpr (P.positive a).le
  · exact le_rfl

private lemma hit_integral (P : FinLaw α) (a : α) (f : α → ℝ) :
    P.mean (fun x => P.hit x a * f x) = f a := by
  simp only [mean, hit, ite_mul, zero_mul, mul_ite, ← mul_assoc, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp [(P.positive a).ne']
  · intro x _ h; simp [h]
  · simp

private def exchangeSlot {k : ℕ} (i : Fin k) : (α × (Fin k →
    α)) ≃ (α × (Fin k → α)) where
  toFun z := (z.2 i, update z.2 i z.1)
  invFun z := (z.2 i, update z.2 i z.1)
  left_inv z := by simp
  right_inv z := by simp

private lemma exchangeSlot_weight {k : ℕ} (P : FinLaw α) (i : Fin k) (z : α × (Fin k → α)) :
    (P.prod (P.iid k)).p (exchangeSlot i z) = (P.prod (P.iid k)).p z := by
  have same : ∏ j ∈ univ.erase i, P.p (update z.2 i z.1 j) =
      ∏ j ∈ univ.erase i, P.p (z.2 j) :=
    prod_congr rfl fun j hj => by simp [update_of_ne (mem_erase.mp hj).1]
  change P.p (z.2 i) * (∏ j, P.p (update z.2 i z.1 j)) =
    P.p z.1 * (∏ j, P.p (z.2 j))
  rw [← mul_prod_erase univ (fun j => P.p (update z.2 i z.1 j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => P.p (z.2 j)) (mem_univ i), update_self, same]
  ring

private lemma update_mean {k : ℕ} (P : FinLaw α) (i : Fin k) (a : α) (f : (Fin k →
    α) → ℝ) :
    (P.iid k).mean (fun x => f (update x i a)) =
      (P.iid k).mean (fun x => P.hit (x i) a * f x) := by
  let Q := P.prod (P.iid k)
  let g (z : α × (Fin k → α)) := P.hit z.1 a * f (update z.2 i z.1)
  have hQ_eq : Q.mean g = (P.iid k).mean (fun x => f (update x i a)) := by
    rw [prod_mean]
    simpa only [g, mul_left] using
      P.hit_integral a (fun t => (P.iid k).mean (fun x => f (update x i t)))
  have hsnd : Q.mean (fun z => g (exchangeSlot i z)) =
      (P.iid k).mean (fun x => P.hit (x i) a * f x) := by
    rw [prod_mean]
    simp only [g, exchangeSlot, Equiv.coe_fn_mk, update_idem, update_eq_self, const]
  rw [← hQ_eq, ← hsnd]
  exact Fintype.sum_equiv (exchangeSlot i) _ _ fun z => by
    change Q.p z * g z = Q.p (exchangeSlot i z) * g (exchangeSlot i (exchangeSlot i z))
    rw [show Q.p (exchangeSlot i z) = Q.p z from P.exchangeSlot_weight i z]
    simp [exchangeSlot]

private lemma hit_slot {k : ℕ} (P : FinLaw α) (i : Fin k) (a : α) :
    (P.iid k).mean (fun x => P.hit (x i) a) = 1 := by
  simpa only [mul_one, const] using (P.update_mean i a (fun _ => 1)).symm

/-- Replace the distinguished coordinate of the sample by `a`. -/
def plant {k : ℕ} (z : Fin k × (Fin k → α)) (a : α) : Fin k → α :=
  update z.2 z.1 a

/-- Mean hit score of `a` over the coordinates of `x`. -/
def score {k : ℕ} [NeZero k] (P : FinLaw α) (x : Fin k → α) (a : α) : ℝ :=
  (uniform k).mean (fun i => P.hit (x i) a)

lemma score_nonneg {k : ℕ} [NeZero k] (P : FinLaw α) (x : Fin k → α) (a : α) :
    0 ≤ P.score x a :=
  (uniform k).nonneg fun i => P.hit_nonneg (x i) a

lemma plant_mean {k : ℕ} [NeZero k] (P : FinLaw α) (a : α) (f : (Fin k → α) → ℝ) :
    (P.sample k).mean (fun z => f (plant z a)) =
      (P.iid k).mean (fun x => P.score x a * f x) := by
  simp_rw [sample, prod_mean, plant, update_mean]
  rw [exchange]
  simp_rw [score, mul_right]

lemma overlap {k : ℕ} [NeZero k] (P : FinLaw α) (a b : α) :
    (P.sample k).mean (fun z => P.score (plant z a) b) ≤
      1 + (k : ℝ)⁻¹ * P.hit a b := by
  have fibre (i : Fin k) : (P.iid k).mean (fun x => P.score (update x i a) b) ≤
      1 + (k : ℝ)⁻¹ * P.hit a b := by
    simp only [score]
    rw [exchange]
    calc
      (uniform k).mean (fun j => (P.iid k).mean (fun x => P.hit (update x i a j) b))
          ≤ (uniform k).mean (fun j => 1 + if j = i then P.hit a b else 0) := by
        apply (uniform k).mono
        intro j
        rcases eq_or_ne j i with rfl | hne
        · simp only [update_self, const, ite_true]
          exact le_add_of_nonneg_left zero_le_one
        · simpa [hne] using (P.hit_slot j b).le
      _ = 1 + (uniform k).mean (fun j => if j = i then P.hit a b else 0) := by
        rw [add, const]
      _ = _ := by simp [mean, uniform, flat, mul_ite]
  rw [sample, prod_mean, ← (uniform k).const (1 + _)]
  exact (uniform k).mono fibre

/-- Simultaneous averaging: if `∑_z P.p z * f i z ≥ g i` for every `i ∈ S`, some `z` achieves
`∑_{i ∈ S} f i z ≥ ∑_{i ∈ S} g i`. -/
lemma simultaneous {γ : Type*} (P : FinLaw α) (S : Finset γ) (f : γ →
    α → ℝ) (g : γ → ℝ)
    (h : ∀ i ∈ S, g i ≤ P.mean (f i)) :
    ∃ z : α, ∑ i ∈ S, g i ≤ ∑ i ∈ S, f i z := by
  have hsum : ∑ i ∈ S, g i ≤ P.mean (fun z => ∑ i ∈ S, f i z) := by
    calc
      ∑ i ∈ S, g i ≤ ∑ i ∈ S, P.mean (f i) := sum_le_sum h
      _ = P.mean (fun z => ∑ i ∈ S, f i z) := by
        unfold mean
        rw [Finset.sum_comm]
        exact sum_congr rfl fun z _ => by rw [mul_sum]
  by_contra hno
  push Not at hno
  have hlt : P.mean (fun z => ∑ i ∈ S, f i z) < ∑ i ∈ S, g i := by
    have : Nonempty α := by
      by_contra hempty
      have hx_eq : ∑ x : α, P.p x = 0 := by simp [not_nonempty_iff.mp hempty]
      linarith [P.total]
    calc
      P.mean (fun z => ∑ i ∈ S, f i z)
          < P.mean (fun _ => ∑ i ∈ S, g i) := by
        unfold mean
        exact sum_lt_sum_of_nonempty univ_nonempty fun z _ =>
          mul_lt_mul_of_pos_left (hno z) (P.positive z)
      _ = ∑ i ∈ S, g i := P.const _
  linarith

end FinLaw

end

end TripleSums
