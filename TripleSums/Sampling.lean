/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Tactic

/-!
We uncross the cuts in the sampling argument and use a second moment bound to obtain a common
sample. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

noncomputable section

open Finset Real

section LocalSubmod

variable {W A B C D : Type*} [Fintype W] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D]

/-- Fibre of `f` containing `w`. -/
def box (f : W → A) (w : W) : Finset W := Finset.univ.filter fun u => f u = f w

/-- Real-valued cardinality of the fibre `box f w`. -/
def vol (f : W → A) (w : W) : ℝ := ((box f w).card : ℝ)

lemma mem_box (f : W → A) (w z : W) : z ∈ box f w ↔ f z = f w := by simp [box]
lemma vol_pos (f : W → A) (w : W) : 0 < vol f w :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, by simp [box]⟩)
lemma box_eq {f : W → A} {w z : W} (h : f w = f z) : box f w = box f z := by simp [box, h]
lemma vol_eq {f : W → A} {w z : W} (h : f w = f z) : vol f w = vol f z := by
  rw [vol, vol, box_eq h]

lemma sum_flip (f : W → A) (g : W → W → ℝ) :
    ∑ w, ∑ v ∈ box f w, g w v = ∑ v, ∑ w ∈ box f v, g w v := by
  simp only [box, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [eq_comm]

lemma vol_sum (f : W → A) (w : W) : ∑ v ∈ box f w, (vol f v)⁻¹ = 1 := by
  calc ∑ v ∈ box f w, (vol f v)⁻¹
      = ∑ _v ∈ box f w, (vol f w)⁻¹ :=
        Finset.sum_congr rfl fun v hv => by rw [vol_eq ((mem_box f w v).mp hv)]
    _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ (vol_pos f w).ne'

/-- Local submodularity of fibre volumes. -/
theorem local_submod (p : W → A) (q : W → B) (r : W → C) (s : W → D)
    (hp : ∀ u v, p u = p v → r u = r v)
    (hq : ∀ u v, q u = q v → r u = r v)
    (hs : ∀ u v, p u = p v → q u = q v → s u = s v) :
    ∑ w, (vol p w * vol q w) / (vol s w * vol r w) ≤ Fintype.card W := by
  have h (w : W) :
      (vol p w * vol q w) / (vol s w * vol r w) =
      ∑ u ∈ box p w, (vol r u)⁻¹ * ∑ _v ∈ box q w, (vol s w)⁻¹ := by
    have he : ∀ u ∈ box p w, (vol r u)⁻¹ * (∑ _v ∈ box q w, (vol s w)⁻¹) =
        (vol r w)⁻¹ * (∑ _v ∈ box q w, (vol s w)⁻¹) := by
      intro u hu; rw [vol_eq (hp u w ((mem_box p w u).mp hu))]
    rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    unfold vol
    rw [div_eq_mul_inv, mul_inv]
    ring
  simp_rw [h]
  rw [sum_flip p (fun w u => (vol r u)⁻¹ * ∑ _v ∈ box q w, (vol s w)⁻¹)]
  suffices ∀ u, ∑ w ∈ box p u, (vol r u)⁻¹ * (∑ _v ∈ box q w,
    (vol s w)⁻¹) ≤ 1 from
    (Finset.sum_le_sum fun u _ => this u).trans_eq (by simp)
  intro u
  rw [← Finset.mul_sum, inv_mul_le_iff₀ (vol_pos r u), mul_one]
  have hsub (w) (hw : w ∈ box p u) : box q w ⊆ box r u := fun v hv =>
    (mem_box r u v).mpr ((hq v w ((mem_box q w v).mp hv)).trans (hp w u ((mem_box p u w).mp hw)))
  calc ∑ w ∈ box p u, ∑ _v ∈ box q w, (vol s w)⁻¹
      = ∑ w ∈ box p u, ∑ v ∈ box r u, if q v = q w then (vol s w)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [← Finset.sum_filter]
        have he : (box r u).filter (fun v => q v = q w) = box q w := by
          ext v
          rw [Finset.mem_filter, ← mem_box q w v]
          exact and_iff_right_of_imp fun h => hsub w hw h
        rw [he]
    _ ≤ ∑ _v ∈ box r u, (1 : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [← Finset.sum_filter]
        let Z := (box p u).filter fun w => q v = q w
        rcases Z.eq_empty_or_nonempty with he | ⟨z, hz⟩
        · change ∑ w ∈ Z, (vol s w)⁻¹ ≤ 1; simp [he]
        rw [← vol_sum s z]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun w _ _ => (inv_pos.mpr (vol_pos s w)).le
        intro w hw
        simp only [Z, Finset.mem_filter, mem_box] at hw hz ⊢
        exact hs w z (hw.1.trans hz.1.symm) (hw.2.symm.trans hz.2)
    _ = vol r u := by simp [vol]

end LocalSubmod

section RegularRows

variable {W I α : Type*} [Fintype W] [Fintype I] [DecidableEq I] [DecidableEq α]

/-- Projection of the row `L w` onto the coordinate subset `S`. -/
def proj (L : W → I → α) (S : Finset I) (w : W) (i : I) : Option α :=
  if i ∈ S then some (L w i) else none

omit [Fintype W] [Fintype I] [DecidableEq α] in
lemma proj_eq {L : W → I → α} {S : Finset I} {w z : W} :
    proj L S w = proj L S z ↔ ∀ i ∈ S, L w i = L z i := by
  constructor
  · intro h i hi; simpa [proj, hi] using congrFun h i
  · intro h; funext i; by_cases hi : i ∈ S <;> simp [proj, hi, h]

/-- Combinatorial loss factor `2 * |Finset I × Finset I|` for submodular regular rows. -/
def loss (I : Type*) [Fintype I] : ℕ := 2 * Fintype.card (Finset I × Finset I)
lemma loss_pos (I : Type*) [Fintype I] : 0 < loss I :=
  Nat.mul_pos (by decide) Fintype.card_pos

/-- Weighted fibre mass `|box (proj L S) w| * q ^ (|S| + 1)`. -/
def mass (L : W → I → α) (q : ℕ) (w : W) (S : Finset I) : ℕ :=
  (box (proj L S) w).card * q ^ (S.card + 1)

/-- On at least half the rows the mass inequality holds simultaneously for all pairs of subsets.
-/
theorem regular_rows (L : W → I → α) (q : ℕ) :
    ∃ Z : Finset W, Fintype.card W ≤ 2 * Z.card ∧
      ∀ w ∈ Z, ∀ S T, mass L q w S * mass L q w T ≤
        loss I * (mass L q w (S ∪ T) * mass L q w (S ∩ T)) := by
  classical
  let v (S : Finset I) := vol (proj L S)
  let r (w : W) (a : Finset I × Finset I) :=
    v a.1 w * v a.2 w / (v (a.1 ∪ a.2) w * v (a.1 ∩ a.2) w)
  let f (w : W) := ∑ a : Finset I × Finset I, r w a
  have hpos (w : W) (a : Finset I × Finset I) : 0 ≤ r w a :=
    div_nonneg (mul_pos (vol_pos _ _) (vol_pos _ _)).le (mul_pos (vol_pos _ _) (vol_pos _ _)).le
  have htotal : ∑ w, f w ≤ Fintype.card (Finset I × Finset I) * (Fintype.card W : ℝ) := by
    unfold f
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun a _ => local_submod (proj L a.1) (proj L a.2)
      (proj L (a.1 ∩ a.2)) (proj L (a.1 ∪ a.2))
      (fun _ _ h => proj_eq.mpr fun i hi => proj_eq.mp h i (Finset.mem_inter.mp hi).1)
      (fun _ _ h => proj_eq.mpr fun i hi => proj_eq.mp h i (Finset.mem_inter.mp hi).2)
      (fun _ _ hleft hright => proj_eq.mpr fun i hi =>
        (Finset.mem_union.mp hi).elim (proj_eq.mp hleft i) (proj_eq.mp hright i))).trans_eq
          (by simp)
  let Z := Finset.univ.filter fun w => f w ≤ loss I
  refine ⟨Z, ?_, ?_⟩
  · have hle : (Zᶜ.card : ℝ) * loss I ≤ ∑ w, f w := calc
      (Zᶜ.card : ℝ) * loss I = ∑ _w ∈ Zᶜ, (loss I : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Zᶜ, f w := Finset.sum_le_sum fun w hw => le_of_not_ge fun h =>
          Finset.mem_compl.mp hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      _ ≤ ∑ w, f w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun w _ _ => Finset.sum_nonneg fun a _ => hpos w a
    have heq : Zᶜ.card * loss I ≤ Fintype.card (Finset I × Finset I) * Fintype.card W := by
      exact_mod_cast hle.trans htotal
    rw [loss] at heq
    have hpos : 0 < Fintype.card (Finset I × Finset I) := Fintype.card_pos
    have hle2 : 2 * Zᶜ.card ≤ Fintype.card W := by nlinarith
    have hc := Finset.card_compl_add_card Z
    omega
  · intro w hw S T
    have hlb : r w (S, T) ≤ f w := Finset.single_le_sum (fun a _ => hpos w a) (Finset.mem_univ _)
    have hu := (div_le_iff₀ (mul_pos (vol_pos (proj L (S ∪ T)) w)
      (vol_pos (proj L (S ∩ T)) w))).mp (hlb.trans (Finset.mem_filter.mp hw).2)
    have he : (box (proj L S) w).card * (box (proj L T) w).card ≤
        loss I * ((box (proj L (S ∪ T)) w).card * (box (proj L (S ∩ T)) w).card) := by
      dsimp only [v, vol] at hu; exact_mod_cast hu
    unfold mass
    rw [mul_mul_mul_comm, mul_mul_mul_comm (box (proj L (S ∪ T)) w).card,
      ← pow_add, ← pow_add,
      show (S ∪ T).card + 1 + ((S ∩ T).card + 1) = S.card + 1 + (T.card + 1) by
        have := Finset.card_union_add_card_inter S T; omega, ← mul_assoc]
    exact Nat.mul_le_mul_right _ he

end RegularRows

section CutUncross

/-- The input and output positions of a row of length `h`. -/
abbrev Slots (h : ℕ) := Fin h ⊕ Fin h

/-- Intersection of a list of sets, with empty intersection equal to the universe. -/
def meet {I : Type*} [Fintype I] [DecidableEq I] : List (Finset I) → Finset I
  | [] => Finset.univ
  | A :: L => A ∩ meet L

private lemma either_large {x y a b t K : ℝ} (hp : 0 ≤ a) (hk : 1 ≤ K) (ht : 0 ≤ t)
    (hx : t * K < x) (hy : t * K < y) (h : x * y ≤ K * (a * b)) : t < a ∨ t < b := by
  by_contra hbad
  push Not at hbad
  have hpos : 0 < K := zero_lt_one.trans_le hk
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul hbad.2 hbad.1 hp ht) hpos.le
  have hlt := mul_lt_mul_of_pos_left hy ((mul_nonneg ht hpos.le).trans_lt hx)
  have hlt' := (mul_le_mul_of_nonneg_right hx.le (mul_nonneg ht hpos.le)).trans_lt hlt
  nlinarith only [hlt', h, hb, mul_le_mul_of_nonneg_left hk (show 0 ≤ K * t ^ 2 by positivity)]

/-- A sufficiently heavy family of cuts has balanced intersection. -/
lemma balance {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (w : Finset I → ℝ) {K B : ℝ}
    (hK : 1 ≤ K) (hB : 0 ≤ B) (hp : ∀ S, 0 ≤ w S)
    (hu : ∑ i, a i = 0) (hbase : ∀ S : Finset I, B < w S → ∑ i ∈ S, a i = 0)
    (hsub : ∀ S T, w S * w T ≤ K * (w (S ∪ T) * w (S ∩ T))) (n : ℕ)
    (L : List (Finset I)) (hlen : L.length ≤ n) (hbig : ∀ S ∈ L, B * K ^ n < w S) :
    ∑ i ∈ meet L, a i = 0 := by
  induction n generalizing L with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [this, meet] using hu
  | succ n ih =>
    have hstep : B * K ^ n ≤ B * K ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by omega)) hB
    have hlast (S) (hs : S ∈ L) := hstep.trans_lt (hbig S hs)
    cases L with
    | nil => exact hu
    | cons A L =>
      cases L with
      | nil =>
        simpa [meet] using hbase A ((le_mul_of_one_le_right hB (one_le_pow₀ hK)).trans_lt
          (hlast A (by simp)))
      | cons D L =>
        have hbl : L.length + 1 ≤ n := by simp only [List.length_cons] at hlen; omega
        have huse (S) (hs : B * K ^ n < w S) : ∑ i ∈ S ∩ meet L, a i = 0 := by
          change ∑ i ∈ meet (S :: L), a i = 0
          apply ih (S :: L) hbl
          intro T hT
          rcases List.mem_cons.mp hT with rfl | hT
          · exact hs
          · exact hlast T (by simp [hT])
        have he : (∑ i ∈ (A ∩ meet L) ∪ (D ∩ meet L), a i) +
            (∑ i ∈ (A ∩ meet L) ∩ (D ∩ meet L), a i) =
            (∑ i ∈ A ∩ meet L, a i) + ∑ i ∈ D ∩ meet L, a i := Finset.sum_union_inter
        have hun : (A ∩ meet L) ∪ (D ∩ meet L) = (A ∪ D) ∩ meet L := by ext; simp; tauto
        have hit : (A ∩ meet L) ∩ (D ∩ meet L) = A ∩ (D ∩ meet L) := by ext; simp
        rw [hun, hit, huse A (hlast _ (by simp)), huse D (hlast _ (by simp))] at he
        have hbig' (S) (hs : S ∈ A :: D :: L) : B * K ^ n * K < w S := by
          rw [mul_assoc, ← pow_succ]; exact hbig _ hs
        rcases either_large (hp _) hK (by positivity) (hbig' A (by simp))
            (hbig' D (by simp)) (hsub A D) with hl | hl
        · rw [huse _ hl] at he; simp only [meet]; omega
        · simpa only [meet, Finset.inter_assoc] using huse _ hl

/-- A nonzero discrepancy persists in a balanced cell of the partition by the cuts. -/
lemma atom {I : Type*} [Fintype I] [DecidableEq I]
    (a d : I → ℤ) (L : List (Finset I)) (V : Finset I)
    (hb : ∀ M : List (Finset I), M.length ≤ L.length → (∀ S ∈ M, S ∈ L) →
      ∑ i ∈ V ∩ meet M, a i = 0)
    (hd : ∑ i ∈ V, d i ≠ 0) :
    ∃ U ⊆ V, ∑ i ∈ U, a i = 0 ∧ ∑ i ∈ U, d i ≠ 0 ∧
      ∀ S ∈ L, ∀ i ∈ U, ∀ j ∈ U, i ∈ S → j ∈ S := by
  induction L generalizing V with
  | nil => exact ⟨V, Subset.rfl, by simpa [meet] using hb [] le_rfl (by simp), hd, by simp⟩
  | cons S L ih =>
    have hyes (M : List (Finset I)) (hl : M.length ≤ L.length) (hs : ∀ T ∈ M, T ∈ L) :
        ∑ i ∈ (V ∩ S) ∩ meet M, a i = 0 := by
      rw [Finset.inter_assoc]
      change ∑ i ∈ V ∩ meet (S :: M), a i = 0
      apply hb (S :: M) (Nat.succ_le_succ hl)
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hT
      · simp
      · exact List.mem_cons_of_mem _ (hs T hT)
    by_cases he : ∑ i ∈ V ∩ S, d i ≠ 0
    · obtain ⟨U, hU, ha, hn, h⟩ := ih _ hyes he
      refine ⟨U, hU.trans Finset.inter_subset_left, ha, hn, ?_⟩
      intro T hT i hi j hj
      rcases List.mem_cons.mp hT with rfl | hT
      · exact fun _ => (Finset.mem_inter.mp (hU hj)).2
      · exact h T hT i hi j hj
    · have hno (M : List (Finset I)) (hl : M.length ≤ L.length) (hs : ∀ T ∈ M, T ∈ L) :
          ∑ i ∈ (V \ S) ∩ meet M, a i = 0 := by
        have e1 := hb M (hl.trans (Nat.le_succ _)) fun T hT => List.mem_cons_of_mem _ (hs T hT)
        have e2 := hyes M hl hs
        have hsub : (V ∩ S) ∩ meet M ⊆ V ∩ meet M :=
          Finset.inter_subset_inter Finset.inter_subset_left Subset.rfl
        have heq : (V \ S) ∩ meet M = (V ∩ meet M) \ ((V ∩ S) ∩
          meet M) := by ext; simp; tauto
        rw [heq]; have := Finset.sum_sdiff (f := a) hsub; omega
      have he' : ∑ i ∈ V \ S, d i ≠ 0 := by
        have := Finset.sum_sdiff (f := d) (show V ∩ S ⊆ V from Finset.inter_subset_left)
        rw [show V \ (V ∩ S) = V \ S by ext; simp, not_ne_iff.mp he, add_zero] at this
        exact fun h => hd (this.symm.trans h)
      obtain ⟨U, hU, ha, hn, h⟩ := ih _ hno he'
      refine ⟨U, hU.trans Finset.sdiff_subset, ha, hn, ?_⟩
      intro T hT i hi j hj
      rcases List.mem_cons.mp hT with rfl | hT
      · exact fun h => ((Finset.mem_sdiff.mp (hU hi)).2 h).elim
      · exact h T hT i hi j hj

variable {h : ℕ}

private def sign : Slots h → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

private lemma sign_sum (S : Finset (Slots h)) :
    ∑ i ∈ S, sign i = (S.toLeft.card : ℤ) - S.toRight.card := by
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp [sign, sub_eq_add_neg]

private def tally {α : Type*} [DecidableEq α] (z : α) (u v : Fin h → α) : Slots h → ℤ :=
  Sum.elim (fun i => if u i = z then 1 else 0) (fun j => -(if v j = z then 1 else 0))

private lemma tally_sum {α : Type*} [DecidableEq α] (z : α) (u : Fin h → α) :
    (∑ i : Fin h, if u i = z then (1 : ℤ) else 0) =
      ((↑(List.ofFn u) : Multiset α).count z : ℤ) := by
  have he (s : Multiset α) :
      (s.map fun t => if t = z then (1 : ℤ) else 0).sum = (s.count z : ℤ) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      by_cases h : x = z
      · subst x; simp [ih, add_comm]
      · simp [h, Ne.symm h, ih]
  have heSpec := he (↑(List.ofFn u))
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn] at heSpec
  exact heSpec

private lemma member_pair {α : Type*} [DecidableEq α] (z : α) (u v : Fin h → α)
    (U : Finset (Slots h))
    (hb : ∑ i ∈ U, sign i = 0) (hd : ∑ i ∈ U, tally z u v i ≠ 0) :
    ∃ i j : Fin h, Sum.inl i ∈ U ∧ Sum.inr j ∈ U ∧ u i ≠ v j := by
  rw [sign_sum] at hb
  have hcard : U.toLeft.card = U.toRight.card := by omega
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight] at hd
  by_contra he
  push Not at he
  apply hd
  rcases U.toLeft.eq_empty_or_nonempty with hle | ⟨i, hi⟩
  · have hre : U.toRight = ∅ := Finset.card_eq_zero.mp (by rw [← hcard,
      hle, Finset.card_empty])
    simp [hle, hre]
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr ⟨i, hi⟩)
  let b : ℤ := if u i = z then 1 else 0
  have hel (l) (hl : l ∈ U.toLeft) : tally z u v (.inl l) = b := by
    have heq := (he l j (Finset.mem_toLeft.mp hl) (Finset.mem_toRight.mp hj)).trans
      (he i j (Finset.mem_toLeft.mp hi) (Finset.mem_toRight.mp hj)).symm
    simp [tally, b, heq]
  have her (l) (hl : l ∈ U.toRight) : tally z u v (.inr l) = -b := by
    simp [tally, b, he i l (Finset.mem_toLeft.mp hi) (Finset.mem_toRight.mp hl)]
  rw [Finset.sum_congr rfl hel, Finset.sum_congr rfl her, Finset.sum_const, Finset.sum_const, hcard]
  simp

/-- Two distinct rows admit a pair of unequal letters with bounded separating cuts. -/
theorem cut_pair {α : Type*} (u v : Fin h → α)
    (hne : (↑(List.ofFn u) : Multiset α) ≠ ↑(List.ofFn v))
    (w : Finset (Slots h) → ℝ) {K B : ℝ} (hK : 1 ≤ K) (hB : 0 ≤ B) (hp : ∀ S, 0 ≤ w S)
    (hsmall : ∀ S, S.toLeft.card ≠ S.toRight.card → w S ≤ B)
    (hsub : ∀ S T, w S * w T ≤ K * (w (S ∪ T) * w (S ∩ T))) :
    ∃ i j : Fin h, u i ≠ v j ∧ ∀ S, Sum.inl i ∈ S → Sum.inr j ∉ S →
      w S ≤ B * K ^ Fintype.card (Finset (Slots h)) := by
  classical
  obtain ⟨z, hz⟩ : ∃ z, (↑(List.ofFn u) : Multiset α).count z ≠
      (↑(List.ofFn v) : Multiset α).count z := by
    by_contra he; push Not at he; exact hne (Multiset.ext.mpr he)
  have hd : ∑ i : Slots h, tally z u v i ≠ 0 := by
    rw [Fintype.sum_sum_type]
    simp only [tally, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, tally_sum]
    omega
  let n := Fintype.card (Finset (Slots h))
  let T := Finset.univ.filter fun S : Finset (Slots h) => B * K ^ n < w S
  have hbase (S : Finset (Slots h)) (he : B < w S) : ∑ i ∈ S, sign i = 0 := by
    have heq := Classical.byContradiction fun hn => he.not_ge (hsmall S hn)
    rw [sign_sum, heq, sub_self]
  have hu : ∑ i : Slots h, sign i = 0 := by simp [Fintype.sum_sum_type, sign]
  have htest (M : List (Finset (Slots h))) (hl : M.length ≤ T.toList.length)
      (hs : ∀ S ∈ M, S ∈ T.toList) : ∑ i ∈ Finset.univ ∩ meet M, sign i = 0 := by
    rw [Finset.univ_inter]
    rw [Finset.length_toList] at hl
    exact balance sign w hK hB hp hu hbase hsub n M (hl.trans (Finset.card_le_univ _))
      fun S hS => (Finset.mem_filter.mp (Finset.mem_toList.mp (hs S hS))).2
  obtain ⟨U, _, ha, hn, hcell⟩ := atom sign (tally z u v) T.toList Finset.univ htest hd
  obtain ⟨i, j, hi, hj, he⟩ := member_pair z u v U ha hn
  exact ⟨i, j, he, fun S hs ht => le_of_not_gt fun hl =>
    ht (hcell S (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩))
      _ hi _ hj hs)⟩

end CutUncross

section SecondMomentSample

variable {α J : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [Fintype J] [DecidableEq J]

/-- Uniform score of a `k`-sample `x : Fin k → α` on a target letter `a : α`. -/
private def sScore {k : ℕ} (x : Fin k → α) (a : α) : ℝ :=
  ((Fintype.card α : ℝ) / (k : ℝ)) * ((Finset.univ.filter fun i : Fin k => x i = a).card : ℝ)

private lemma sScore_nonneg {k : ℕ} (x : Fin k → α) (a : α) : 0 ≤ sScore x a := by
  unfold sScore; positivity

omit [Nonempty α] in
private lemma sum_sScore {k : ℕ} (hk : 0 < k) (a : α) :
    ∑ x : Fin k → α, sScore x a = (Fintype.card α : ℝ) ^ k := by
  unfold sScore
  rw [← Finset.mul_sum]
  have hcnt : ∑ x : Fin k → α, ((Finset.univ.filter fun i : Fin k => x i = a).card : ℝ) =
      (k : ℝ) * (Fintype.card α : ℝ) ^ (k - 1) := by
    have hnat : ∑ x : Fin k → α, (Finset.univ.filter fun i : Fin k => x i = a).card =
        k * Fintype.card α ^ (k - 1) := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      have heach : ∀ i : Fin k, (∑ x : Fin k → α, if x i = a then 1 else 0) =
          Fintype.card α ^ (k - 1) := by
        intro i
        rw [← Finset.card_filter]
        let proj_er : (Fin k → α) → (↥(Finset.univ.erase i) → α) := fun x j => x j.val
        have hbij : (Finset.univ.filter fun x : Fin k → α => x i = a).card =
            Fintype.card (↥(Finset.univ.erase i) → α) := by
          refine Finset.card_bij (fun x _ => proj_er x) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ hx₁ x₂ hx₂ heq
            funext j
            by_cases hj : j = i
            · rw [hj]; exact (Finset.mem_filter.mp hx₁).2.trans
                (Finset.mem_filter.mp hx₂).2.symm
            · exact congrFun heq ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
          · intro f _
            refine ⟨fun j =>
              if hj : j = i then a else f ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
            funext j
            have hne : j.val ≠ i := (Finset.mem_erase.mp j.prop).1
            simp [proj_er, hne]
        rw [hbij, Fintype.card_fun, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      simp [heach]
    exact_mod_cast hnat
  rw [hcnt]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ (k - 1) =
    (Fintype.card α : ℝ) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  field_simp
  exact hpow

private lemma sum_sScore_mul {k : ℕ} (hk : 0 < k) (u v : α) :
    ∑ x : Fin k → α, sScore x u * sScore x v ≤
      (Fintype.card α : ℝ) ^ k * (1 + if u = v then (Fintype.card α : ℝ) / k else 0) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hapos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hnat : ∑ x : Fin k → α,
      (Finset.univ.filter fun i : Fin k => x i = u).card *
      (Finset.univ.filter fun l : Fin k => x l = v).card =
      k * (k - 1) * Fintype.card α ^ (k - 2) +
        (if u = v then k * Fintype.card α ^ (k - 1) else 0) := by
    have hexp : ∑ x : Fin k → α,
        (Finset.univ.filter fun i : Fin k => x i = u).card *
        (Finset.univ.filter fun l : Fin k => x l = v).card =
        ∑ i : Fin k, ∑ l : Fin k,
          (Finset.univ.filter fun x : Fin k → α => x i = u ∧ x l = v).card := by
      simp only [Finset.card_filter]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hleft : x i = u <;> by_cases hx_eq : x l = v <;> simp [hleft, hx_eq]
    rw [hexp]
    have hdiag : ∀ i : Fin k,
        (Finset.univ.filter fun x : Fin k → α => x i = u ∧ x i = v).card =
        if u = v then Fintype.card α ^ (k - 1) else 0 := by
      intro i
      split_ifs with huv
      · subst huv
        let proj_er : (Fin k → α) → (↥(Finset.univ.erase i) → α) := fun x j => x j.val
        have hbij : (Finset.univ.filter fun x : Fin k → α => x i = u ∧ x i = u).card =
            Fintype.card (↥(Finset.univ.erase i) → α) := by
          refine Finset.card_bij (fun x _ => proj_er x) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro x₁ hx₁ x₂ hx₂ heq
            funext j
            by_cases hj : j = i
            · rw [hj]
              exact (Finset.mem_filter.mp hx₁).2.1.trans (Finset.mem_filter.mp hx₂).2.1.symm
            · exact congrFun heq ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
          · intro f _
            refine ⟨fun j =>
              if hj : j = i then u else f ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
            funext j; simp [proj_er, (Finset.mem_erase.mp j.prop).1]
        rw [hbij, Fintype.card_fun, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ ⟨hleft, hx_eq⟩; exact huv (hleft.symm.trans hx_eq)
    have hoff : ∀ i l : Fin k, i ≠ l →
        (Finset.univ.filter fun x : Fin k → α => x i = u ∧ x l = v).card =
        Fintype.card α ^ (k - 2) := by
      intro i l hil
      let S := (Finset.univ.erase i).erase l
      have hS_card : S.card = k - 2 := by
        have hl : l ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hil.symm,
          Finset.mem_univ l⟩
        rw [Finset.card_erase_of_mem hl, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
      let proj_er : (Fin k → α) → (S → α) := fun x j => x j.val
      have hbij : (Finset.univ.filter fun x : Fin k → α => x i = u ∧ x l = v).card =
          Fintype.card (S → α) := by
        refine Finset.card_bij (fun x _ => proj_er x) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ heq
          funext j
          by_cases hji : j = i
          · rw [hji]
            exact (Finset.mem_filter.mp hx₁).2.1.trans (Finset.mem_filter.mp hx₂).2.1.symm
          by_cases hjl : j = l
          · rw [hjl]
            exact (Finset.mem_filter.mp hx₁).2.2.trans (Finset.mem_filter.mp hx₂).2.2.symm
          exact congrFun heq ⟨j, Finset.mem_erase.mpr
            ⟨hjl, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩⟩
        · intro f _
          refine ⟨fun j => if hji : j = i then u else if hjl : j = l then v else
            f ⟨j, Finset.mem_erase.mpr ⟨hjl, Finset.mem_erase.mpr ⟨hji,
              Finset.mem_univ j⟩⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hil.symm]⟩, ?_⟩
          funext j
          have hjl : j.val ≠ l := (Finset.mem_erase.mp j.prop).1
          have hji : j.val ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp j.prop).2).1
          simp [proj_er, hji, hjl]
      rw [hbij, Fintype.card_fun, Fintype.card_coe, hS_card]
    have hsplit : ∀ i : Fin k,
        (∑ l : Fin k, (Finset.univ.filter fun x : Fin k → α => x i = u ∧ x l = v).card) =
        (k - 1) * Fintype.card α ^ (k - 2) + if u = v then Fintype.card α ^ (k - 1) else 0 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
      have her : ∑ l ∈ Finset.univ.erase i,
          (Finset.univ.filter fun x : Fin k → α => x i = u ∧ x l = v).card =
          (k - 1) * Fintype.card α ^ (k - 2) := by
        rw [Finset.sum_congr rfl fun l hl => hoff i l (Finset.ne_of_mem_erase hl).symm,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [her, add_comm]
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_add]
    split_ifs <;> ring
  have hreal : ∑ x : Fin k → α, sScore x u * sScore x v =
      ((Fintype.card α : ℝ) / k) ^ 2 *
        ((∑ x : Fin k → α,
          (Finset.univ.filter fun i : Fin k => x i = u).card *
          (Finset.univ.filter fun l : Fin k => x l = v).card : ℕ) : ℝ) := by
    simp only [sScore, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hreal, hnat]
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.sub_self, mul_zero, zero_mul, zero_add, Nat.cast_one, div_one, pow_zero,
      one_mul, pow_one]
    split_ifs
    · push_cast; ring_nf; nlinarith [hapos]
    · push_cast; simp
  · have hk2 : 2 ≤ k := by omega
    have hle : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    have hcast : ((k * (k - 1) * Fintype.card α ^ (k - 2) +
        if u = v then k * Fintype.card α ^ (k - 1) else 0 : ℕ) : ℝ) ≤
        (k : ℝ) * k * (Fintype.card α : ℝ) ^ (k - 2) +
          (if u = v then (k : ℝ) * (Fintype.card α : ℝ) ^ (k - 1) else 0) := by
      have hleft : (k * (k - 1) * Fintype.card α ^ (k - 2) : ℕ) ≤
          k * k * Fintype.card α ^ (k - 2) := Nat.mul_le_mul_right _ hle
      have hcast' := Nat.cast_le (α := ℝ).mpr (Nat.add_le_add_right hleft
        (if u = v then k * Fintype.card α ^ (k - 1) else 0))
      push_cast at hcast'
      split_ifs at hcast' ⊢ <;> simpa using hcast'
    have hmul := mul_le_mul_of_nonneg_left hcast
      (by positivity : (0 : ℝ) ≤ ((Fintype.card α : ℝ) / k) ^ 2)
    refine hmul.trans (le_of_eq ?_)
    have hp2 : (Fintype.card α : ℝ) ^ 2 * (Fintype.card α : ℝ) ^ (k - 2) =
        (Fintype.card α : ℝ) ^ k := by
      rw [← pow_add, show 2 + (k - 2) = k by omega]
    have hp1 : (Fintype.card α : ℝ) ^ 2 * (Fintype.card α : ℝ) ^ (k - 1) =
        (Fintype.card α : ℝ) ^ k * (Fintype.card α : ℝ) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, pow_add, pow_one, mul_assoc, ← pow_succ',
        Nat.sub_add_cancel hk, mul_comm]
    split_ifs
    · calc ((Fintype.card α : ℝ) / k) ^ 2 *
              ((k : ℝ) * k * (Fintype.card α : ℝ) ^ (k - 2) +
                (k : ℝ) * (Fintype.card α : ℝ) ^ (k - 1))
          = (Fintype.card α : ℝ) ^ 2 * (Fintype.card α : ℝ) ^ (k - 2) +
            ((Fintype.card α : ℝ) ^ 2 * (Fintype.card α : ℝ) ^ (k - 1)) / k := by field_simp
        _ = (Fintype.card α : ℝ) ^ k * (1 + (Fintype.card α : ℝ) / k) := by
            rw [hp2, hp1]; ring
    · rw [add_zero, add_zero, mul_one]
      calc ((Fintype.card α : ℝ) / k) ^ 2 * ((k : ℝ) * k * (Fintype.card α : ℝ) ^ (k - 2))
          = (Fintype.card α : ℝ) ^ 2 * (Fintype.card α : ℝ) ^ (k - 2) := by field_simp
        _ = (Fintype.card α : ℝ) ^ k := hp2

/-- The set of values appearing in the sample. -/
def picked {k : ℕ} (z : J → Fin k → α) : Finset α :=
  Finset.univ.image fun ij : J × Fin k => z ij.1 ij.2

/-- All entries of some row occur in the sample. -/
def covered {W : Type*} {k : ℕ} (a : W → J → α) (z : J → Fin k → α) : Prop :=
  ∃ w : W, ∀ j : J, a w j ∈ picked z

/-- Uniform sub-table regularity condition for hitting-set capture. -/
def Regular {W : Type*} [Fintype W] (a : W → J → α) (k C : ℕ) : Prop :=
  ∀ (T : Finset J) (z : T → α),
    (Finset.univ.filter fun w : W => ∀ j : T, a w j.val = z j).card *
      Fintype.card α ^ T.card ≤ C * k ^ T.card * Fintype.card W

open scoped Classical in
private lemma capture_uniform {W : Type*} [Fintype W] [Nonempty W]
    (a : W → J → α) {k C : ℕ} (hk : 0 < k) (hC : 0 < C)
    (hreg : Regular a k C) :
    (Fintype.card α : ℝ) ^ (Fintype.card J * k) ≤
      (2 : ℝ) ^ Fintype.card J * (C : ℝ) *
        ((Finset.univ.filter fun z : J → Fin k → α => covered a z).card : ℝ) := by
  let M : ℝ := (Fintype.card α : ℝ) ^ (Fintype.card J * k)
  let b : ℝ := (2 : ℝ) ^ Fintype.card J * (C : ℝ)
  let dens : (J → Fin k → α) → ℝ := fun z =>
    (1 / (Fintype.card W : ℝ)) * ∑ w : W, ∏ j : J, sScore (z j) (a w j)
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hbpos : 0 < b := by unfold b; positivity
  have hfirst : ∑ z : J → Fin k → α, dens z = M := by
    dsimp only [dens]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ w : W, ∑ z : J → Fin k → α, ∏ j : J, sScore (z j) (a w j) = M := by
      intro w
      rw [← Fintype.prod_sum (fun j (y : Fin k → α) => sScore y (a w j))]
      simp only [sum_sScore hk, Finset.prod_const, Finset.card_univ, ← pow_mul]
      rw [mul_comm]
    simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hsecond : ∑ z : J → Fin k → α, (dens z) ^ 2 ≤ b * M := by
    have hexp : ∑ z : J → Fin k → α, (dens z) ^ 2 =
        (1 / (Fintype.card W : ℝ)) ^ 2 *
          ∑ w₁ : W, ∑ w₂ : W,
            ∏ j : J, ∑ y : Fin k → α, sScore y (a w₁ j) * sScore y (a w₂ j) := by
      have hsq : ∀ z : J → Fin k → α,
          (dens z) ^ 2 = (1 / (Fintype.card W : ℝ)) ^ 2 *
            ∑ w₁ : W, ∑ w₂ : W, ∏ j : J,
              (sScore (z j) (a w₁ j) * sScore (z j) (a w₂ j)) := by
        intro z
        dsimp only [dens]
        rw [mul_pow, sq (∑ w : W, ∏ j : J, sScore (z j) (a w j)), Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [← Finset.prod_mul_distrib]
      simp_rw [hsq, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      exact (Fintype.prod_sum
        (fun j (y : Fin k → α) => sScore y (a w₁ j) * sScore y (a w₂ j))).symm
    rw [hexp]
    have hprod_le : ∀ w₁ w₂ : W,
        (∏ j : J, ∑ y : Fin k → α, sScore y (a w₁ j) * sScore y (a w₂ j)) ≤
        M * ∑ T ∈ (Finset.univ : Finset J).powerset,
          (if ∀ j ∈ T, a w₁ j = a w₂ j then ((Fintype.card α :
            ℝ) / k) ^ T.card else 0) := by
      intro w₁ w₂
      have hleft : (∏ j : J, ∑ y : Fin k → α, sScore y (a w₁ j) * sScore y (a w₂ j)) ≤
          ∏ j : J, ((Fintype.card α : ℝ) ^ k *
            (1 + if a w₁ j = a w₂ j then (Fintype.card α : ℝ) / k else 0)) := by
        have hple : ∀ (S : Finset J),
            (∏ j ∈ S, ∑ y : Fin k → α, sScore y (a w₁ j) * sScore y (a w₂ j)) ≤
            ∏ j ∈ S, ((Fintype.card α : ℝ) ^ k *
              (1 + if a w₁ j = a w₂ j then (Fintype.card α : ℝ) / k else 0)) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert j S hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj]
            exact mul_le_mul (sum_sScore_mul hk (a w₁ j) (a w₂ j)) ih
              (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (sScore_nonneg _ _) (sScore_nonneg _ _))
              (by positivity)
        exact hple Finset.univ
      refine hleft.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm k]
      congr 1
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : ∀ j ∈ T, a w₁ j = a w₂ j
      · rw [ite_eq_left hT]
        rw [Finset.prod_congr rfl fun j hj => ite_eq_left (hT j hj), Finset.prod_const]
      · rw [ite_eq_right hT]
        push Not at hT
        obtain ⟨j, hj, hne⟩ := hT
        exact Finset.prod_eq_zero hj (ite_eq_right hne)
    have hsum_le : ∑ w₁ : W, ∑ w₂ : W,
        (∏ j : J, ∑ y : Fin k → α, sScore y (a w₁ j) * sScore y (a w₂ j)) ≤
        M * ((2 : ℝ) ^ Fintype.card J * (C : ℝ) * (Fintype.card W : ℝ) ^ 2) := by
      calc ∑ w₁ : W, ∑ w₂ : W,
              (∏ j : J, ∑ y : Fin k → α, sScore y (a w₁ j) * sScore y (a w₂ j))
          ≤ ∑ w₁ : W, ∑ w₂ : W, M * ∑ T ∈ (Finset.univ : Finset J).powerset,
              (if ∀ j ∈ T, a w₁ j = a w₂ j then ((Fintype.card α :
                ℝ) / k) ^ T.card else 0) :=
            Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ => hprod_le w₁ w₂
        _ = M * ∑ T ∈ (Finset.univ : Finset J).powerset,
              ∑ w₁ : W, ∑ w₂ : W,
                (if ∀ j ∈ T, a w₁ j = a w₂ j then ((Fintype.card α :
                  ℝ) / k) ^ T.card else 0) := by
            simp_rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            have hswap : ∀ w₁ : W,
                (∑ w₂ : W, ∑ T ∈ (Finset.univ : Finset J).powerset,
                  if ∀ j ∈ T, a w₁ j = a w₂ j then ((Fintype.card α :
                    ℝ) / k) ^ T.card else 0) =
                ∑ T ∈ (Finset.univ : Finset J).powerset, ∑ w₂ : W,
                  if ∀ j ∈ T, a w₁ j = a w₂ j then ((Fintype.card α :
                    ℝ) / k) ^ T.card else 0 :=
              fun _ => Finset.sum_comm
            rw [Finset.sum_comm]
            simp_rw [hswap]
            rw [Finset.sum_comm]
        _ ≤ M * ∑ _T ∈ (Finset.univ : Finset J).powerset,
              ((C : ℝ) * (Fintype.card W : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => ?_)
              (by unfold M; positivity)
            have hw₁ : ∀ w₁ : W,
                (∑ w₂ : W, if ∀ j ∈ T, a w₁ j = a w₂ j
                  then ((Fintype.card α : ℝ) / k) ^ T.card else 0) ≤
                (C : ℝ) * (Fintype.card W : ℝ) := by
              intro w₁
              have hfilt : (∑ w₂ : W, if ∀ j ∈ T, a w₁ j = a w₂ j
                  then ((Fintype.card α : ℝ) / k) ^ T.card else 0) =
                  ((Finset.univ.filter fun w₂ : W => ∀ j : T,
                    a w₂ j.val = a w₁ j.val).card : ℝ) *
                    ((Fintype.card α : ℝ) / k) ^ T.card := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                congr 3
                ext w₂
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall]
                exact ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
              rw [hfilt, div_pow, ← mul_div_assoc]
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ T.card)]
              have hr := hreg T (fun j => a w₁ j.val)
              have hr' : ((Finset.univ.filter fun w₂ : W =>
                  ∀ j : T, a w₂ j.val = a w₁ j.val).card : ℝ) *
                    (Fintype.card α : ℝ) ^ T.card ≤
                  (C : ℝ) * (k : ℝ) ^ T.card * (Fintype.card W : ℝ) := by
                exact_mod_cast hr
              linarith
            calc ∑ w₁ : W, ∑ w₂ : W, (if ∀ j ∈ T, a w₁ j = a w₂ j
                    then ((Fintype.card α : ℝ) / k) ^ T.card else 0)
                ≤ ∑ _w₁ : W, ((C : ℝ) * (Fintype.card W : ℝ)) :=
                  Finset.sum_le_sum fun w₁ _ => hw₁ w₁
              _ = (C : ℝ) * (Fintype.card W : ℝ) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ = M * ((2 : ℝ) ^ Fintype.card J * (C : ℝ) * (Fintype.card W : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, nsmul_eq_mul]
            push_cast; ring
    calc (1 / (Fintype.card W : ℝ)) ^ 2 *
            ∑ w₁ : W, ∑ w₂ : W,
              ∏ j : J, ∑ y : Fin k → α, sScore y (a w₁ j) * sScore y (a w₂ j)
        ≤ (1 / (Fintype.card W : ℝ)) ^ 2 *
            (M * ((2 : ℝ) ^ Fintype.card J * (C : ℝ) * (Fintype.card W : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = b * M := by dsimp only [b]; field_simp
  have hzero : ∀ z : J → Fin k → α, ¬ covered a z → dens z = 0 := by
    intro z hnc
    dsimp only [dens]
    have hall : ∀ w : W, ∏ j : J, sScore (z j) (a w j) = 0 := by
      intro w
      have h : ¬ ∀ j : J, a w j ∈ picked z := fun h => hnc ⟨w, h⟩
      push Not at h
      obtain ⟨j, hj⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      unfold sScore
      have he : (Finset.univ.filter fun i : Fin k => z j i = a w j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ heq
        exact hj (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, heq⟩)
      simp [he]
    simp [hall]
  have hpoint : ∀ z : J → Fin k → α,
      2 * b * dens z ≤ (dens z) ^ 2 + b ^ 2 * (if covered a z then (1 : ℝ) else 0) := by
    intro z
    by_cases hz : covered a z
    · rw [ite_eq_left hz, mul_one]
      nlinarith [sq_nonneg (dens z - b)]
    · rw [ite_eq_right hz, hzero z hz]
      simp
  have htot : 2 * b * M ≤ b * M + b ^ 2 *
      ((Finset.univ.filter fun z : J → Fin k → α => covered a z).card : ℝ) := by
    have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpoint z
    rw [← Finset.mul_sum, hfirst, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    linarith [hsum, hsecond]
  have hdiv : b * M ≤ b ^ 2 *
      ((Finset.univ.filter fun z : J → Fin k → α => covered a z).card : ℝ) := by linarith
  have hcancel : b * M ≤ b * (b *
      ((Finset.univ.filter fun z : J → Fin k → α => covered a z).card : ℝ)) := by
    linarith [hdiv]
  exact le_of_mul_le_mul_left hcancel hbpos

omit [DecidableEq J] in
lemma common_uniform_sample {β : Type*} (S : Finset β)
    (W : β → Type*) [∀ i, Fintype (W i)] (hne : ∀ i ∈ S, Nonempty (W i))
    (a : ∀ i, W i → J → α) {k C : ℕ} (hk : 0 < k) (hC : 0 < C)
    (hreg : ∀ i ∈ S, Regular (a i) k C) :
    ∃ (U : Finset α) (T : Finset β), U.card ≤ Fintype.card J * k ∧ T ⊆ S ∧
      S.card ≤ 2 ^ Fintype.card J * C * T.card ∧
      ∀ i ∈ T, ∃ w : W i, ∀ j : J, a i w j ∈ U := by
  classical
  let M : ℝ := (Fintype.card α : ℝ) ^ (Fintype.card J * k)
  let b : ℝ := (2 : ℝ) ^ Fintype.card J * (C : ℝ)
  have hMcard : (Fintype.card (J → Fin k → α) : ℝ) = M := by
    simp only [M, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← pow_mul, mul_comm]
  have hMpos : 0 < M := by unfold M; positivity
  have htot : (S.card : ℝ) * M ≤
      ∑ z : J → Fin k → α, b * ((S.filter fun i => covered (a i) z).card : ℝ) := by
    calc (S.card : ℝ) * M
        = ∑ _i ∈ S, M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S,
            b * ((Finset.univ.filter fun z : J → Fin k → α =>
              covered (a i) z).card : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := hne i hi
          exact capture_uniform (a i) hk hC (hreg i hi)
      _ = ∑ z : J → Fin k → α, b * ((S.filter fun i => covered (a i) z).card : ℝ) := by
          simp_rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
          rw [Finset.sum_comm]
  have hex : ∃ z : J → Fin k → α,
      (S.card : ℝ) ≤ b * ((S.filter fun i => covered (a i) z).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ z : J → Fin k → α, b * ((S.filter fun i => covered (a i) z).card : ℝ) <
        ∑ _z : J → Fin k → α, (S.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => hall z
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hMcard, mul_comm] at hlt
    linarith
  obtain ⟨z, hz⟩ := hex
  refine ⟨picked z, S.filter fun i => covered (a i) z, ?_, Finset.filter_subset _ _, ?_,
    fun i hi => (Finset.mem_filter.mp hi).2⟩
  · refine Finset.card_image_le.trans ?_
    simp [Fintype.card_prod, Fintype.card_fin]
  · dsimp only [b] at hz
    exact_mod_cast hz

end SecondMomentSample

end

end TripleSums
