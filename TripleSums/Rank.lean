/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Combinatorics.Hall.Basic
public import TripleSums.AlphabetBound

/-!
The rank estimate of Section 4 depends on a determinant bound. We prove it for columns in the
difference of two simplices, allowing a separate scale for each column.
-/

@[expose] public section

namespace TripleSums

open Finset Matrix

section Determinant

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The rows in E have bounded absolute sum. After those rows are discarded, each column is in
the difference of two unit simplices. -/
def ShortColumns (M : Matrix ι ι ℝ) (E : ι → Prop) : Prop :=
  (∀ i, E i → ∑ j, |M i j| ≤ 1) ∧
    ∀ j (z : ι → ℝ), (∀ i, E i → z i = 0) →
      (∀ i, |z i| ≤ 1) → (∀ i k, |z i - z k| ≤ 1) →
      |∑ i, M i j * z i| ≤ 1

/-- Delete row `i` and column `j` and give the minor its cofactor sign. -/
private def signedMinor (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j i : Fin (n + 1)) :=
  (-1 : ℝ) ^ (i.val + j.val) * (A.submatrix i.succAbove j.succAbove).det

variable (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i k j : Fin (n + 1))

/-- The signed minor is the corresponding entry of Cramer's rule for a basis vector. -/
private lemma signedMinor_eq_cramer : signedMinor M j i = M.cramer (Pi.single i 1) j := by
  rw [cramer_apply, det_succ_column _ j, sum_eq_single i]
  · have he : (M.updateCol j (Pi.single i 1)).submatrix i.succAbove j.succAbove =
        M.submatrix i.succAbove j.succAbove := by
      ext x y
      simp [Fin.succAbove_ne]
    simp [he, signedMinor]
  · intro a _ ha
    simp [ha]
  simp

/-- Subtracting two signed minors amounts to adding row `i` to row `k`. -/
private lemma signedMinor_sub (h : k ≠ i) :
    signedMinor M j i - signedMinor M j k = signedMinor (M.updateRow k (M k + M i)) j i := by
  rw [signedMinor_eq_cramer, signedMinor_eq_cramer, signedMinor_eq_cramer,
    ← Pi.sub_apply, ← map_sub, cramer_apply, cramer_apply]
  let B := M.updateCol j (Pi.single i 1 - Pi.single k 1)
  have e : B.updateRow k (B k + B i) =
      (M.updateRow k (M k + M i)).updateCol j (Pi.single i 1) := by
    ext a b
    by_cases ha : a = k
    · subst a
      by_cases hb : b = j <;> simp [B, updateRow_apply,
        h, h.symm, hb]
    by_cases hb : b = j <;> simp [B, updateRow_apply,
      Pi.single_apply, ha, hb]
  rw [← e, det_updateRow_add_self B h]

private lemma delete_row {E : Fin (n + 1) → Prop} (h : ShortColumns M E) :
    ShortColumns (M.submatrix i.succAbove j.succAbove) (E ∘ i.succAbove) := by
  constructor
  · intro a ha
    have h' := h.1 _ ha
    rw [Fin.sum_univ_succAbove _ j] at h'
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans h'
  intro a z hz hfst hsnd
  let u : Fin (n + 1) → ℝ := i.insertNth 0 z
  have hu (b) : E b → u b = 0 := by
    by_cases hb : b = i
    · subst b; simp [u]
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hb
    simpa [u] using hz c
  have hu₁ (b) : |u b| ≤ 1 := by
    by_cases hb : b = i
    · subst b; simp [u]
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hb
    simpa [u] using hfst c
  have hu₂ (b c) : |u b - u c| ≤ 1 := by
    by_cases hb : b = i
    · subst b; simpa [u] using hu₁ c
    by_cases hc : c = i
    · subst c; simpa [u] using hu₁ b
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc
    simpa [u] using hsnd b' c'
  have hh := h.2 (j.succAbove a) u hu hu₁ hu₂
  rw [Fin.sum_univ_succAbove _ i] at hh
  simpa [u] using hh

private lemma merge_rows (h : ShortColumns M (fun _ => False)) (hki : k ≠ i) :
    ShortColumns ((M.updateRow k (M k + M i)).submatrix i.succAbove j.succAbove)
      (fun _ => False) := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hki
  refine ⟨fun _ h => h.elim, ?_⟩
  intro a z _ hfst hsnd
  let u : Fin (n + 1) → ℝ := i.insertNth (z l) z
  have range (b) : ∃ c, u b = z c := by
    by_cases hb : b = i
    · subst b; exact ⟨l, by simp [u]⟩
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hb
    exact ⟨c, by simp [u]⟩
  have hu₁ (b) : |u b| ≤ 1 := by obtain ⟨c, hc⟩ := range b; rw [hc]; exact hfst c
  have hu₂ (b c) : |u b - u c| ≤ 1 := by
    obtain ⟨b', hb⟩ := range b
    obtain ⟨c', hc⟩ := range c
    rw [hb, hc]
    exact hsnd _ _
  have hh := h.2 (j.succAbove a) u (fun _ h => h.elim) hu₁ hu₂
  rw [Fin.sum_univ_succAbove _ i] at hh
  let k := i.succAbove l
  have e (b : Fin n) :
      ((M.updateRow k (M k + M i)).submatrix i.succAbove j.succAbove) b a * z b =
      M (i.succAbove b) (j.succAbove a) * z b +
        if b = l then M i (j.succAbove a) * z l else 0 := by
    by_cases hb : b = l <;> simp [k, updateRow_apply, add_mul,
      Fin.succAbove_right_injective.eq_iff, hb]
  rw [sum_congr rfl (fun b _ => e b), sum_add_distrib]
  simpa [u, add_comm] using hh

private lemma fin_det_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (E : Fin d → Prop) (h : ShortColumns A E) : |A.det| ≤ 1 := by
  induction d with
  | zero => simp
  | succ n ih =>
    by_cases he : ∃ i, E i
    · obtain ⟨i, hi⟩ := he
      rw [det_succ_row _ i]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (h.1 _ hi))
      intro j _
      rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (ih _ _ (delete_row A i j h))
    have hempty : E = (fun _ => False) := by ext a; simp [show ¬E a from fun ha => he ⟨a, ha⟩]
    subst E
    let j : Fin (n + 1) := 0
    have hi_le (i) : |signedMinor A j i| ≤ 1 := by
      rw [signedMinor, abs_mul, abs_neg_one_pow, one_mul]
      exact ih _ _ (delete_row A i j h)
    have hi_le' (i k) : |signedMinor A j i - signedMinor A j k| ≤ 1 := by
      by_cases hk : k = i
      · simp [hk]
      rw [signedMinor_sub A i k j hk, signedMinor, abs_mul, abs_neg_one_pow, one_mul]
      exact ih _ _ (merge_rows A i k j h hk)
    rw [det_succ_column A j]
    refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) (h.2 j _ (by simp) hi_le hi_le')
    intro i _
    unfold signedMinor
    ring

variable {κ : Type*} [Fintype κ]

/-- Test the letter coordinates against scores of oscillation at most one, including the zero
score. The remaining coordinates are signed errors. -/
def Priced (p : ι → ℝ) (r : κ → ℝ) (b c : ℝ) (u : ι ⊕ κ → ℤ) : Prop :=
  (∀ (l : ℝ) (z : ι → ℝ), -1 ≤ l → l ≤ 0 → (∀ i, l ≤ z i ∧ z i ≤ l + 1) →
    |∑ i, (u (.inl i) : ℝ) * (p i * z i)| ≤ b * c) ∧
  ∀ k, |(u (.inr k) : ℝ)| ≤ (2 * b + 18) * r k

private lemma ShortColumns.det_le [DecidableEq ι] {A : Matrix ι ι ℝ} {E : ι → Prop}
    (h : ShortColumns A E) : |A.det| ≤ 1 := by
  let e := (Fintype.equivFin ι).symm
  rw [← abs_det_submatrix_equiv_equiv e e]
  apply fin_det_le _ (E ∘ e)
  constructor
  · intro i hi
    simpa [Equiv.sum_comp] using
      (show ∑ j, |A (e i) (e j)| ≤ 1 by rw [e.sum_comp (fun j => |A (e i) j|)]; exact h.1 _ hi)
  intro j z hz hfst hsnd
  have hh := h.2 (e j) (z ∘ e.symm)
    (fun i hi => hz _ (by simpa using hi)) (fun _ => hfst _) (fun _ _ => hsnd _ _)
  rw [← e.sum_comp (fun i => A i (e j) * (z ∘ e.symm) i)] at hh
  simpa using hh

omit [Fintype ι] in
private lemma score_interval [Finite ι] (z : ι → ℝ) (h : ∀ i, |z i| ≤ 1)
    (hd : ∀ i j, |z i - z j| ≤ 1) :
    ∃ l : ℝ, -1 ≤ l ∧ l ≤ 0 ∧ ∀ i, l ≤ z i ∧ z i ≤ l + 1 := by
  let _ := Fintype.ofFinite ι
  cases isEmpty_or_nonempty ι with
  | inl => exact ⟨0, by norm_num, le_rfl, isEmptyElim⟩
  | inr hne =>
    obtain ⟨i, _, hi⟩ := exists_min_image univ z univ_nonempty
    refine ⟨min 0 (z i), le_min (by norm_num) (abs_le.mp (h i)).1, min_le_left _ _, ?_⟩
    intro j
    refine ⟨(min_le_right _ _).trans (hi j (mem_univ _)), ?_⟩
    rw [min_add, le_min_iff]
    exact ⟨by simpa using (abs_le.mp (h j)).2, by linarith [(abs_le.mp (hd j i)).2]⟩

lemma priced_det [DecidableEq ι] [DecidableEq κ]
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) (p : ι → ℝ) (r : κ →
      ℝ) (b : ℝ) (c : ι ⊕ κ → ℝ)
    (hp : ∀ i, 0 < p i) (hr : ∀ k, 0 < r k) (hb : 0 < b) (hc : ∀ j, 1 ≤ c j)
    (h : ∀ j, Priced p r b (c j) (fun i => M i j)) :
    (M.det.natAbs : ℝ) * (∏ i, p i) ≤ b ^ Fintype.card ι * (∏ j, c j) *
      (((Fintype.card ι : ℝ) + Fintype.card κ + 1) * (2 * b + 18)) ^ Fintype.card κ *
      (∏ k, r k) := by
  let d : ℝ := (Fintype.card ι : ℝ) + Fintype.card κ + 1
  let t := d * (2 * b + 18)
  let w : ι ⊕ κ → ℝ := Sum.elim (fun i => p i / b) (fun k => (t * r k)⁻¹)
  let A := M.map (fun x : ℤ => (x : ℝ))
  let B := Matrix.of (fun i j => (c j)⁻¹ * A i j)
  let N := Matrix.of (fun i j => w i * B i j)
  have hd : 0 < d := by unfold d; positivity
  have ht : 0 < t := by unfold t; positivity
  have hc' (j) : 0 < c j := zero_lt_one.trans_le (hc j)
  have hw (i) : 0 < w i := by
    rcases i with i | k
    · exact div_pos (hp i) hb
    exact inv_pos.mpr (mul_pos ht (hr k))
  have hn : ShortColumns N (Sum.elim (fun _ => False) (fun _ => True)) := by
    constructor
    · rintro (i | k) hk
      · exact hk.elim
      have he (j) : |N (.inr k) j| ≤ 1 / d := by
        change |(t * r k)⁻¹ * ((c j)⁻¹ * (M (.inr k) j : ℝ))| ≤ 1 / d
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ht (hr k))),
          abs_of_pos (inv_pos.mpr (hc' j))]
        calc
          _ ≤ (t * r k)⁻¹ * (1 * ((2 * b + 18) * r k)) := by
            gcongr
            · exact (inv_pos.mpr (mul_pos ht (hr k))).le
            · exact (inv_le_one_of_one_le₀ (hc j))
            · exact (h j).2 k
          _ = 1 / d := by
            have := hr k
            unfold t
            field_simp
      refine (sum_le_sum (fun j _ => he j)).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_sum, Nat.cast_add,
        ← mul_div_assoc, div_le_iff₀ hd]
      unfold d
      linarith
    intro j z hz hfst hsnd
    obtain ⟨l, hl, hl', hle⟩ := score_interval z hfst hsnd
    have hmain := (h j).1 l (fun i => z (.inl i)) hl hl' (fun i => hle _)
    have he (k : κ) : z (.inr k) = 0 := hz _ trivial
    rw [Fintype.sum_sum_type]
    simp only [he, mul_zero, sum_const_zero, add_zero]
    have eq (i : ι) : N (.inl i) j * z (.inl i) =
        (M (.inl i) j : ℝ) * (p i * z (.inl i)) / (b * c j) := by
      change p i / b * ((c j)⁻¹ * (M (.inl i) j : ℝ)) * z (.inl i) = _
      ring
    simp_rw [eq, ← sum_div]
    rw [abs_div, abs_of_pos (mul_pos hb (hc' j)), div_le_iff₀ (mul_pos hb (hc' j)), one_mul]
    exact hmain
  have hN := hn.det_le
  have e : N.det = (∏ i, w i) * ((∏ j, (c j)⁻¹) * (M.det : ℝ)) := by
    rw [Int.cast_det, ← det_mul_row (fun j => (c j)⁻¹), ← det_mul_column w]
  rw [e, abs_mul, abs_mul, abs_of_pos (prod_pos (fun i _ => hw i)),
    abs_of_pos (prod_pos (fun j _ => inv_pos.mpr (hc' j))), Fintype.prod_sum_type] at hN
  simp only [w, Sum.elim_inl, Sum.elim_inr, prod_div_distrib, prod_const,
    card_univ, prod_inv_distrib, prod_mul_distrib] at hN
  have hp' := prod_pos (s := univ) (fun k _ => hr k)
  have hc'' := prod_pos (s := univ) (fun j _ => hc' j)
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  change _ ≤ _ * t ^ _ * _
  field_simp at hN
  linarith only [hN]

end Determinant

/-! ## Completing the rule columns before the triple columns -/

section RemainderIteration

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

private lemma complete_rules (Q T : (ι → ℤ) → Prop) :
    ∃ (M : Matrix ι ι ℤ) (I H : Finset ι), M.det ≠ 0 ∧ I ⊆ H ∧
      (∀ i ∈ I, Q (M.col i)) ∧
      (∀ i ∈ H, i ∉ I → T (M.col i)) ∧
      (∀ i ∉ H, M.col i = Pi.single i 1) ∧
      (∀ u, Q u → ∀ i ∉ I, M.cramer u i = 0) ∧
      (∀ u, T u → ∀ i ∉ H, M.cramer u i = 0) := by
  classical
  let ok (M : Matrix ι ι ℤ) (I H : Finset ι) := M.det ≠ 0 ∧ I ⊆ H ∧
    (∀ i ∈ I, Q (M.col i)) ∧ (∀ i ∈ H, i ∉ I → T (M.col i)) ∧
    (∀ i ∉ H, M.col i = Pi.single i 1)
  let S := ((univ : Finset ι).powerset ×ˢ univ.powerset).filter
    (fun p => ∃ M, ok M p.1 p.2)
  have mem (I H : Finset ι) : (I, H) ∈ S ↔ ∃ M, ok M I H := by simp [S]
  have hn : S.Nonempty := by
    refine ⟨(∅, ∅), (mem _ _).mpr ⟨1, by simp, by simp, by simp, by simp, ?_⟩⟩
    intro i _
    ext j
    simp [Matrix.col, one_apply, Pi.single_apply]
  obtain ⟨⟨I, H⟩, hi, hm⟩ := exists_max_image S (fun p => p.1.card + p.2.card) hn
  obtain ⟨M, hd, hs, hq, ht, he⟩ := (mem _ _).mp hi
  have other (i j : ι) (hij : j ≠ i) (u : ι → ℤ) :
      (M.updateCol i u).col j = M.col j := by
    ext a
    simp [Matrix.col, hij]
  refine ⟨M, I, H, hd, hs, hq, ht, he, ?_, ?_⟩
  · intro u hu i h
    rw [cramer_apply]
    by_contra hdet
    have hin : (insert i I, insert i H) ∈ S := by
      refine (mem _ _).mpr ⟨M.updateCol i u, hdet, insert_subset_insert i hs, ?_, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rw [show (M.updateCol j u).col j = u by ext; simp]; exact hu
        rw [other i j (fun e => h (e ▸ hj))]
        exact hq _ hj
      · intro j hj hj'
        obtain ⟨hne, hj'⟩ := not_or.mp (mt mem_insert.mpr hj')
        rw [other i j hne]
        exact ht _ ((mem_insert.mp hj).resolve_left hne) hj'
      · intro j hj
        obtain ⟨hne, hj⟩ := not_or.mp (mt mem_insert.mpr hj)
        rw [other i j hne, he _ hj]
    have hle := hm _ hin
    simp only [card_insert_of_notMem h] at hle
    have := card_le_card (subset_insert i H)
    omega
  · intro u hu i h
    rw [cramer_apply]
    by_contra hdet
    have hin : (I, insert i H) ∈ S := by
      refine (mem _ _).mpr ⟨M.updateCol i u, hdet, hs.trans (subset_insert _ _), ?_, ?_, ?_⟩
      · intro j hj
        rw [other i j (fun e => h (e ▸ hs hj))]
        exact hq _ hj
      · intro j hj hj'
        rcases mem_insert.mp hj with rfl | hj
        · rw [show (M.updateCol j u).col j = u by ext; simp]; exact hu
        rw [other i j (fun e => h (e ▸ hj))]
        exact ht _ hj hj'
      · intro j hj
        obtain ⟨hne, hj⟩ := not_or.mp (mt mem_insert.mpr hj)
        rw [other i j hne, he _ hj]
    simpa [h] using hm _ hin

private lemma cramer_rank {ρ : Type*} [Fintype ρ] (M : Matrix ι ι ℤ) (hd : M.det ≠ 0)
    (I : Finset ι) (roots : ρ → ι → ℤ)
    (h : ∀ f : (ι → ℤ) →ₗ[ℤ] ℤ, (∀ j, f (roots j) = 0) →
      (∀ u, (∀ i ∉ I, M.cramer u i = 0) → f u = 0) → ∀ u, f u = 0) :
    (univ \ I).card ≤ Fintype.card ρ := by
  let S := univ \ I
  let test : (↥S → ℤ) →ₗ[ℤ] ρ → ℤ :=
    { toFun := fun v j => ∑ i, v i * M.cramer (roots j) i.val
      map_add' := by intros; ext; simp [add_mul, sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum, mul_assoc] }
  have hinj : Function.Injective test := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    let f : (ι → ℤ) →ₗ[ℤ] ℤ :=
      { toFun := fun u => ∑ i, v i * M.cramer u i.val
        map_add' := by intros; simp [mul_add, sum_add_distrib]
        map_smul' := by
          intro a u
          simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
          exact sum_congr rfl fun i _ => mul_left_comm _ _ _ }
    have hz := h f (fun j => congrFun hv j) (fun u hu => sum_eq_zero fun i _ => by
      rw [hu _ (mem_sdiff.mp i.property).2, mul_zero])
    ext i
    have hcol : M.cramer (M.col i.val) = M.det • Pi.single i.val 1 := by
      rw [cramer_eq_adjugate_mulVec, ← M.mulVec_single_one i.val, mulVec_mulVec,
        adjugate_mul, smul_mulVec, one_mulVec]
    have he := hz (M.col i.val)
    change (∑ k : ↥S, v k * M.cramer (M.col i.val) k.val) = 0 at he
    rw [hcol, sum_eq_single i] at he
    · simpa [hd] using he
    · intro k _ hk
      simp [show k.val ≠ i.val from fun e => hk (Subtype.ext e)]
    simp
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi, Fintype.card_coe, S] using hle

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G] {A : Finset G}
variable {κ : Type*} [DecidableEq κ] [Fintype κ]

private lemma uniform_cramer (hA : A.Nonempty) (hu : Uniform A 3 2)
    (w : G → ι → ℤ) (v : (ι → ℤ) →ₗ[ℤ] G) (hv : ∀ a ∈ A, v (w a) = a)
    (M : Matrix ι ι ℤ) (H : Finset ι) (hd : M.det ≠ 0)
    (hcol : ∀ i ∈ H, v (M.col i) = 0)
    (htr : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, b + c + d = a + a + a →
      ∀ i ∉ H, M.cramer (w b + w c + w d - (w a + w a + w a)) i = 0) :
    (Nat.card G).minFac ≤ M.det.natAbs := by
  have score : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, b + c + d = a + a + a →
      ∀ i ∈ univ \ H, M.cramer (w b) i + M.cramer (w c) i + M.cramer (w d) i =
        M.cramer (w a) i + M.cramer (w a) i + M.cramer (w a) i := by
    intro a ha b hb c hc d hd he i hi
    have h := htr a ha b hb c hc d hd he i (mem_sdiff.mp hi).2
    simpa only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, sub_eq_zero] using h
  obtain ⟨a, ha, b, hb, hne, he⟩ :=
    simultaneous_maximum hA hu (fun x => M.cramer (w x)) (univ \ H) score
  have hn : ∀ i ∉ H, M.cramer (w a - w b) i = 0 := by
    intro i hi
    rw [map_sub, Pi.sub_apply, he i (mem_sdiff.mpr ⟨mem_univ _, hi⟩), sub_self]
  have heq := cramer_kills M H v hcol _ hn
  rw [map_sub, hv _ ha, hv _ hb] at heq
  exact minFac_le_det hne hd heq

omit [Fintype κ] in
private lemma unit_priced {p : ι → ℝ} {r : κ → ℝ} {b : ℝ}
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (hr : ∀ k, 1 ≤ r k) (hb : 2 ≤ b) (j : ι ⊕ κ) :
    Priced p r b 6 (Pi.single j 1) := by
  constructor
  · intro l z hl hl' hz
    rcases j with j | j
    · simp only [Pi.single_apply, Sum.inl.injEq, Int.cast_ite, Int.cast_zero, Int.cast_one,
        ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ, ite_true]
      have hz_le : |z j| ≤ 1 := abs_le.mpr ⟨by linarith [(hz j).1], by linarith [(hz j).2]⟩
      rw [abs_mul, abs_of_pos (hp j).1]
      have := mul_le_mul (hp j).2 hz_le (abs_nonneg _) zero_le_one
      linarith
    simp
    linarith
  intro k
  have h : 1 ≤ (2 * b + 18) * r k := one_le_mul_of_one_le_of_one_le (by linarith) (hr k)
  simp only [Pi.single_apply]
  split_ifs <;> norm_num <;> linarith

omit [DecidableEq ι] [DecidableEq κ] in
lemma uniform_price_bound {ρ : Type*} [Fintype ρ] {p : ι → ℝ} {r : κ → ℝ} {b : ℝ}
    (hA : A.Nonempty) (hu : Uniform A 3 2)
    (v : (ι ⊕ κ → ℤ) →ₗ[ℤ] G) (hp : ∀ i, 0 < p i ∧
      p i ≤ 1) (hr : ∀ k, 1 ≤ r k)
    (hb : 2 ≤ b) (roots : ρ → ι ⊕ κ → ℤ)
    (hspan : ∀ f : (ι ⊕ κ → ℤ) →ₗ[ℤ] ℤ, (∀ j, f (roots j) = 0) →
      (∀ u, v u = 0 → Priced p r b 1 u → f u = 0) → ∀ u, f u = 0)
    (w : G → ι ⊕ κ → ℤ) (hv : ∀ a ∈ A, v (w a) = a)
    (htr : ∀ a ∈ A, ∀ b' ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      Priced p r b 6 (w b' + w c + w d - (w a + w a + w a))) :
    ((Nat.card G).minFac : ℝ) * (∏ i, p i) ≤ b ^ Fintype.card ι * 6 ^ Fintype.card ρ *
      (((Fintype.card ι : ℝ) + Fintype.card κ + 1) * (2 * b + 18)) ^ Fintype.card κ *
      (∏ k, r k) := by
  classical
  let Q (u : ι ⊕ κ → ℤ) := v u = 0 ∧ Priced p r b 1 u
  let T (u : ι ⊕ κ → ℤ) := v u = 0 ∧ Priced p r b 6 u
  obtain ⟨M, I, H, hd, hs, hq, ht, he, hQ, hT⟩ := complete_rules Q T
  have rank := cramer_rank M hd I roots (fun f hf h => hspan f hf fun u hv hu =>
    h u (hQ u ⟨hv, hu⟩))
  have hcol (i) (hi : i ∈ H) : v (M.col i) = 0 := by
    by_cases h : i ∈ I
    · exact (hq i h).1
    exact (ht i hi h).1
  have hmin := uniform_cramer hA hu w v hv M H hd hcol fun a ha b' hb' c hc d hd he =>
    hT _ ⟨by simp only [map_sub, map_add, hv _ ha, hv _ hb', hv _ hc, hv _ hd, he, sub_self],
      htr _ ha _ hb' _ hc _ hd⟩
  let c (i : ι ⊕ κ) : ℝ := if i ∈ univ \ I then 6 else 1
  have hc (i) : 1 ≤ c i := by unfold c; split <;> norm_num
  have cost (i) : Priced p r b (c i) (M.col i) := by
    by_cases hi : i ∈ I
    · simpa [c, hi] using (hq i hi).2
    have hci : c i = 6 := by simp [c, hi]
    rw [hci]
    by_cases hi' : i ∈ H
    · exact (ht i hi' hi).2
    rw [he i hi']
    exact unit_priced hp hr hb i
  have hc' : ∏ i, c i ≤ 6 ^ Fintype.card ρ := by
    unfold c
    rw [prod_ite_mem univ (univ \ I) (fun _ => (6 : ℝ)), univ_inter, prod_const]
    exact pow_le_pow_right₀ (by norm_num) rank
  have hb' : 0 < b := by linarith
  have hr' (k) := zero_lt_one.trans_le (hr k)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin)
    (prod_nonneg (fun i _ => (hp i).1.le))).trans ?_
  refine (priced_det M p r b c (fun i => (hp i).1) hr' hb' hc cost).trans ?_
  have hprod := prod_pos (s := univ) (fun k _ => hr' k)
  gcongr

end RemainderIteration

/-! ## Scaling the error coordinates by their total mass -/

section Scaling

variable {ι : Type*} [Fintype ι]

/-- A single bound for all coordinates, including each of the error pools. -/
def Scaled (p : ι → ℝ) (b : ℝ) (u : ι → ℤ) : Prop :=
  ∀ (l : ℝ) (z : ι → ℝ), -1 ≤ l → l ≤ 0 → (∀ i, l ≤ z i ∧ z i ≤ l + 1) →
    |∑ i, (u i : ℝ) * (p i * z i)| ≤ b

variable [DecidableEq ι]
/-- Divide each column by its own bound before applying the simplex estimate. -/
lemma scaled_det (M : Matrix ι ι ℤ) (p c : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hc : ∀ j, 0 < c j)
    (h : ∀ j, Scaled p (c j) (M.col j)) :
    (M.det.natAbs : ℝ) * ∏ i, p i ≤ ∏ j, c j := by
  let A := M.map (fun x : ℤ => (x : ℝ))
  let B := Matrix.of (fun i j => (c j)⁻¹ * A i j)
  let N := Matrix.of (fun i j => p i * B i j)
  have hn : ShortColumns N (fun _ => False) := by
    refine ⟨fun _ h => h.elim, ?_⟩
    intro j z _ hfst hsnd
    obtain ⟨l, hl, hl', hle⟩ := score_interval z hfst hsnd
    have eq (i) : N i j * z i = ((M.col j i : ℝ) * (p i * z i)) / c j := by
      change p i * ((c j)⁻¹ * (M i j : ℝ)) * z i = (M i j : ℝ) * (p i * z i) / c j
      ring
    simp_rw [eq, ← sum_div]
    rw [abs_div, abs_of_pos (hc j), div_le_iff₀ (hc j), one_mul]
    exact h j l z hl hl' hle
  have hN := hn.det_le
  have e : N.det = (∏ i, p i) * ((∏ j, (c j)⁻¹) * (M.det : ℝ)) := by
    rw [Int.cast_det, ← det_mul_row (fun j => (c j)⁻¹), ← det_mul_column p]
  rw [e, abs_mul, abs_mul, abs_of_pos (prod_pos (fun i _ => hp i)),
    abs_of_pos (prod_pos (fun j _ => inv_pos.mpr (hc j))), prod_inv_distrib] at hN
  have hc' := prod_pos (s := univ) (fun j _ => hc j)
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  field_simp at hN
  linarith only [hN]

private lemma scaled_unit {p : ι → ℝ} {c : ℝ}
    (hp : ∀ i, 0 < p i ∧ p i ≤ c) (i : ι) : Scaled p c (Pi.single i 1) := by
  intro l z hl hl' hz
  simp only [Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, abs_mul]
  rw [abs_of_pos (hp i).1]
  refine (mul_le_of_le_one_right (hp i).1.le ?_).trans (hp i).2
  exact abs_le.mpr ⟨hl.trans (hz i).1, (hz i).2.trans (by linarith)⟩

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G] {A : Finset G}

omit [AddCommGroup G] [DecidableEq G] [Finite G] [Fintype ι] [DecidableEq ι] in
private lemma box_maximum {h : ℕ} (U : Fin h → Finset G) (hne : ∀ j, (U j).Nonempty)
    (f : Fin h → G → ι → ℤ) (I : Finset ι) :
    ∃ a : Fin h → G, (∀ j, a j ∈ U j) ∧
      ∀ b : Fin h → G, (∀ j, b j ∈ U j) →
        (∀ i ∈ I, ∑ j, f j (b j) i = ∑ j, f j (a j) i) →
        ∀ j, ∀ i ∈ I, f j (b j) i = f j (a j) i := by
  classical
  induction I using Finset.induction_on generalizing U with
  | empty =>
    choose a ha using hne
    exact ⟨a, ha, by simp⟩
  | @insert i I _ ih =>
    choose z hz hm using fun j => exists_max_image (U j) (fun x => f j x i) (hne j)
    let T (j) := (U j).filter fun x => f j x i = f j (z j) i
    have ht (j) : (T j).Nonempty := ⟨z j, mem_filter.mpr ⟨hz j, rfl⟩⟩
    obtain ⟨a, ha, h⟩ := ih T ht
    refine ⟨a, fun j => (mem_filter.mp (ha j)).1, ?_⟩
    intro b hb hs
    have hle (j) (_ : j ∈ univ) : f j (b j) i ≤ f j (a j) i :=
      (hm j (b j) (hb j)).trans_eq (mem_filter.mp (ha j)).2.symm
    have he (j) := (sum_eq_sum_iff_of_le hle).mp (hs i (mem_insert_self _ _)) j (mem_univ _)
    have hb' (j) : b j ∈ T j :=
      mem_filter.mpr ⟨hb j, (he j).trans (mem_filter.mp (ha j)).2⟩
    intro j k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact he j
    exact h b hb' (fun k hk => hs k (mem_insert_of_mem hk)) j k hk

omit [DecidableEq G] [Finite G] in
/-- Pay for independent rules at rate b and the completion at rate c. -/
private lemma scaled_relations {ρ : Type*} [Fintype ρ] {p : ι → ℝ} {b c : ℝ}
    (v : (ι → ℤ) →ₗ[ℤ] G) (hp : ∀ i, 0 < p i ∧ p i ≤ c)
    (hb : 0 < b) (hbc : b ≤ c) (roots : ρ → ι → ℤ)
    (hspan : ∀ f : (ι → ℤ) →ₗ[ℤ] ℤ, (∀ j, f (roots j) = 0) →
      (∀ u, v u = 0 → Scaled p b u → f u = 0) → ∀ u, f u = 0)
    (hmin : ∀ (M : Matrix ι ι ℤ) (H : Finset ι), M.det ≠ 0 →
      (∀ i ∈ H, v (M.col i) = 0) →
      (∀ u, v u = 0 → Scaled p c u → ∀ i ∉ H, M.cramer u i = 0) →
      (Nat.card G).minFac ≤ M.det.natAbs) :
    ((Nat.card G).minFac : ℝ) * ∏ i, p i ≤ b ^ Fintype.card ι * (c /
      b) ^ Fintype.card ρ := by
  let Q (u : ι → ℤ) := v u = 0 ∧ Scaled p b u
  let T (u : ι → ℤ) := v u = 0 ∧ Scaled p c u
  obtain ⟨M, I, H, hd, hs, hq, ht, he, hQ, hT⟩ := complete_rules Q T
  have rank := cramer_rank M hd I roots (fun f hf h => hspan f hf fun u hv hu =>
    h u (hQ u ⟨hv, hu⟩))
  have hcol (i) (hi : i ∈ H) : v (M.col i) = 0 := by
    by_cases h : i ∈ I
    · exact (hq i h).1
    exact (ht i hi h).1
  have hmin' := hmin M H hd hcol fun u hv hs => hT u ⟨hv, hs⟩
  let d (i : ι) := b * (if i ∈ univ \ I then c / b else 1)
  have hc := hb.trans_le hbc
  have hd' (i) : 0 < d i := by unfold d; split <;> positivity
  have cost (i) : Scaled p (d i) (M.col i) := by
    by_cases hi : i ∈ I
    · simpa [d, hi] using (hq i hi).2
    have hdi : d i = c := by simp [d, hi]; field_simp
    rw [hdi]
    by_cases hi' : i ∈ H
    · exact (ht i hi' hi).2
    rw [he i hi']
    exact scaled_unit hp i
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin')
    (prod_nonneg (fun i _ => (hp i).1.le))).trans ?_
  refine (scaled_det M p d (fun i => (hp i).1) hd' cost).trans ?_
  unfold d
  rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem univ (univ \ I)
    (fun _ => c / b), univ_inter, prod_const]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_div hb).mpr hbc) rank)
    (by positivity)

omit [DecidableEq ι] in
/-- Pay for independent rules at rate b and the completion at rate c. -/
lemma uniform_scaled {ρ : Type*} [Fintype ρ] {p : ι → ℝ} {b c : ℝ}
    (hA : A.Nonempty) (hu : Uniform A 3 2)
    (v : (ι → ℤ) →ₗ[ℤ] G) (hp : ∀ i, 0 < p i ∧ p i ≤ c)
    (hb : 0 < b) (hbc : b ≤ c) (roots : ρ → ι → ℤ)
    (hspan : ∀ f : (ι → ℤ) →ₗ[ℤ] ℤ, (∀ j, f (roots j) = 0) →
      (∀ u, v u = 0 → Scaled p b u → f u = 0) → ∀ u, f u = 0)
    (w : G → ι → ℤ) (hv : ∀ a ∈ A, v (w a) = a)
    (htr : ∀ a ∈ A, ∀ a' ∈ A, ∀ a'' ∈ A, ∀ d ∈ A,
      Scaled p c (w a' + w a'' + w d - (w a + w a + w a))) :
    ((Nat.card G).minFac : ℝ) * ∏ i, p i ≤ b ^ Fintype.card ι * (c /
      b) ^ Fintype.card ρ := by
  classical
  refine scaled_relations v hp hb hbc roots hspan ?_
  intro M H hd hcol hT
  apply uniform_cramer hA hu w v hv M H hd hcol
  intro a ha b' hb' c hc d hd he
  exact hT _ (by simp only [map_sub, map_add, hv _ ha, hv _ hb', hv _ hc, hv _ hd, he,
    sub_self]) (htr _ ha _ hb' _ hc _ hd)

omit [DecidableEq G] [Finite G] in
/-- Among bases made of relations at the indicated prices and standard basis vectors, minimize
the total price, charging an extra unit to every standard basis vector. A cheaper relation has
zero Cramer coordinate at each more expensive column. -/
private lemma complete_levels {p d : ι → ℝ} {c : ℝ}
    (v : (ι → ℤ) →ₗ[ℤ] G) (hp : ∀ i, 0 < p i ∧ p i ≤ c)
    (hc : 0 < c) (hd : ∀ i, 0 < d i ∧ d i ≤ c) :
    ∃ (M : Matrix ι ι ℤ) (H : Finset ι) (w : ι → ℝ), M.det ≠ 0 ∧
      (∀ i ∈ H, v (M.col i) = 0) ∧ (∀ i, 0 < w i ∧ w i ≤ c) ∧
      (∀ i, Scaled p (w i) (M.col i)) ∧
      (∀ u, v u = 0 → Scaled p c u → ∀ i ∉ H, M.cramer u i = 0) ∧
      (∀ j u, v u = 0 → Scaled p (d j) u → ∀ i, d j < w i → M.cramer u i = 0) := by
  classical
  let rate (x : Option ι) := x.elim c d
  have rate_bounds (x) : 0 < rate x ∧ rate x ≤ c := by
    cases x with
    | none => exact ⟨hc, le_rfl⟩
    | some j => exact hd j
  let score (x : Option (Option ι)) := x.elim (c + 1) rate
  let ok (j : ι) (u : ι → ℤ) (x : Option (Option ι)) :=
    x.elim (u = Pi.single j 1) (fun y => v u = 0 ∧ Scaled p (rate y) u)
  let S := (univ : Finset (ι → Option (Option ι))).filter
    (fun g => ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧ ∀ i, ok i (M.col i) (g i))
  have mem (g) : g ∈ S ↔ ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧
    ∀ i, ok i (M.col i) (g i) := by
    simp [S]
  have hn : S.Nonempty := by
    refine ⟨fun _ => none, (mem _).mpr ⟨1, by simp, ?_⟩⟩
    intro i
    change (1 : Matrix ι ι ℤ).col i = Pi.single i 1
    ext j
    simp [Matrix.col, one_apply, Pi.single_apply]
  obtain ⟨g, hg, hmin⟩ := exists_min_image S (fun g => ∑ i, score (g i)) hn
  obtain ⟨M, hM, hok⟩ := (mem _).mp hg
  have replace (i : ι) (u : ι → ℤ) (k : Option ι)
      (hv : v u = 0) (hu : Scaled p (rate k) u) (hlt : rate k < score (g i)) :
      M.cramer u i = 0 := by
    rw [cramer_apply]
    by_contra hd'
    let g' := Function.update g i (some k)
    have hg' : g' ∈ S := by
      refine (mem _).mpr ⟨M.updateCol i u, hd', ?_⟩
      intro j
      by_cases h : j = i
      · subst j
        rw [show (M.updateCol i u).col i = u by ext; simp,
          show g' i = some k from Function.update_self ..]
        exact ⟨hv, hu⟩
      rw [show (M.updateCol i u).col j = M.col j by ext; simp [Matrix.col, h],
        show g' j = g j from Function.update_of_ne h ..]
      exact hok j
    have less : (∑ j, score (g' j)) < ∑ j, score (g j) := by
      have e : score (g' i) = rate k := by rw [show g' i = some k from Function.update_self ..]; rfl
      refine sum_lt_sum ?_ ⟨i, mem_univ _, e.trans_lt hlt⟩
      intro j _
      by_cases h : j = i
      · subst j; exact (e.trans_lt hlt).le
      rw [show g' j = g j from Function.update_of_ne h ..]
    exact less.not_ge (hmin _ hg')
  let H := univ.filter fun i => (g i).isSome
  let w (i) := (g i).elim c rate
  have le (i) : w i ≤ score (g i) := by
    dsimp only [w, score]
    cases g i <;> simp
  refine ⟨M, H, w, hM, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h := hok i
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hi).2
    rw [e] at h
    exact h.1
  · intro i
    unfold w
    cases g i with
    | none => exact ⟨hc, le_rfl⟩
    | some j => exact rate_bounds j
  · intro i
    have h := hok i
    unfold w
    cases e : g i with
    | none =>
      rw [e] at h
      change M.col i = Pi.single i 1 at h
      rw [h]
      exact scaled_unit hp i
    | some j =>
      rw [e] at h
      exact h.2
  · intro u hv hu i hi
    have h : g i = none := by simpa [H] using hi
    exact replace i u none hv hu (by rw [h]; exact lt_add_one c)
  intro j u hv hu i hi
  exact replace i u (some j) hv hu (hi.trans_le (le i))

omit [DecidableEq ι] in
private lemma profile_product {d w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ t, (univ.filter fun i => t ≤ w i).card ≤ (univ.filter fun i => t ≤ d i).card) :
    ∏ i, w i ≤ ∏ i, d i := by
  classical
  have hmatch : ∃ f : ι → ι, Function.Injective f ∧ ∀ i, w i ≤ d (f i) := by
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective
      (fun i j => w i ≤ d j)).mp
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨i, hi, hmin⟩ := exists_min_image S w hn
    refine (card_le_card ?_).trans ((h (w i)).trans (card_le_card ?_))
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, hmin _ hj⟩
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, i, hi, (mem_filter.mp hj).2⟩
  obtain ⟨f, hf, hle⟩ := hmatch
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  exact (prod_le_prod₀ (fun i _ => (hw i).le) (fun i _ => hle i)).trans_eq (e.prod_comp d)

omit [DecidableEq G] [Finite G] in
/-- A separate cost for every coordinate. The test at level t sets all higher priced roots to
zero before imposing the cheaper relations. -/
lemma scaled_levels {p d : ι → ℝ} {c : ℝ} (v : (ι → ℤ) →ₗ[ℤ] G)
    (hp : ∀ i, 0 < p i ∧ p i ≤ c) (hc : 0 < c) (hd : ∀ i, 0 < d i ∧ d i ≤ c)
    (roots : ι → ι → ℤ)
    (hspan : ∀ t, t ≤ c → ∀ (f : (ι → ℤ) →ₗ[ℤ] ℤ),
      (∀ i, t ≤ d i → f (roots i) = 0) →
      (∀ j, d j < t → ∀ u, v u = 0 → Scaled p (d j) u → f u = 0) → ∀ u, f u = 0)
    (hmin : ∀ (M : Matrix ι ι ℤ) (H : Finset ι), M.det ≠ 0 →
      (∀ i ∈ H, v (M.col i) = 0) →
      (∀ u, v u = 0 → Scaled p c u → ∀ i ∉ H, M.cramer u i = 0) →
      (Nat.card G).minFac ≤ M.det.natAbs) :
    ((Nat.card G).minFac : ℝ) * ∏ i, p i ≤ ∏ i, d i := by
  classical
  obtain ⟨M, H, w, hM, hcol, hw, cost, htop, hlevel⟩ := complete_levels v hp hc hd
  have bound := hmin M H hM hcol htop
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound)
    (prod_nonneg (fun i _ => (hp i).1.le))).trans ?_
  refine (scaled_det M p w (fun i => (hp i).1) (fun i => (hw i).1) cost).trans
    (profile_product (fun i => (hw i).1) ?_)
  intro t
  by_cases ht : t ≤ c
  · let I := univ.filter fun i => w i < t
    let R := univ.filter fun i => t ≤ d i
    have eq : univ.filter (fun i => t ≤ w i) = univ \ I := by ext; simp [I]
    rw [eq, ← Fintype.card_coe R]
    apply cramer_rank M hM I (fun j : ↥R => roots j)
    intro f hf h
    apply hspan t ht f
    · intro i hi
      exact hf ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    intro j hj u hv hu
    apply h
    intro i hi
    have hle : t ≤ w i := by simpa [I] using hi
    exact hlevel j u hv hu i (hj.trans_le hle)
  have eq : univ.filter (fun i => t ≤ w i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact ht ((mem_filter.mp hi).2.trans (hw i).2)
  rw [eq, card_empty]
  exact Nat.zero_le _

omit [DecidableEq G] in
private lemma box_minFac {p : ι → ℝ} {c : ℝ}
    {U : Fin 3 → Finset G} (hne : ∀ j, (U j).Nonempty) (hu : ClosedBox U)
    (v : (ι → ℤ) →ₗ[ℤ] G)
    (x : Fin 3 → G) (w : Fin 3 → G → ι → ℤ)
    (hv : ∀ j, ∀ a ∈ U j, v (w j a) = a - x j)
    (htr : ∀ a b : Fin 3 → G, (∀ j, a j ∈ U j) → (∀ j, b j ∈ U j) →
      Scaled p c ((∑ j, w j (b j)) - ∑ j, w j (a j)))
    (M : Matrix ι ι ℤ) (H : Finset ι) (hd : M.det ≠ 0)
    (hcol : ∀ i ∈ H, v (M.col i) = 0)
    (hT : ∀ u, v u = 0 → Scaled p c u → ∀ i ∉ H, M.cramer u i = 0) :
    (Nat.card G).minFac ≤ M.det.natAbs := by
  classical
  let f (j : Fin 3) (a : G) := M.cramer (w j a)
  obtain ⟨a, ha, hmax⟩ := box_maximum U hne f (univ \ H)
  obtain ⟨z, hz, hne, he⟩ := hu a ha
  have hs (y : Fin 3 → G) (hy : ∀ j, y j ∈ U j) :
      v (∑ j, w j (y j)) = (∑ j, y j) - ∑ j, x j := by
    rw [map_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => hv j _ (hy j)
  have hv_eq : v ((∑ j, w j (z j)) - ∑ j, w j (a j)) = 0 := by
    rw [map_sub, hs _ hz, hs _ ha, he, sub_self]
  have heq := hmax z hz fun i hi => by
    have h := hT _ hv_eq (htr a z ha hz) i (mem_sdiff.mp hi).2
    simpa only [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, sub_eq_zero, f] using h
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ a j := Function.ne_iff.mp hne
  have hn : ∀ i ∉ H, M.cramer (w j (z j) - w j (a j)) i = 0 := by
    intro i hi
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    exact heq j i (mem_sdiff.mpr ⟨mem_univ _, hi⟩)
  have hk := cramer_kills M H v hcol _ hn
  rw [map_sub, hv _ _ (hz j), hv _ _ (ha j), sub_sub_sub_cancel_right] at hk
  exact minFac_le_det hj hd hk

omit [DecidableEq ι] [DecidableEq G] in
/-- A closed box of translates with one rate for the alphabet and another for the roots. -/
lemma box_scaled {ρ : Type*} [Fintype ρ] {p : ι → ℝ} {b c : ℝ}
    {U : Fin 3 → Finset G} (hne : ∀ j, (U j).Nonempty) (hu : ClosedBox U)
    (v : (ι → ℤ) →ₗ[ℤ] G) (hp : ∀ i, 0 < p i ∧ p i ≤ c)
    (hb : 0 < b) (hbc : b ≤ c) (roots : ρ → ι → ℤ)
    (hspan : ∀ f : (ι → ℤ) →ₗ[ℤ] ℤ, (∀ j, f (roots j) = 0) →
      (∀ u, v u = 0 → Scaled p b u → f u = 0) → ∀ u, f u = 0)
    (x : Fin 3 → G) (w : Fin 3 → G → ι → ℤ)
    (hv : ∀ j, ∀ a ∈ U j, v (w j a) = a - x j)
    (htr : ∀ a b : Fin 3 → G, (∀ j, a j ∈ U j) → (∀ j, b j ∈ U j) →
      Scaled p c ((∑ j, w j (b j)) - ∑ j, w j (a j))) :
    ((Nat.card G).minFac : ℝ) * ∏ i, p i ≤ b ^ Fintype.card ι * (c /
      b) ^ Fintype.card ρ := by
  classical
  exact scaled_relations v hp hb hbc roots hspan (box_minFac hne hu v x w hv htr)

omit [DecidableEq ι] [DecidableEq G] in
/-- Determinant estimate for a closed box with a separate price bound on each coordinate. -/
lemma box_levels {p d : ι → ℝ} {c : ℝ}
    {U : Fin 3 → Finset G} (hne : ∀ j, (U j).Nonempty) (hu : ClosedBox U)
    (v : (ι → ℤ) →ₗ[ℤ] G)
    (hp : ∀ i, 0 < p i ∧ p i ≤ c) (hc : 0 < c) (hd : ∀ i, 0 < d i ∧ d i ≤ c)
    (roots : ι → ι → ℤ)
    (hspan : ∀ t, t ≤ c → ∀ (f : (ι → ℤ) →ₗ[ℤ] ℤ),
      (∀ i, t ≤ d i → f (roots i) = 0) →
      (∀ j, d j < t → ∀ u, v u = 0 → Scaled p (d j) u → f u = 0) → ∀ u, f u = 0)
    (x : Fin 3 → G) (w : Fin 3 → G → ι → ℤ)
    (hv : ∀ j, ∀ a ∈ U j, v (w j a) = a - x j)
    (htr : ∀ a b : Fin 3 → G, (∀ j, a j ∈ U j) → (∀ j, b j ∈ U j) →
      Scaled p c ((∑ j, w j (b j)) - ∑ j, w j (a j))) :
    ((Nat.card G).minFac : ℝ) * ∏ i, p i ≤ ∏ i, d i := by
  classical
  exact scaled_levels v hp hc hd roots hspan (box_minFac hne hu v x w hv htr)

end Scaling

end TripleSums
