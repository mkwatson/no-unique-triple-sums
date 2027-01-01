/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import TripleSums.WingAbsorption
public import TripleSums.Triangles

/-!
A determinant estimate gives a first bound on the number of letters before compression.
(Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Matrix
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/- Maximize the sum of squares of the scores. Equality in Jensen's
inequality forces a collision simultaneous in all coordinates. -/
omit [Fintype ι] [DecidableEq ι] in
lemma simultaneous_maximum (hA : A.Nonempty) (hu : Uniform A 3 2)
    (f : G → ι → ℤ) (I : Finset ι)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, b + c + d = a + a + a →
      ∀ i ∈ I, f b i + f c i + f d i = f a i + f a i + f a i) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∀ i ∈ I, f a i = f b i := by
  obtain ⟨a, ha, hm⟩ := exists_max_image A (fun x => ∑ i ∈ I, f x i ^ 2) hA
  obtain ⟨b, hb, c, hc, d, hd, e, hne⟩ := alternative hu ha ha
  have hsame (x y z) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
      (he : x + y + z = a + a + a) : ∀ i ∈ I, f a i = f x i := by
    have h (i) (hi : i ∈ I) :
        (f a i - f x i) ^ 2 + 3 * f a i ^ 2 ≤ f x i ^ 2 + f y i ^ 2 + f z i ^ 2 := by
      have hh := congrArg (· * f a i) (hf a ha x hx y hy z hz he i hi)
      nlinarith only [hh, sq_nonneg (f a i - f y i), sq_nonneg (f a i - f z i)]
    have hle := sum_le_sum h
    simp only [sum_add_distrib, ← mul_sum] at hle
    have hzero : ∑ i ∈ I, (f a i - f x i) ^ 2 = 0 := by
      have hnn := sum_nonneg (s := I) (fun i _ => sq_nonneg (f a i - f x i))
      linarith only [hle, hnn, hm x hx, hm y hy, hm z hz]
    intro i hi
    have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f a i - f x i))).mp hzero i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  refine ⟨a, ha, ?_⟩
  by_cases hb' : a = b
  · by_cases hc' : a = c
    · exact ⟨d, hd, fun h => hne (by rw [← h, ← hc', ← hb']),
        hsame d b c hd hb hc (by rw [← e]; ac_rfl)⟩
    exact ⟨c, hc, hc', hsame c d b hc hd hb (by rw [← e]; ac_rfl)⟩
  exact ⟨b, hb, hb', hsame b c d hb hc hd e⟩

/-- Replace as many coordinate columns as possible by relations, keeping the determinant
nonzero. Each remaining coordinate has zero Cramer numerator on every relation. -/
lemma complete_relations (Q : (ι → ℤ) → Prop) :
    ∃ (M : Matrix ι ι ℤ) (I : Finset ι), M.det ≠ 0 ∧
      (∀ i ∈ I, Q (fun j => M j i)) ∧
      (∀ i ∉ I, (fun j => M j i) = (1 : Matrix ι ι ℤ)ᵀ i) ∧
      (∀ u, Q u → ∀ i ∉ I, M.cramer u i = 0) := by
  classical
  let P (I : Finset ι) := ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧
    (∀ i ∈ I, Q (fun j => M j i)) ∧
    (∀ i ∉ I, (fun j => M j i) = (1 : Matrix ι ι ℤ)ᵀ i)
  let S := (univ : Finset ι).powerset.filter P
  have hmem (I : Finset ι) : I ∈ S ↔ P I := by simp [S]
  have hn : S.Nonempty := ⟨∅, (hmem _).mpr ⟨1, by simp, by simp, fun _ _ => rfl⟩⟩
  obtain ⟨I, hi, hm⟩ := exists_max_image S card hn
  obtain ⟨M, hd, hq, he⟩ := (hmem _).mp hi
  refine ⟨M, I, hd, hq, he, ?_⟩
  intro u hu i h
  rw [cramer_apply]
  by_contra hdet
  have hin : insert i I ∈ S := by
    refine (hmem _).mpr ⟨M.updateCol i u, hdet, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using hu
      have hne : j ≠ i := fun e => h (e ▸ hj)
      simpa only [updateCol_ne hne] using hq _ hj
    intro j hj
    simp only [mem_insert, not_or] at hj
    simpa only [updateCol_ne hj.1] using he j hj.2
  simpa [h] using hm _ hin

omit [DecidableEq G] in
lemma cramer_kills (M : Matrix ι ι ℤ) (I : Finset ι) (v : (ι → ℤ) →ₗ[ℤ] G)
    (hv : ∀ i ∈ I, v (fun j => M j i) = 0)
    (u : ι → ℤ) (hu : ∀ i ∉ I, M.cramer u i = 0) :
    M.det • v u = 0 := by
  have he : M.mulVec (M.cramer u) = ∑ i, M.cramer u i • (fun j => M j i) := by
    ext j
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [← map_smul, ← mulVec_cramer, he, map_sum]
  apply sum_eq_zero
  intro i _
  rw [map_smul]
  by_cases hi : i ∈ I
  · rw [hv i hi, smul_zero]
  rw [hu i hi, zero_smul]

omit [DecidableEq ι] in
lemma eigen_product_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (ht : ∑ i, x i ≤ (Fintype.card ι : ℝ) * 81) :
    ∏ i, x i ≤ 81 ^ Fintype.card ι := by
  have he (i : ι) : x i ≤ 81 * Real.exp (x i / 81 - 1) :=
    by linarith only [Real.add_one_le_exp (x i / 81 - 1)]
  apply (prod_le_prod₀ (s := univ) (fun i _ => hx i) (fun i _ => he i)).trans
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum]
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  linarith only [ht]

/-- A determinant estimate from the arithmetic mean of the eigenvalues of the Gram matrix. The
constant nine is sufficient for the first size bound. -/
lemma gram_det_bound (M : Matrix ι ι ℝ) (h : ∀ i, ∑ j, M j i ^ 2 ≤ 81) :
    |M.det| ≤ 9 ^ Fintype.card ι := by
  have hp := posSemidef_conjTranspose_mul_self M
  have ht : (Mᴴ * M).trace ≤ (Fintype.card ι : ℝ) * 81 := by
    simp only [Matrix.trace, diag_apply, mul_apply, conjTranspose_apply, star_trivial, ← sq]
    simpa using sum_le_sum (s := univ) (fun i _ => h i)
  have ht' := hp.1.trace_eq_sum_eigenvalues
  have hd := hp.1.det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at ht' hd
  rw [ht'] at ht
  have hdet := eigen_product_le hp.eigenvalues_nonneg ht
  rw [← hd, det_mul, det_conjTranspose, star_trivial] at hdet
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [sq_abs, sq M.det, ← pow_mul, mul_comm (Fintype.card ι), pow_mul]
  norm_num
  exact hdet

lemma scaled_det_bound (M : Matrix ι ι ℤ) (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i)
    (h : ∀ i, ∑ j, ((M j i : ℝ) / w j) ^ 2 ≤ 81) :
    (M.det.natAbs : ℝ) ≤ (∏ i, w i) * 9 ^ Fintype.card ι := by
  let A := (Int.castRingHom ℝ).mapMatrix M
  let N := Matrix.of (fun i j => (w i)⁻¹ * A i j)
  have hn : ∀ i, ∑ j, N j i ^ 2 ≤ 81 := by
    intro i
    simpa [N, A, div_eq_mul_inv, mul_comm] using h i
  have hN := gram_det_bound N hn
  have hp : 0 < ∏ i, w i := prod_pos (fun i _ => lt_of_lt_of_le zero_lt_one (hw i))
  have heq : A.det = (M.det : ℝ) := ((Int.castRingHom ℝ).map_det M).symm
  unfold N at hN
  rw [det_mul_column, heq, prod_inv_distrib, abs_mul, abs_of_pos (inv_pos.mpr hp)] at hN
  have ha : (M.det.natAbs : ℝ) = |(M.det : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [ha]
  exact (inv_mul_le_iff₀ hp).mp hN

omit [DecidableEq G] in
lemma minFac_le_det [Finite G] {a b : G} (hne : a ≠ b) {D : ℤ} (hd : D ≠ 0)
    (he : D • (a - b) = 0) : (Nat.card G).minFac ≤ D.natAbs := by
  have hdv : addOrderOf (a - b) ∣ D.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (addOrderOf_dvd_iff_zsmul_eq_zero.mpr he)
  have hp := (isOfFinAddOrder_of_finite (a - b)).addOrderOf_pos
  have hn : addOrderOf (a - b) ≠ 1 := fun h =>
    sub_ne_zero.mpr hne (by simpa [h] using addOrderOf_nsmul_eq_zero (a - b))
  exact (Nat.minFac_le_of_dvd (by omega : 2 ≤ addOrderOf (a - b))
    (addOrderOf_dvd_natCard _)).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdv)

omit [DecidableEq ι] in
/-- A uniform set represented by short integral words has a small prime divisor of the group
order. Rescaling is allowed separately in each coordinate. -/
lemma uniform_det_bound [Finite G] (hA : A.Nonempty) (hu : Uniform A 3 2)
    (W : G → ι → ℤ) (v : (ι → ℤ) →ₗ[ℤ] G) (hv : ∀ a ∈ A, v (W a) = a)
    (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i)
    (hrow : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      ∑ j, (((W b + W c + W d - (W a + W a + W a)) j : ℝ) / w j) ^ 2 ≤ 81) :
    ((Nat.card G).minFac : ℝ) ≤ (∏ i, w i) * 9 ^ Fintype.card ι := by
  classical
  let Q (u : ι → ℤ) := v u = 0 ∧ ∑ j, ((u j : ℝ) / w j) ^ 2 ≤ 81
  obtain ⟨M, I, hdet, hm, hid, hzero⟩ := complete_relations Q
  have hbound (i) : ∑ j, ((M j i : ℝ) / w j) ^ 2 ≤ 81 := by
    by_cases hi : i ∈ I
    · exact (hm _ hi).2
    have he (j) : M j i = if j = i then 1 else 0 := by
      simpa [one_apply] using congrFun (hid i hi) j
    rw [sum_eq_single i]
    · simp only [he, ite_true, Int.cast_one]
      have hw' := hw i
      have hle : 1 / w i ≤ 1 := (div_le_iff₀ (by linarith : 0 < w i)).mpr (by linarith)
      have hge : 0 ≤ 1 / w i := div_nonneg zero_le_one (zero_le_one.trans hw')
      nlinarith
    · intro j _ hj
      simp [he, hj]
    simp
  have hscore : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, b + c + d = a + a + a →
      ∀ i ∈ univ \ I, M.cramer (W b) i + M.cramer (W c) i + M.cramer (W d) i =
        M.cramer (W a) i + M.cramer (W a) i + M.cramer (W a) i := by
    intro a ha b hb c hc d hd he i hi
    have hrel : Q (W b + W c + W d - (W a + W a + W a)) :=
      ⟨by simp only [map_sub, map_add, hv a ha, hv b hb, hv c hc, hv d hd, he, sub_self],
        hrow _ ha _ hb _ hc _ hd⟩
    have h := hzero _ hrel i (mem_sdiff.mp hi).2
    simpa only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, sub_eq_zero] using h
  obtain ⟨a, ha, b, hb, hne, he⟩ :=
    simultaneous_maximum hA hu (fun x => M.cramer (W x)) (univ \ I) hscore
  have hn : ∀ i ∉ I, M.cramer (W a - W b) i = 0 := by
    intro i hi
    rw [map_sub, Pi.sub_apply, he i (mem_sdiff.mpr ⟨mem_univ _, hi⟩), sub_self]
  have heq := cramer_kills M I v (fun i hi => (hm i hi).1) _ hn
  rw [map_sub, hv _ ha, hv _ hb] at heq
  exact (Nat.cast_le.mpr (minFac_le_det hne hdet heq)).trans (scaled_det_bound M w hw hbound)

omit [DecidableEq ι] in
lemma pair_norm (u v : ι → ℤ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, u i = 2) (ht : ∑ i, v i = 2) :
    ∑ i, ((u i : ℝ) - v i) ^ 2 ≤ 8 := by
  have aux (x : ι → ℤ) (hx : ∀ i, 0 ≤ x i) (h : ∑ i, x i = 2) :
      ∑ i, (x i : ℝ) ^ 2 ≤ 4 := by
    have h' : ∑ i, (x i : ℝ) = 2 := by exact_mod_cast h
    have hnn (i) : 0 ≤ (x i : ℝ) := by exact_mod_cast hx i
    apply (sum_sq_le_sq_sum_of_nonneg (s := univ) fun i _ => hnn i).trans
    rw [h']
    norm_num
  calc
    _ ≤ ∑ i, ((u i : ℝ) ^ 2 + (v i : ℝ) ^ 2) := by
      refine sum_le_sum fun i _ => ?_
      have h : (0 : ℝ) ≤ (u i : ℝ) * v i := by exact_mod_cast mul_nonneg (hu i) (hv i)
      linarith only [h]
    _ ≤ _ := by rw [sum_add_distrib]; linarith only [aux u hu hs, aux v hv ht]

omit [DecidableEq ι] in
lemma pool_norm {r : ℕ} (u v : ι → ℤ)
    (hu : ∑ i, (u i).natAbs ≤ r) (hv : ∑ i, (v i).natAbs ≤ r) :
    ∑ i, (((u i : ℝ) - v i) / (4 * r + 1)) ^ 2 ≤ 1 / 4 := by
  have aux (x : ι → ℤ) (hx : ∑ i, (x i).natAbs ≤ r) :
      ∑ i, |(x i : ℝ)| ≤ r := by
    have he : ∀ i, |(x i : ℝ)| = ((x i).natAbs : ℝ) :=
      fun i => by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    simp_rw [he]
    exact_mod_cast hx
  have h : ∑ i, |(u i : ℝ) - v i| ≤ 2 * r := by
    have hle := sum_le_sum (s := univ) (fun i _ => abs_sub (u i : ℝ) (v i : ℝ))
    rw [sum_add_distrib] at hle
    linarith only [hle, aux u hu, aux v hv]
  have hsq := sum_sq_le_sq_sum_of_nonneg (s := univ)
    (fun i _ => abs_nonneg ((u i : ℝ) - v i))
  simp only [sq_abs] at hsq
  simp only [div_pow, ← sum_div]
  rw [div_le_iff₀ (by positivity)]
  have hn := sum_nonneg (s := univ) (fun i _ => abs_nonneg ((u i : ℝ) - v i))
  nlinarith only [hsq, pow_le_pow_left₀ hn h 2, Nat.cast_nonneg (α := ℝ) r]

omit [DecidableEq ι] in
lemma triple_norm (a b c d : ι → ℤ) (w : ι → ℝ)
    (hb : ∑ i, (((b i : ℝ) - a i) / w i) ^ 2 ≤ 9)
    (hc : ∑ i, (((c i : ℝ) - a i) / w i) ^ 2 ≤ 9)
    (hd : ∑ i, (((d i : ℝ) - a i) / w i) ^ 2 ≤ 9) :
    ∑ i, (((b + c + d - (a + a + a)) i : ℝ) / w i) ^ 2 ≤ 81 := by
  have h (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) :=
    by linarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have hle := sum_le_sum (s := univ) (fun i _ =>
    h (((b i : ℝ) - a i) / w i) (((c i : ℝ) - a i) / w i) (((d i : ℝ) - a i) / w i))
  simp only [← mul_sum, sum_add_distrib] at hle
  apply le_trans (le_of_eq (sum_congr rfl ?_)) (hle.trans (by linarith only [hb, hc, hd]))
  intro i _
  simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
  ring

lemma pair_coordinates {Y : Finset G} {x : G} (hx : x ∈ Y + Y) :
    ∃ u : ↥Y → ℤ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 2 ∧ ∑ i, u i • i.val = x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
  let e (x i : ↥Y) : ℤ := if i = x then 1 else 0
  have hsum (x : ↥Y) : ∑ i, e x i = 1 := by simp [e]
  have he (x : ↥Y) : ∑ i, e x i • i.val = x.val := by simp [e, ite_smul]
  refine ⟨fun i => e ⟨a, ha⟩ i + e ⟨b, hb⟩ i, ?_, ?_, ?_⟩
  · intro i
    dsimp only [e]
    split_ifs <;> norm_num
  · rw [sum_add_distrib, hsum, hsum]
    norm_num
  simp only [add_zsmul, sum_add_distrib, he]

/-- Rough size bound for a two-pool square. The two positive letters are counted separately
from the signed error coordinates. -/
lemma square_det_bound [Finite G] (hA : A.Nonempty) (hu : Uniform A 3 2)
    {Y F P : Finset G} {r t : ℕ}
    (hc : A ⊆ Y + Y + (signedBall r F + signedBall t P)) :
    ((Nat.card G).minFac : ℝ) ≤
      ((4 * (r : ℝ) + 1) ^ F.card * (4 * (t : ℝ) + 1) ^ P.card) *
      9 ^ (Y.card + (F.card + P.card)) := by
  let ι := ↥Y ⊕ ↥F ⊕ ↥P
  let u (i : ι) : G := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) i
  let v : (ι → ℤ) →ₗ[ℤ] G :=
    { toFun := fun x => ∑ i, x i • u i
      map_add' := fun a b => by simp only [Pi.add_apply, add_zsmul, sum_add_distrib]
      map_smul' := fun a b => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_zsmul, Finset.smul_sum, RingHom.id_apply] }
  have rep (a) (ha : a ∈ A) : ∃ z : ι → ℤ, v z = a ∧
      (∀ i, 0 ≤ z (.inl i)) ∧ ∑ i, z (.inl i) = 2 ∧
      ∑ i, (z (.inr (.inl i))).natAbs ≤ r ∧ ∑ i, (z (.inr (.inr i))).natAbs ≤ t := by
    obtain ⟨y, hy, e, h, rfl⟩ := mem_add.mp (hc ha)
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.mp h
    obtain ⟨p, hp, hcard, he⟩ := pair_coordinates hy
    obtain ⟨f, hf, he'⟩ := exists_int_coords_of_mem_signedBall hb
    obtain ⟨g, hg, he''⟩ := exists_int_coords_of_mem_signedBall hc
    refine ⟨Sum.elim p (Sum.elim f g), ?_, hp, hcard, hf, hg⟩
    change (∑ i : ↥Y ⊕ ↥F ⊕ ↥P, Sum.elim p (Sum.elim f g) i • u i) = _
    simp only [Fintype.sum_sum_type, u, Sum.elim_inl, Sum.elim_inr, he, he', he'']
  choose! W hval hpos hcard hf hg using rep
  let w : ι → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 4 * r + 1) (fun _ => 4 * t + 1))
  have hw (i : ι) : 1 ≤ w i := by
    rcases i with i | i | i <;> simp [w]
  have dist (a) (ha : a ∈ A) (b) (hb : b ∈ A) :
      ∑ i, (((W b i : ℝ) - W a i) / w i) ^ 2 ≤ 9 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hcard' := pair_norm _ _ (hpos b hb) (hpos a ha) (hcard b hb) (hcard a ha)
    have hsnd := pool_norm _ _ (hf b hb) (hf a ha)
    have hother := pool_norm _ _ (hg b hb) (hg a ha)
    simp only [w, Sum.elim_inl, Sum.elim_inr, div_one]
    linarith only [hcard', hsnd, hother]
  have h := uniform_det_bound hA hu W v hval w hw fun a ha b hb c hc d hd =>
    triple_norm _ _ _ _ _ (dist a ha b hb) (dist a ha c hc) (dist a ha d hd)
  simpa [ι, w, Fintype.prod_sum_type] using h

/-- A small logarithmic cost for the two pools forces strictly more than one letter per unit of
the square-root scale. -/
lemma rough_alphabet_bound [Finite G] (hA : A.Nonempty) (hu : Uniform A 3 2)
    {Y F P : Finset G} {r t : ℕ} {s : ℝ} (hs : 0 < s)
    (hc : A ⊆ Y + Y + (signedBall r F + signedBall t P))
    (hp : Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card G).minFac : ℝ))
    (hv : F.card * (Real.log (4 * (r : ℝ) + 1) + Real.log 9) +
      P.card * (Real.log (4 * (t : ℝ) + 1) + Real.log 9) ≤ 0.01 * s) :
    1.01 * s < (Y.card : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.card G).minFac := by exact_mod_cast Nat.minFac_pos _
  have h := hp.trans_le (Real.log_le_log hpos (square_det_bound hA hu hc))
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
  push_cast at h
  have hlog_lt : 8 * Real.log 9 < 11 * Real.log 5 := by
    have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 9 ^ (8 : ℕ))
      (by norm_num : (9 : ℝ) ^ (8 : ℕ) < 5 ^ (11 : ℕ))
    rw [Real.log_pow, Real.log_pow] at hlt
    norm_num at hlt
    exact hlt
  have hrt : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hextra := log5_gt_16'
  by_contra! hY
  have hlog := mul_le_mul_of_nonneg_right hY (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9))
  have hmul := mul_le_mul_of_nonneg_right hrt.le
    (mul_nonneg (show 0 ≤ Real.log 5 by linarith only [hextra]) hs.le)
  linarith only [h, hlog, hmul, hv, hs, mul_lt_mul_of_pos_right hlog_lt hs,
    mul_lt_mul_of_pos_right hextra hs]

end TripleSums
