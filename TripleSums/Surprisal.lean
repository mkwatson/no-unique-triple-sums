/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Tactic

/-!
We prove local submodularity for weighted surprisal and use a lower tail bound to control the
sizes of fibres. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped BigOperators

section Basic

variable {W α β : Type*} [Fintype W] [DecidableEq α] [DecidableEq β]

/-- The fibre of `f` containing `w`. -/
def fibreAt (f : W → α) (w : W) : Finset W :=
  Finset.univ.filter fun u => f u = f w

/-- The `ν`-weighted probability mass of the fibre of `f` containing `w`. -/
def fibreMass (ν : W → ℝ) (f : W → α) (w : W) : ℝ :=
  ∑ u ∈ fibreAt f w, ν u

/-- Natural pointwise surprisal `-log (fibreMass ν f w)`. -/
noncomputable def surprisal (ν : W → ℝ) (f : W → α) (w : W) : ℝ :=
  -Real.log (fibreMass ν f w)

/-- Pointwise mutual information `i(f; g; w) = h(f; w) + h(g; w) - h((f, g); w)`. -/
noncomputable def pointwiseInfo (ν : W → ℝ) (f : W → α) (g : W → β) (w : W) : ℝ :=
  surprisal ν f w + surprisal ν g w - surprisal ν (fun u => (f u, g u)) w

/-- Two points lie in the same fibre exactly when their images agree. -/
lemma mem_fibreAt (f : W → α) (w u : W) : u ∈ fibreAt f w ↔ f u = f w := by
  simp [fibreAt]

/-- Every point lies in its own fibre. -/
lemma self_mem_fibreAt (f : W → α) (w : W) : w ∈ fibreAt f w := by
  simp [fibreAt]

/-- Points with the same image determine the same fibre. -/
lemma fibreAt_eq {f : W → α} {w u : W} (h : f w = f u) : fibreAt f w = fibreAt f u := by
  simp [fibreAt, h]

/-- The mass of a fibre is constant on that fibre. -/
lemma fibreMass_eq {ν : W → ℝ} {f : W → α} {w u : W} (h : f w = f u) :
    fibreMass ν f w = fibreMass ν f u := by
  simp [fibreMass, fibreAt_eq h]

/-- Positive point weights give every occupied fibre positive mass. -/
lemma fibreMass_pos {ν : W → ℝ} (hν : ∀ u, 0 < ν u) (f : W → α) (w : W) :
    0 < fibreMass ν f w := by
  unfold fibreMass
  exact Finset.sum_pos (fun u _ => hν u) ⟨w, self_mem_fibreAt f w⟩

/-- Passing to a factor can only increase the mass of the fibre through a point. -/
lemma fibreMass_mono_of_factor {ν : W → ℝ} (hν : ∀ u, 0 ≤ ν u)
    {f : W → α} {g : W → β} (hfg : ∀ u v, f u = f v → g u = g v) (w : W) :
    fibreMass ν f w ≤ fibreMass ν g w := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => hν u)
  intro u hu
  exact (mem_fibreAt g w u).mpr (hfg u w ((mem_fibreAt f w u).mp hu))

/-- Passing to a factor cannot increase pointwise surprisal. -/
lemma surprisal_le_of_factor {ν : W → ℝ} (hν : ∀ u, 0 < ν u)
    {f : W → α} {g : W → β} (hfg : ∀ u v, f u = f v → g u = g v) (w : W) :
    surprisal ν g w ≤ surprisal ν f w := by
  unfold surprisal
  have hle := fibreMass_mono_of_factor (fun u => (hν u).le) hfg w
  linarith [Real.log_le_log (fibreMass_pos hν f w) hle]

/-- Dividing the weights on a fibre by its mass gives total weight one. -/
lemma fibreMass_inv_sum {ν : W → ℝ} (hν : ∀ u, 0 < ν u) (f : W → α) (w : W) :
    ∑ u ∈ fibreAt f w, ν u * (fibreMass ν f u)⁻¹ = 1 := by
  have he : ∀ u ∈ fibreAt f w, ν u * (fibreMass ν f u)⁻¹ =
      ν u * (fibreMass ν f w)⁻¹ := by
    intro u hu
    rw [fibreMass_eq ((mem_fibreAt f w u).mp hu)]
  rw [Finset.sum_congr rfl he, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (fibreMass_pos hν f w).ne'

/-- Exchange the two coordinates in a sum over pairs with equal images. -/
lemma sum_flip_fibreAt (f : W → α) (g : W → W → ℝ) :
    ∑ w : W, ∑ u ∈ fibreAt f w, g w u = ∑ u : W, ∑ w ∈ fibreAt f u, g w u := by
  simp only [fibreAt, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [eq_comm]

end Basic

section LocalSubmod

variable {W A B C D : Type*} [Fintype W]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

/-- Weighted local submodularity of fibre probability masses. -/
theorem weighted_local_submod
    (ν : W → ℝ) (hν : ∀ w, 0 < ν w) (hsum : ∑ w : W, ν w = 1)
    (p : W → A) (q : W → B) (r : W → C) (s : W → D)
    (hp : ∀ u v, p u = p v → r u = r v)
    (hq : ∀ u v, q u = q v → r u = r v)
    (hs : ∀ u v, p u = p v → q u = q v → s u = s v) :
    ∑ w : W, ν w * ((fibreMass ν p w * fibreMass ν q w)
      / (fibreMass ν s w * fibreMass ν r w)) ≤ 1 := by
  have hterm (w : W) :
      ν w * ((fibreMass ν p w * fibreMass ν q w) / (fibreMass ν s w * fibreMass ν r w)) =
      ∑ u ∈ fibreAt p w, ν u * (fibreMass ν r u)⁻¹ *
        (ν w * (fibreMass ν s w)⁻¹ * ∑ v ∈ fibreAt q w, ν v) := by
    have he : ∀ u ∈ fibreAt p w,
        ν u * (fibreMass ν r u)⁻¹ *
          (ν w * (fibreMass ν s w)⁻¹ * ∑ v ∈ fibreAt q w, ν v) =
        ν u * ((fibreMass ν r w)⁻¹ * (ν w * (fibreMass ν s w)⁻¹ * fibreMass ν q w)) := by
      intro u hu
      rw [fibreMass_eq (hp u w ((mem_fibreAt p w u).mp hu))]
      unfold fibreMass
      ring
    rw [Finset.sum_congr rfl he, ← Finset.sum_mul]
    unfold fibreMass
    rw [div_eq_mul_inv, mul_inv]
    ring
  simp_rw [hterm]
  rw [sum_flip_fibreAt p (fun w u =>
    ν u * (fibreMass ν r u)⁻¹ *
      (ν w * (fibreMass ν s w)⁻¹ * ∑ v ∈ fibreAt q w, ν v))]
  suffices hinner : ∀ u : W,
      ∑ w ∈ fibreAt p u, ν u * (fibreMass ν r u)⁻¹ *
        (ν w * (fibreMass ν s w)⁻¹ * ∑ v ∈ fibreAt q w, ν v) ≤ ν u by
    exact (Finset.sum_le_sum fun u _ => hinner u).trans_eq hsum
  intro u
  rw [← Finset.mul_sum]
  have hru_pos : 0 < fibreMass ν r u := fibreMass_pos hν r u
  have hmul :
      (fibreMass ν r u)⁻¹ *
        ∑ w ∈ fibreAt p u,
          (ν w * (fibreMass ν s w)⁻¹ * ∑ v ∈ fibreAt q w, ν v) ≤ 1 := by
    rw [inv_mul_le_iff₀ hru_pos, mul_one]
    have hsub (w : W) (hw : w ∈ fibreAt p u) : fibreAt q w ⊆ fibreAt r u := fun v hv =>
      (mem_fibreAt r u v).mpr ((hq v w ((mem_fibreAt q w v).mp hv)).trans
        (hp w u ((mem_fibreAt p u w).mp hw)))
    calc ∑ w ∈ fibreAt p u, (ν w * (fibreMass ν s w)⁻¹ * ∑ v ∈ fibreAt q w, ν v)
        = ∑ w ∈ fibreAt p u, ∑ v ∈ fibreAt r u,
            if q v = q w then ν v * (ν w * (fibreMass ν s w)⁻¹) else 0 := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          have he : (fibreAt r u).filter (fun v => q v = q w) = fibreAt q w := by
            ext v
            rw [Finset.mem_filter, ← mem_fibreAt q w v]
            exact and_iff_right_of_imp fun h => hsub w hw h
          rw [he]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ fibreAt r u, ν v := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun v _ => ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          let Z := (fibreAt p u).filter fun w => q v = q w
          have hZ : ∑ w ∈ Z, ν w * (fibreMass ν s w)⁻¹ ≤ 1 := by
            rcases Z.eq_empty_or_nonempty with he | ⟨z, hz⟩
            · simp [he]
            rw [← fibreMass_inv_sum hν s z]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun w _ _ => mul_nonneg (hν w).le (inv_pos.mpr (fibreMass_pos hν s w)).le
            intro w hw
            simp only [Z, Finset.mem_filter, mem_fibreAt] at hw hz ⊢
            exact hs w z (hw.1.trans hz.1.symm) (hw.2.symm.trans hz.2)
          exact mul_le_of_le_one_right (hν v).le hZ
      _ = fibreMass ν r u := rfl
  have hmul' := mul_le_mul_of_nonneg_left hmul (hν u).le
  simpa [mul_assoc] using hmul'

/-- Exponential tail bound for pointwise submodularity of `surprisal`. -/
theorem submod_tail
    (ν : W → ℝ) (hν : ∀ w, 0 < ν w) (hsum : ∑ w : W, ν w = 1)
    (p : W → A) (q : W → B) (r : W → C) (s : W → D)
    (hp : ∀ u v, p u = p v → r u = r v)
    (hq : ∀ u v, q u = q v → r u = r v)
    (hs : ∀ u v, p u = p v → q u = q v → s u = s v)
    (Δ : ℝ) :
    ∑ w ∈ Finset.univ.filter (fun w =>
      surprisal ν p w + surprisal ν q w + Δ
        < surprisal ν s w + surprisal ν r w), ν w ≤ Real.exp (-Δ) := by
  let E := Finset.univ.filter fun w => surprisal ν p w + surprisal ν q w + Δ
    < surprisal ν s w + surprisal ν r w
  have hexp_ge : ∀ w ∈ E, Real.exp Δ ≤
      (fibreMass ν p w * fibreMass ν q w) / (fibreMass ν s w * fibreMass ν r w) := by
    intro w hw
    have hlt := (Finset.mem_filter.mp hw).2
    have hlog : Real.log ((fibreMass ν p w * fibreMass ν q w)
      / (fibreMass ν s w * fibreMass ν r w)) =
        surprisal ν s w + surprisal ν r w - (surprisal ν p w + surprisal ν q w) := by
      have hp' := (fibreMass_pos hν p w).ne'
      have hq' := (fibreMass_pos hν q w).ne'
      have hs' := (fibreMass_pos hν s w).ne'
      have hr' := (fibreMass_pos hν r w).ne'
      rw [Real.log_div (mul_ne_zero hp' hq') (mul_ne_zero hs' hr'),
        Real.log_mul hp' hq', Real.log_mul hs' hr']
      unfold surprisal
      ring
    have hpos : 0 < (fibreMass ν p w * fibreMass ν q w) / (fibreMass ν s w * fibreMass ν r w) :=
      div_pos (mul_pos (fibreMass_pos hν p w) (fibreMass_pos hν q w))
        (mul_pos (fibreMass_pos hν s w) (fibreMass_pos hν r w))
    rw [← Real.exp_log hpos, hlog]
    exact Real.exp_le_exp.mpr (by linarith)
  have hE_mem : Real.exp Δ * ∑ w ∈ E, ν w ≤ 1 := by
    calc Real.exp Δ * ∑ w ∈ E, ν w
        = ∑ w ∈ E, ν w * Real.exp Δ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ w ∈ E, ν w * ((fibreMass ν p w * fibreMass ν q w)
        / (fibreMass ν s w * fibreMass ν r w)) :=
          Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hexp_ge w hw) (hν w).le
      _ ≤ ∑ w : W, ν w * ((fibreMass ν p w * fibreMass ν q w)
        / (fibreMass ν s w * fibreMass ν r w)) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun w => ?_
          exact mul_nonneg (hν w).le (div_nonneg
            (mul_nonneg (fibreMass_pos hν p w).le (fibreMass_pos hν q w).le)
            (mul_nonneg (fibreMass_pos hν s w).le (fibreMass_pos hν r w).le))
      _ ≤ 1 := weighted_local_submod ν hν hsum p q r s hp hq hs
  have hexp := mul_le_mul_of_nonneg_left hE_mem (Real.exp_pos (-Δ)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hexp
  exact hexp

end LocalSubmod

section Tails

variable {W α β : Type*} [Fintype W] [DecidableEq α] [DecidableEq β]

/-- If `f` takes at most `M` values, fibres of mass less than `exp (-Δ) / M`
have combined mass at most `exp (-Δ)`. -/
theorem lower_tail_surprisal
    (ν : W → ℝ) (hν : ∀ w, 0 ≤ ν w)
    (f : W → α) (M : ℕ) (hM : 1 ≤ M) (himg : (Finset.univ.image f).card ≤ M)
    (Δ : ℝ) :
    ∑ w ∈ Finset.univ.filter (fun w => fibreMass ν f w < Real.exp (-Δ) / (M : ℝ)), ν w ≤
      Real.exp (-Δ) := by
  let S := Finset.univ.filter fun w => fibreMass ν f w < Real.exp (-Δ) / (M : ℝ)
  have hmaps : ∀ w ∈ S, f w ∈ Finset.univ.image f :=
    fun w _ => Finset.mem_image_of_mem f (Finset.mem_univ w)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ y ∈ Finset.univ.image f,
      ∑ w ∈ S.filter (fun w => f w = y), ν w ≤ Real.exp (-Δ) / (M : ℝ) := by
    intro y _
    rcases (S.filter fun w => f w = y).eq_empty_or_nonempty with he | ⟨w₀, hw₀⟩
    · simp only [he, Finset.sum_empty]
      exact div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg M)
    obtain ⟨hw₀S, hw₀y⟩ := Finset.mem_filter.mp hw₀
    have hsub : S.filter (fun w => f w = y) ⊆ fibreAt f w₀ := by
      intro w hw
      exact (mem_fibreAt f w₀ w).mpr ((Finset.mem_filter.mp hw).2.trans hw₀y.symm)
    calc ∑ w ∈ S.filter (fun w => f w = y), ν w
        ≤ ∑ w ∈ fibreAt f w₀, ν w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hν u
      _ = fibreMass ν f w₀ := rfl
      _ ≤ Real.exp (-Δ) / (M : ℝ) := (Finset.mem_filter.mp hw₀S).2.le
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  calc ∑ y ∈ Finset.univ.image f, ∑ w ∈ S.filter (fun w => f w = y), ν w
      ≤ ∑ _y ∈ Finset.univ.image f, (Real.exp (-Δ) / (M : ℝ)) := Finset.sum_le_sum hfib
    _ = ((Finset.univ.image f).card : ℝ) * (Real.exp (-Δ) / (M : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (Real.exp (-Δ) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast himg)
          (div_nonneg (Real.exp_pos _).le hMpos.le)
    _ = Real.exp (-Δ) := mul_div_cancel₀ _ hMpos.ne'

/-- Fibre cardinality bound: on `{g = g₀}`, at most `exp B` distinct values of `f` have
conditional probability at least `exp (-B)`. -/
theorem fibre_card_bound
    (ν : W → ℝ) (hν : ∀ w, 0 ≤ ν w)
    (f : W → α) (g : W → β) (g₀ : β) (B : ℝ)
    (hg_pos : 0 < ∑ w ∈ Finset.univ.filter (fun u => g u = g₀), ν w) :
    (((Finset.univ.filter fun w => g w = g₀ ∧
        Real.exp (-B) * fibreMass ν g w ≤
          fibreMass ν (fun u => (f u, g u)) w).image f).card : ℝ) ≤
      Real.exp B := by
  classical
  let S := Finset.univ.filter fun w =>
    g w = g₀ ∧ Real.exp (-B) * fibreMass ν g w ≤ fibreMass ν (fun u => (f u, g u)) w
  let G₀ := Finset.univ.filter fun u : W => g u = g₀
  let I := S.image f
  have hmaps : ∀ w ∈ G₀.filter (fun w => f w ∈ I), f w ∈ I :=
    fun w hw => (Finset.mem_filter.mp hw).2
  have hG₀_ge : ∀ y ∈ I,
      Real.exp (-B) * (∑ u ∈ G₀, ν u) ≤
        ∑ w ∈ (G₀.filter fun w => f w ∈ I).filter (fun w => f w = y), ν w := by
    intro y hy
    obtain ⟨w₀, hw₀S, hw₀y⟩ := Finset.mem_image.mp hy
    obtain ⟨hg₀, hle⟩ := (Finset.mem_filter.mp hw₀S).2
    have hbox_g : fibreAt g w₀ = G₀ := by
      ext u; simp [fibreAt, G₀, hg₀]
    have hbox_fg : fibreAt (fun u => (f u, g u)) w₀ =
        (G₀.filter fun w => f w ∈ I).filter (fun w => f w = y) := by
      ext u
      simp only [fibreAt, G₀, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨hf, hg⟩
        exact ⟨⟨hg.trans hg₀, by rwa [hf, hw₀y]⟩, hf.trans hw₀y⟩
      · rintro ⟨⟨hg, _⟩, hf⟩
        exact ⟨hf.trans hw₀y.symm, hg.trans hg₀.symm⟩
    rw [← hbox_fg]
    simpa [fibreMass, hbox_g] using hle
  have htot : (I.card : ℝ) * (Real.exp (-B) * ∑ u ∈ G₀, ν u) ≤ ∑ u ∈ G₀, ν u := by
    calc (I.card : ℝ) * (Real.exp (-B) * ∑ u ∈ G₀, ν u)
        = ∑ _y ∈ I, (Real.exp (-B) * ∑ u ∈ G₀, ν u) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ I,
            ∑ w ∈ (G₀.filter fun w => f w ∈ I).filter (fun w => f w = y), ν w :=
          Finset.sum_le_sum hG₀_ge
      _ = ∑ w ∈ G₀.filter (fun w => f w ∈ I), ν w :=
          Finset.sum_fiberwise_of_maps_to hmaps _
      _ ≤ ∑ u ∈ G₀, ν u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun u _ _ => hν u
  have hmul : (I.card : ℝ) * Real.exp (-B) ≤ 1 := by
    have hG₀_mem : ((I.card : ℝ) * Real.exp (-B)) * ∑ u ∈ G₀, ν u ≤
        1 * ∑ u ∈ G₀, ν u := by
      linarith
    exact le_of_mul_le_mul_right hG₀_mem hg_pos
  have hexp := mul_le_mul_of_nonneg_right hmul (Real.exp_pos B).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hexp
  exact hexp

/-- Heavy-fibre pruning: elements of `F` whose `g`-fibre has conditional `F`-probability below
`c` carry total probability mass at most `c`. -/
theorem heavy_fibre_prune
    (ν : W → ℝ) (hν : ∀ w, 0 ≤ ν w) (hsum : ∑ w : W, ν w = 1)
    (F : Finset W) (g : W → β) (c : ℝ) (hc : 0 ≤ c) :
    ∑ w ∈ F.filter (fun w =>
      ∑ u ∈ F.filter (fun u => g u = g w), ν u < c * fibreMass ν g w), ν w ≤ c := by
  let L := F.filter fun w => ∑ u ∈ F.filter (fun u => g u = g w), ν u < c * fibreMass ν g w
  have hmaps : ∀ w ∈ L, g w ∈ Finset.univ.image g :=
    fun w _ => Finset.mem_image_of_mem g (Finset.mem_univ w)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ b ∈ Finset.univ.image g,
      ∑ w ∈ L.filter (fun w => g w = b), ν w ≤
        c * ∑ u ∈ Finset.univ.filter (fun u => g u = b), ν u := by
    intro b _
    rcases (L.filter fun w => g w = b).eq_empty_or_nonempty with he | ⟨w₀, hw₀⟩
    · simp only [he, Finset.sum_empty]
      exact mul_nonneg hc (Finset.sum_nonneg fun u _ => hν u)
    obtain ⟨hw₀L, hw₀b⟩ := Finset.mem_filter.mp hw₀
    have hsub : L.filter (fun w => g w = b) ⊆ F.filter (fun u => g u = g w₀) := by
      intro w hw
      obtain ⟨hwL, hwb⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwL).1, hwb.trans hw₀b.symm⟩
    have hbox : fibreAt g w₀ = Finset.univ.filter (fun u => g u = b) := by
      ext u; simp [fibreAt, hw₀b]
    calc ∑ w ∈ L.filter (fun w => g w = b), ν w
        ≤ ∑ u ∈ F.filter (fun u => g u = g w₀), ν u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hν u
      _ ≤ c * fibreMass ν g w₀ := (Finset.mem_filter.mp hw₀L).2.le
      _ = c * ∑ u ∈ Finset.univ.filter (fun u => g u = b), ν u := by simp [fibreMass, hbox]
  have hmaps_univ : ∀ u ∈ (Finset.univ : Finset W), g u ∈ Finset.univ.image g :=
    fun u _ => Finset.mem_image_of_mem g (Finset.mem_univ u)
  calc ∑ b ∈ Finset.univ.image g, ∑ w ∈ L.filter (fun w => g w = b), ν w
      ≤ ∑ b ∈ Finset.univ.image g,
          c * ∑ u ∈ Finset.univ.filter (fun u => g u = b), ν u :=
        Finset.sum_le_sum hfib
    _ = c * ∑ b ∈ Finset.univ.image g,
          ∑ u ∈ Finset.univ.filter (fun u => g u = b), ν u := by
        rw [← Finset.mul_sum]
    _ = c * ∑ u : W, ν u := by rw [Finset.sum_fiberwise_of_maps_to hmaps_univ]
    _ = c := by rw [hsum, mul_one]

end Tails

section ProductAndEquiv

/-- Product-space fibre mass factors cleanly. -/
lemma fibreMass_prod {W₁ W₂ α₁ α₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq α₁] [DecidableEq α₂]
    (ν₁ : W₁ →
      ℝ) (ν₂ : W₂ → ℝ) (f₁ : W₁ → α₁) (f₂ : W₂ →
      α₂) (w₁ : W₁) (w₂ : W₂) :
    fibreMass (fun p : W₁ × W₂ => ν₁ p.1 * ν₂ p.2) (fun p =>
      (f₁ p.1, f₂ p.2)) (w₁, w₂) =
      fibreMass ν₁ f₁ w₁ * fibreMass ν₂ f₂ w₂ := by
  unfold fibreMass fibreAt
  have hbox :
      (Finset.univ.filter fun p : W₁ × W₂ => (f₁ p.1, f₂ p.2) = (f₁ w₁, f₂ w₂)) =
      (Finset.univ.filter fun u : W₁ => f₁ u = f₁ w₁) ×ˢ
        (Finset.univ.filter fun v : W₂ => f₂ v = f₂ w₂) := by
    ext ⟨u, v⟩
    simp [Prod.mk.injEq]
  rw [hbox, Finset.sum_product, ← Finset.sum_mul_sum]

/-- First marginal fibre mass on a product probability space. -/
lemma fibreMass_prod_fst {W₁ W₂ α₁ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq α₁]
    (ν₁ : W₁ → ℝ) (ν₂ : W₂ → ℝ) (hν₂ : ∑ w : W₂, ν₂ w = 1)
    (f₁ : W₁ → α₁) (w₁ : W₁) (w₂ : W₂) :
    fibreMass (fun p : W₁ × W₂ => ν₁ p.1 * ν₂ p.2) (fun p => f₁ p.1) (w₁, w₂) =
      fibreMass ν₁ f₁ w₁ := by
  unfold fibreMass fibreAt
  have hbox : (Finset.univ.filter fun p : W₁ × W₂ => f₁ p.1 = f₁ w₁) =
      (Finset.univ.filter fun u : W₁ => f₁ u = f₁ w₁) ×ˢ (Finset.univ : Finset W₂) := by
    ext ⟨u, v⟩; simp
  rw [hbox, Finset.sum_product, ← Finset.sum_mul_sum, hν₂, mul_one]

/-- Weight-preserving equivalences preserve `fibreMass`. -/
lemma fibreMass_equiv {W₁ W₂ α : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq α]
    (e : W₁ ≃ W₂) (ν₁ : W₁ → ℝ) (ν₂ : W₂ →
      ℝ) (hν : ∀ w, ν₂ (e w) = ν₁ w)
    (f : W₂ → α) (w : W₁) :
    fibreMass ν₂ f (e w) = fibreMass ν₁ (f ∘ e) w := by
  unfold fibreMass fibreAt
  symm
  refine Finset.sum_bij (fun u _ => e u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hu ⊢
    exact hu
  · intro u₁ _ u₂ _ h; exact e.injective h
  · intro v hv
    refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp,
      Equiv.apply_symm_apply] at hv ⊢
    exact hv
  · intro u _; exact (hν u).symm

end ProductAndEquiv

end TripleSums
