/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Survivors
import all TripleSums.CostGraph

/-!
We use the incidence budget to show that the second core is large when projection is excluded.
(Section 11 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {α : Type*} [DecidableEq α] {V W K I J B : Finset α}
  {N : α → α → Prop} [DecidableRel N] {d Δ l : ℕ}

lemma miss_of_degree {x : α} {w m : ℕ}
    (hd : w ≤ (nbhdIn V N x).card)
    (hout : (nbhdIn V N x \ B).card ≤ m) :
    (B \ nbhdIn V N x).card + w ≤ B.card + m := by
  grind

/-- A small set of rows absorbs the extra edges between wings. -/
lemma PivotParts.enlarge (h : PivotParts V N d W I K J)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x)
    (hl : d * V.card ≤ l * l) (hl' : 0 < l) :
    ∃ B ⊆ V, W ∪ K ⊆ B ∧ B.card ≤ W.card + K.card + l ∧
      ∀ x ∈ V \ B, (B \ nbhdIn V N x).card ≤ K.card + 2 * l + d := by
  have hw : W ⊆ V := by rw [← h.cover]; exact subset_union_left.trans subset_union_left
  have hk : K ⊆ V := by rw [← h.cover]; exact subset_union_left.trans subset_union_right
  have hi : I ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_left
  have hj : J ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_right
  let T := J.filter (fun x => l < (nbhdIn I N x).card)
  have ht : T ⊆ J := filter_subset _ _
  have htv := ht.trans hj
  have hti : l * T.card ≤ incidences N T I :=
    le_incidences_of_min_degree fun _ hx => (mem_filter.mp hx).2.le
  rw [incidences_comm hsym htv hi] at hti
  have hit : incidences N I T ≤ d * I.card := by
    apply incidences_le_of_max_degree
    intro x hx
    refine (card_le_card ?_).trans (h.wing₁ x hx).2
    intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨htv hy, he⟩, fun hw =>
      disjoint_left.mp h.cross (mem_union_left _ hw) (mem_union_right _ (ht hy))⟩
  have ht' := Nat.le_of_mul_le_mul_left
    (hti.trans (hit.trans ((Nat.mul_le_mul_left _ (card_le_card hi)).trans hl))) hl'
  let B := W ∪ K ∪ T
  have hb : B.card ≤ W.card + K.card + l :=
    (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) ht')
  refine ⟨B, union_subset (union_subset hw hk) htv, subset_union_left, hb, ?_⟩
  intro x hx
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  have out : (nbhdIn V N x \ B).card ≤ l + d := by
    have hx' := hx
    rw [← h.cover] at hx'
    rcases mem_union.mp hx' with hfst | hsnd
    · have hi := (mem_union.mp hfst).resolve_left fun e =>
        hn (mem_union_left _ (mem_union_left _ e))
      exact (card_le_card (sdiff_subset_sdiff Subset.rfl
        (subset_union_left.trans subset_union_left))).trans
          ((h.wing₁ x hi).2.trans (Nat.le_add_left _ _))
    have hj := (mem_union.mp hsnd).resolve_left fun e =>
      hn (mem_union_left _ (mem_union_right _ e))
    have hi : (nbhdIn I N x).card ≤ l := le_of_not_gt fun hh =>
      hn (mem_union_right _ (mem_filter.mpr ⟨hj, hh⟩))
    refine (card_le_card ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add hi (h.wing₂ x hj).2))
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    obtain ⟨hy, hxy⟩ := mem_filter.mp hy
    rw [← h.cover] at hy
    simp only [B, nbhdIn, mem_union, mem_filter] at hn hy ⊢
    tauto
  have hmiss := miss_of_degree (h.degree x hx) out
  omega

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A U H F P R : Finset G}
  {ε ζ s r δ : ℝ}

lemma minimum_width {v w b y : ℝ} (hs : 0 < s) (hr : 1 ≤ r) (hr' : r ≤ s / 1000000)
    (hw : 0 ≤ w) (hv : w ≤ v) (hc : w * v ≤ 2 * s ^ 2 + r ^ 2)
    (hb : b ≤ w + 11 * r) (hn : b + y ≤ v + 1) :
    1 + b + min b y ≤ 2.03 * s ∧ 0.69 + b ≤ Real.sqrt 2 * s + 13 * r := by
  have hr₀ : 0 ≤ r := by linarith
  have hroot : 0 ≤ Real.sqrt 2 * s := by positivity
  have hle : w ≤ Real.sqrt 2 * s + r := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hc, mul_le_mul_of_nonneg_left hv hw, mul_nonneg hroot hr₀,
      congrArg (fun z : ℝ => z * s ^ 2) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]
  refine ⟨?_, by linarith only [hle, hb, hr]⟩
  rcases le_total w (1.01 * s) with h | h
  · linarith only [hb, h, min_le_left b y, hr, hr', hs]
  have hv' : v ≤ 2 * s := by
    apply le_of_mul_le_mul_left _ hs
    nlinarith only [mul_le_mul_of_nonneg_right h (hw.trans hv), hc, hr', hr₀,
      mul_self_le_mul_self hr₀ hr', sq_nonneg s]
  linarith only [hn, hv', hr, hr', min_le_right b y, hs]

lemma PivotParts.project_minimum
    (h : PivotParts V N (24 * Δ) W I K J)
    (f : α → G) (hf : Set.InjOn f ↑V) (hu : insert 0 (V.image f) ⊆ U)
    {C : α → α → Prop} [DecidableRel C]
    (hc : ∀ x ∈ V, (nbhdIn V C x).card ≤ Δ)
    (hwit : ∀ x ∈ V, ∀ y ∈ V, N x y → ¬C x y → ∃ a ∈ A, a - (f x + f y) ∈ H)
    (hdeg : ∑ x ∈ V, (nbhdIn V N x).card ≤ 2 * A.card + Δ * V.card)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x)
    (cov : A ⊆ ((insert 0 (W.image f) + insert 0 (V.image f)) ∪
      ((K.image f).erase 0 + ((K.image f).erase 0 ∪ (J.image f).erase 0))) + H)
    (he : H ⊆ F) (ha : (A.card : ℝ) = s ^ 2) (hs : 0 < s)
    (hr_one : 1 ≤ r) (hr : r ≤ s / 1000000) (hr' : 8 * r ≤ δ * s)
    (hΔ : 4 * ((24 * Δ + Δ + 1 : ℕ) : ℝ) ≤ r)
    (hl : 24 * Δ * V.card ≤ l * l) (hl' : 0 < l) (hlr : (l : ℝ) ≤ r)
    (hk : (((K.image f).erase 0).card : ℝ) ≤ 8 * r) :
    Projectable A U {0} F s δ (16 * r) := by
  have hw : W ⊆ V := by rw [← h.cover]; exact subset_union_left.trans subset_union_left
  have hkV : K ⊆ V := by rw [← h.cover]; exact subset_union_left.trans subset_union_right
  have hjV : J ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_right
  obtain ⟨B, hb, hB, hsize, mis⟩ := h.enlarge hsym hl hl'
  let X := insert 0 (V.image f)
  let L := insert 0 (B.image f)
  let Y := X \ L
  have zl : 0 ∈ L := mem_insert_self _ _
  have sub : L ⊆ X := insert_subset_insert _ (image_subset_image hb)
  have eq : L ∪ Y = X := union_sdiff_of_subset sub
  have hdis : Disjoint L Y := disjoint_left.mpr fun _ hy h => (mem_sdiff.mp h).2 hy
  have hfV := card_image_of_injOn hf
  have hfK := card_image_of_injOn (hf.mono (coe_subset.mpr hkV))
  have hk' : (K.card : ℝ) ≤ 8 * r + 1 := by
    have hle : K.card ≤ ((K.image f).erase 0).card + 1 := by
      by_cases hz : 0 ∈ K.image f
      · rw [card_erase_of_mem hz, hfK]; omega
      rw [erase_eq_of_notMem hz, hfK]; omega
    exact le_trans (by exact_mod_cast hle) (add_le_add_left hk _)
  have hcap : L.card ≤ W.card + K.card + l + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hsize) 1)
  have bound : (L.card : ℝ) ≤ W.card + 11 * r := by
    have hc : (L.card : ℝ) ≤ W.card + (K.card : ℝ) + l + 1 := by exact_mod_cast hcap
    linarith only [hc, hk', hr_one, hlr]
  have split : L.card + Y.card = X.card := by rw [← card_union_of_disjoint hdis, eq]
  have count : (L.card : ℝ) + Y.card ≤ V.card + (1 : ℝ) := by
    exact_mod_cast (split.trans_le ((card_insert_le _ _).trans (Nat.add_le_add_right
      card_image_le _)))
  have co : (W.card : ℝ) * V.card ≤ 2 * s ^ 2 + r ^ 2 := by
    have hdeg' : (W.card : ℝ) * V.card ≤ 2 * A.card + (Δ : ℝ) * V.card := by
      exact_mod_cast (le_incidences_of_min_degree h.degree).trans hdeg
    have hl' : (Δ : ℝ) * V.card ≤ (l : ℝ) * l := by
      exact_mod_cast (Nat.mul_le_mul_right V.card (show Δ ≤ 24 * Δ by omega)).trans hl
    nlinarith only [hdeg', ha, hl', mul_self_le_mul_self (Nat.cast_nonneg _) hlr]
  obtain ⟨three, cost⟩ := minimum_width hs hr_one hr (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (card_le_card hw)) co bound count
  have hL : insert 0 (W.image f) ⊆ L :=
    insert_subset_insert _ (image_subset_image (subset_union_left.trans hB))
  have hK : (K.image f).erase 0 ⊆ L :=
    (erase_subset _ _).trans ((image_subset_image (subset_union_right.trans hB)).trans
      (subset_insert _ _))
  have hJ : (J.image f).erase 0 ⊆ X :=
    (erase_subset _ _).trans ((image_subset_image hjV).trans (subset_insert _ _))
  have hY : Y ⊆ ((V \ B).image f).erase 0 := by
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    have hn' : y ≠ 0 := fun e => hn (e ▸ zl)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ((mem_insert.mp hy).resolve_left hn')
    exact mem_erase.mpr ⟨hn', mem_image_of_mem f (mem_sdiff.mpr
      ⟨hx, fun e => hn (mem_insert_of_mem (mem_image_of_mem f e))⟩)⟩
  refine ⟨L, Y, _, by rw [eq]; exact hu, zl, hdis, ?_,
    (near_of_witnesses sdiff_subset hb f Subset.rfl hc mis hwit).restrict
      Subset.rfl hY he, ?_, by simpa using three, Or.inr ⟨?_, ?_, ?_⟩⟩
  · rw [eq]
    exact cov.trans (add_subset_add (fun _ hx => mem_union_right _
      ((union_subset (add_subset_add hL Subset.rfl)
        (add_subset_add hK (union_subset (hK.trans sub) hJ))) hx)) he)
  · push_cast at hΔ ⊢
    linarith only [hΔ, hk', hlr, hr_one, Nat.cast_nonneg (α := ℝ) Δ]
  · simp only [card_singleton, Nat.cast_one]
    linarith only [hr, hr_one]
  · have miss (x) (hx : x ∈ V) :
        (B \ nbhdIn V N x).card ≤ Y.card + (K.card + l + 1) := by
      have vlo : V.card ≤ X.card := hfV.symm.trans_le (card_le_card (subset_insert _ _))
      have heq := card_sdiff_add_card_eq_card (filter_subset (N x) V)
      have le := card_le_card (sdiff_subset_sdiff hb (Subset.refl (nbhdIn V N x)))
      have hmin := h.degree x hx
      change (V \ nbhdIn V N x).card + (nbhdIn V N x).card = V.card at heq
      omega
    have a := near_of_witnesses (Subset.refl V) hb f Subset.rfl hc miss hwit
    refine ⟨{0}, by simp; linarith, ?_⟩
    intro y hy
    have h' := (mem_sdiff.mp hy)
    have hmem : y ∈ (V.image f).erase 0 := by
      have hne := mt mem_singleton.mpr h'.2
      exact mem_erase.mpr ⟨hne, (mem_insert.mp (sub h'.1)).resolve_left hne⟩
    apply (Nat.cast_le.mpr (a.restrict Subset.rfl Subset.rfl he _ hmem)).trans
    push_cast at hΔ ⊢
    linarith only [hΔ, hk', hlr, hr_one, Nat.cast_nonneg (α := ℝ) Δ]
  simp only [card_singleton, Nat.cast_one]
  linarith only [cost, hr', hr_one]

lemma small_incidence_budget {q u : ℕ}
    (hζ : 0 < ζ) (hq : 1 / ζ ≤ q) (hq' : 1 ≤ q) (hs : (q : ℝ) ^ 50000 ≤ s)
    (hu : ζ * u ≤ s / 1000000) (hd : 100 * Δ ≤ q ^ 850) (hr : 4 ≤ ζ * s) :
    24 * Δ * u ≤ Nat.floor (ζ * s) * Nat.floor (ζ * s) := by
  have q1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq'
  have hs₀ := (zero_lt_one.trans_le ((one_le_pow₀ q1).trans hs))
  have hqζ := (div_le_iff₀ hζ).mp hq
  have hd' : 24 * (Δ : ℝ) ≤ (q : ℝ) ^ 850 := by
    exact_mod_cast (show 24 * Δ ≤ q ^ 850 by omega)
  have hscale : 24 * (Δ : ℝ) ≤ ζ ^ 3 * s := calc
    _ ≤ (q : ℝ) ^ 850 := hd'
    _ ≤ (q * ζ) ^ 3 * (q : ℝ) ^ 850 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hqζ)
    _ = ζ ^ 3 * (q : ℝ) ^ 853 := by rw [mul_pow, show 853 = 3 + 850 by rfl, pow_add]; ring
    _ ≤ ζ ^ 3 * s := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ q1 (by decide)).trans hs) (by positivity)
  have hfloor : ζ * s / 2 ≤ Nat.floor (ζ * s) := by
    linarith only [hr, Nat.lt_floor_add_one (ζ * s)]
  have hh : 24 * (Δ : ℝ) * u ≤
      (Nat.floor (ζ * s) : ℝ) * Nat.floor (ζ * s) := calc
    _ ≤ ζ ^ 3 * s * u := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ ≤ ζ * s / 2 * (ζ * s / 2) := by
      have hu' : ζ * u ≤ s / 4 := by linarith only [hu, hs₀]
      linarith only [mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ ζ ^ 2 * s)]
    _ ≤ _ := mul_self_le_mul_self (by positivity) hfloor
  exact_mod_cast hh

/-- Excluding projection forces the second core to contain more than `8 * ζ * s` letters. -/
lemma ProjectionExcluded.large_second_core {E X W K I J : Finset G} {c q : ℕ}
    (h : ProjectionExcluded A U F R s ε ζ)
    (src : PivotSource A U E H X W K I J Δ c q (Nat.floor s))
    (hu : X ⊆ U) (zu : 0 ∈ U) (hcov : A ⊆ ((W + X) ∪ (K + (K ∪ J))) + H)
    (he : H ⊆ F) (ha : (A.card : ℝ) = s ^ 2) (hs : 0 < s)
    (hΔ : 4 * ((24 * Δ + Δ + 1 : ℕ) : ℝ) ≤ ζ * s)
    (hr : ζ ≤ 1 / 1000000) (hfirst : 8 * ζ ≤ min (ε / 40) (1 / 10000))
    (hinc : 24 * Δ * U.card ≤ Nat.floor (ζ * s) * Nat.floor (ζ * s)) :
    8 * (ζ * s) < K.card := by
  classical
  apply lt_of_not_ge
  intro hk
  obtain ⟨V, W₀, K₀, I₀, J₀, f, N, C, Z, P, r, rfl, rfl, rfl, rfl, rfl, hv, hf, p,
    hsym, hc, hdeg, hwit, _⟩ := src
  have hζ_one : 1 ≤ ζ * s := by
    push_cast at hΔ
    linarith only [hΔ, Nat.cast_nonneg (α := ℝ) Δ]
  have hpr := p.project_minimum f hf hu hc hwit hdeg hsym hcov he ha hs hζ_one
    (by linarith only [mul_le_mul_of_nonneg_right hr hs.le])
    (show 8 * (ζ * s) ≤ min (ε / 40) (1 / 10000) * s by
      linarith only [mul_le_mul_of_nonneg_right hfirst hs.le])
    hΔ ((Nat.mul_le_mul_left _ hv).trans hinc) (Nat.le_floor (by simpa))
    (Nat.floor_le (by linarith)) hk
  refine h {0} (singleton_subset_iff.mpr zu) (mem_singleton_self _) {0}
    (by simp; linarith) ?_ hpr
  intro x hx
  exact ((mem_sdiff.mp hx).2 (mem_union_right _ (mem_sdiff.mp hx).1)).elim

end TripleSums
