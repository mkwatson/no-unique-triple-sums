/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Projection

/-!
We price the representatives that survive projection and bound the number that remain far
apart. (Section 6 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A W V E : Finset G} {δ : ℝ}

variable {K J : Finset G}

variable {M μ x r : ℝ} {H U T : Finset G} {c d q t Δ : ℕ}

/-- The minimum internal degree, expressed by the allowed number of missing neighbours in the
second core. -/
def InternalRows (A E K J : Finset G) (r : ℝ) : Prop :=
  ∃ Z : Finset G, (Z.card : ℝ) ≤ r ∧ ∀ y ∈ K \ Z,
    (((K.filter fun z => ¬(A ∩ ({y + z} + E)).Nonempty).card : ℝ)) ≤ J.card + r

lemma InternalRows.survive (h : InternalRows A E K J r)
    (hU : U ⊆ K) (he : E ⊆ H) (hw : (J.card : ℝ) + 3 * r < U.card)
    (ht : (T.card : ℝ) ≤ 8 * r) :
    ∃ D : Finset G, (D.card : ℝ) ≤ 11 * r ∧ ∀ y ∈ (U ∪ T) \ D, 2 * r <
      ((nbhdIn (U ∪ T) (fun a b => (A ∩ ({a + b} + H)).Nonempty) y).card : ℝ) := by
  obtain ⟨Z, hz, deg⟩ := h
  refine ⟨T ∪ Z, ?_, ?_⟩
  · have h : ((T ∪ Z).card : ℝ) ≤ T.card + (Z.card :
      ℝ) := by exact_mod_cast card_union_le _ _
    linarith [Nat.cast_nonneg (α := ℝ) Z.card]
  intro y hy
  obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hy
  have hu := (mem_union.mp hy).resolve_right (fun h => hn (mem_union_left _ h))
  have hd := deg y (Finset.mem_sdiff.mpr ⟨hU hu, fun h => hn (mem_union_right _ h)⟩)
  let adj (z : G) := (A ∩ ({y + z} + H)).Nonempty
  have miss : ((U.filter fun z => ¬adj z).card : ℝ) ≤ J.card + r := by
    refine le_trans ?_ hd
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨hz, hn⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hU hz, ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨ha, hh⟩ := mem_inter.mp ha
    exact hn ⟨a, mem_inter.mpr ⟨ha, add_subset_add_left he hh⟩⟩
  have eq : ((U.filter adj).card : ℝ) + (U.filter fun z => ¬adj z).card = U.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := U) adj
  exact lt_of_lt_of_le (by linarith only [hw, miss, eq] : 2 * r < ((U.filter adj).card : ℝ))
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ subset_union_left)))

/-- The degree bound outside the exceptional set gives the radix-five price estimate. -/
lemma PackedCover.radix_five_bound (h : PackedCover A V H t (56 * q * c) r M μ δ x)
    (p : ProjectionBound A H M μ δ x)
    (hu : Uniform A 3 2) (zh : 0 ∈ H) (sh : -H = H) (zV : 0 ∈ V)
    (hcov : A ⊆ V + V + H) (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q)
    (hm : ((7 * (2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ r)
    (hδ : 0 < δ) (hx : 0 < x) (hM : (V.card : ℝ) ≤ M)
    (ht : 0 < t) (hb : 2 * M + t * (12 * r + 2) ≤ t * μ)
    {D : Finset G} (hD : (D.card : ℝ) ≤ 11 * r)
    (deg : ∀ y ∈ V \ D, 2 * r <
      ((nbhdIn V (fun a b => (A ∩ ({a + b} + H)).Nonempty) y).card : ℝ)) :
    x ≤ V.card * Real.log (5 + δ) := by
  have sym (y) (hy : y ∈ H) : -y ∈ H := by rw [← sh]; exact neg_mem_neg hy
  obtain ⟨P, hP, move⟩ := loop_rules hu zh sym zV hc hd hcd hq hcov
    (fun U v hn hs h => hx.not_ge (p.box U v hn hs h))
  obtain ⟨R, F, B, zr, hr, zf, sf, hF, hB, hap, pay⟩ := h P hP
  let adj (a b : G) := (A ∩ ({a + b} + H)).Nonempty
  have rule (y) (hy : y ∈ V \ (R ∪ D)) :
      ∃ a ∈ V, a ≠ y ∧ ∃ b ∈ (4 : ℕ) • V, (5 : ℕ) • y - (a + b) ∈ F := by
    apply move R F t zr zf hF hap y (sdiff_subset_sdiff Subset.rfl subset_union_left hy)
    have hdeg := deg y (sdiff_subset_sdiff Subset.rfl subset_union_right hy)
    have eq : nbhdIn (V \ R) adj y = nbhdIn V adj y \ R := by
      ext
      simp only [nbhdIn, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    have le : ((nbhdIn V adj y).card : ℝ) ≤ (nbhdIn (V \ R) adj y).card + (R.card : ℝ) := by
      rw [eq]
      exact_mod_cast (show (nbhdIn V adj y).card ≤ (nbhdIn V adj y \ R).card + R.card by
        rw [← card_sdiff_add_card_inter (nbhdIn V adj y) R]
        exact Nat.add_le_add_left (card_le_card inter_subset_right) _)
    change 2 * r < ((nbhdIn V adj y).card : ℝ) at hdeg
    exact_mod_cast (show ((7 * (2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) <
      (nbhdIn (V \ R) adj y).card by linarith only [hr, le, hdeg, hm])
  obtain ⟨S, step, hs, mix, cost⟩ := mixed_paths (by decide : 0 < 5) (by decide)
    zf sf zV (mem_union_left _ zr) ht rule (hap.restrict Subset.rfl subset_union_left) hδ
  have root : ((R ∪ D).card : ℝ) ≤ 12 * r := by
    have h' : ((R ∪ D).card : ℝ) ≤ R.card + (D.card :
      ℝ) := by exact_mod_cast card_union_le _ _
    linarith only [h', hr, hD]
  have small : (S.card : ℝ) ≤ μ := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < t by exact_mod_cast ht)
    have le : (t : ℝ) * S.card ≤ 2 * (V.card : ℝ) + t * (((R ∪ D).card : ℝ) + 2) := by
      exact_mod_cast hs
    exact le.trans ((by gcongr : 2 * (V.card : ℝ) + t * (((R ∪ D).card : ℝ) + 2) ≤
      2 * M + t * (12 * r + 2)).trans hb)
  have inc : F ⊆ B := by
    simpa using (nsmul_subset_nsmul_of_zero zf
      (show 1 ≤ 7 by decide)).trans hB
  have he := (subset_cost_of_pos P zh (by decide : 0 < 500)).trans (hF.trans inc)
  have h' : MixedRules V S B step := { mix with err := fun _ hy => inc (mix.err _ hy) }
  exact (pay.price _ _ _ _ (hcov.trans (add_subset_add_left he)) hM small
    (Or.inl h')).trans (by simpa using cost)

/-- The surviving letters give upper bounds for the remaining price, with an alternative when
the rows are internal. -/
theorem Surviving.bound (h : Surviving A W E K J M μ r δ x)
    (hu : Uniform A 3 2) (hr : 0 ≤ r) (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hx : 0 < x) (hM : ((K ∪ J).card : ℝ) ≤ M) :
    x ≤ ((K.card : ℝ) + min (K.card : ℝ) J.card + 16 * r + 2 * μ) * Real.log (3 + δ) ∨
      (x ≤ (K.card + 8 * r) * Real.log (6 * (1 + δ)) ∧
        (InternalRows A E K J r →
         x ≤ (J.card + 11 * r) * Real.log (6 * (1 + δ)) ∨
         x ≤ (K.card + 8 * r) * Real.log (5 + δ))) := by
  obtain ⟨U, hU, T, hT, H, zu, zh, sh, he, _, _, cov, _, tern, p, c, d, q, t,
    hc, hd, hcd, hq, hm, ht, hb, tests⟩ := h
  have hcard : ((U ∪ T).card : ℝ) ≤ U.card + (T.card : ℝ) := by
    exact_mod_cast card_union_le _ _
  have hku : (U.card : ℝ) ≤ K.card := by exact_mod_cast card_le_card hU
  by_cases large : 8 * r < T.card
  · exact Or.inl (projected_cost hδ (by positivity) hr hμ hku
      (Nat.cast_le.mpr (card_le_card hT)) hcard (tern large))
  have small := le_of_not_gt large
  have hc' : ((U ∪ T).card : ℝ) ≤ K.card + 8 * r := by linarith only [hku, small, hcard]
  have cov' := cov.trans (add_subset_add_right (add_subset_add_right
    (subset_union_left (s₂ := T))))
  have rough := p.rough _ cov'
  have hlog : 0 ≤ Real.log (6 * (1 + δ)) := Real.log_nonneg (by linarith)
  refine Or.inr ⟨rough.trans (mul_le_mul_of_nonneg_right hc' hlog), ?_⟩
  intro rows
  by_cases low : (U.card : ℝ) ≤ J.card + 3 * r
  · exact Or.inl (rough.trans (mul_le_mul_of_nonneg_right
      (by linarith only [low, small, hcard]) hlog))
  have hip : E ⊆ H := by
    intro y hy
    exact he (by simpa using Finset.add_mem_add (zero_mem_radius_ball 1 W) hy)
  obtain ⟨D, hD, deg⟩ := rows.survive hU hip (lt_of_not_ge low) small
  have hsize : ((U ∪ T).card : ℝ) ≤ M :=
    le_trans (Nat.cast_le.mpr (card_le_card (union_subset_union hU hT))) hM
  have bound := tests.radix_five_bound p hu zh sh (mem_union_left _ zu) cov' hc hd hcd hq
    hm hδ hx hsize ht hb hD deg
  exact Or.inr (bound.trans (mul_le_mul_of_nonneg_right hc' (Real.log_nonneg (by linarith))))

lemma projection_rates (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000) :
    Real.log (3 + δ) ≤ 0.69 * Real.log 5 ∧
    Real.log (6 * (1 + δ)) ≤ 1.125 * Real.log 5 ∧
    Real.log (5 + δ) ≤ (1 + δ) * Real.log 5 := by
  have t : (3 + δ) ^ 100 ≤ (5 : ℝ) ^ 69 :=
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hδ' 3) _).trans (by norm_num)
  have s : (6 * (1 + δ)) ^ 8 ≤ (5 : ℝ) ^ 9 := by
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (show 6 * (1 + δ) ≤ 6 * (1 + (1 : ℝ) / 10000) by linarith) 8)
    norm_num
  have l := Real.log_le_log (by positivity) t
  have l' := Real.log_le_log (by positivity) s
  rw [Real.log_pow, Real.log_pow] at l l'
  push_cast at l l'
  refine ⟨by linarith only [l], by linarith only [l'], ?_⟩
  have p := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5)
  have q := Real.log_le_sub_one_of_pos (show 0 < (5 + δ) / 5 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at q
  linarith only [q, mul_le_mul_of_nonneg_left p hδ.le, hδ]

/-- The combined price is at most `(Real.sqrt 2 + 20 * δ) * Real.log 5 * s`. -/
theorem Surviving.log_bound {s z : ℝ} (h : Surviving A W E K J M μ r δ x)
    (hu : Uniform A 3 2) (hr : 0 ≤ r) (hr' : r ≤ μ) (hμ : μ ≤ δ * s)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000)
    (hx : 0 < x) (hM : ((K ∪ J).card : ℝ) ≤ M)
    (hz : z ≤ W.card * Real.log (3 + δ))
    (hcardW_le : (W.card : ℝ) + K.card + min (K.card : ℝ) J.card ≤ 2.03 * s)
    (cases : (W.card : ℝ) + K.card ≤ 1.2 * s ∨
      ((W.card : ℝ) ≤ 0.5 * s ∧ InternalRows A E K J r ∧
        0.69 * (W.card : ℝ) + K.card ≤ (Real.sqrt 2 + 4 * δ) * s)) :
    z + x ≤ (Real.sqrt 2 + 20 * δ) * Real.log 5 * s := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_right (hr.trans (hr'.trans hμ)) hδ
  have hsq : (1.41 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have target := mul_le_mul_of_nonneg_right hsq hs
  have hsmall := mul_le_mul_of_nonneg_right hδ' hs
  have hw := Nat.cast_nonneg (α := ℝ) W.card
  have hk := Nat.cast_nonneg (α := ℝ) K.card
  have hmin := le_min hk (Nat.cast_nonneg (α := ℝ) J.card)
  have hμ' := hr.trans hr'
  obtain ⟨three, six, five⟩ := projection_rates hδ hδ'
  have bound (B b p : ℝ) (hB : 0 ≤ B) (hx : x ≤ B * Real.log b)
      (hb : Real.log b ≤ p * Real.log 5)
      (hle : 0.69 * W.card + B * p ≤ (Real.sqrt 2 + 20 * δ) * s) :
      z + x ≤ (Real.sqrt 2 + 20 * δ) * Real.log 5 * s := by
    linarith only [hz, hx, mul_le_mul_of_nonneg_left three hw,
      mul_le_mul_of_nonneg_left hb hB, mul_le_mul_of_nonneg_right hle hlog.le]
  rcases h.bound hu hr hμ' hδ hx hM with h | ⟨rough, narrow⟩
  · exact bound _ _ _ (by positivity) h three (by linarith only [hcardW_le, hr, hr',
      hμ, target, hs])
  rcases cases with hwk | ⟨hw', inner, sharp⟩
  · exact bound _ _ _ (by positivity) rough six
      (by linarith only [hwk, hw, target, hs, hr', hμ, hr])
  rcases le_total (K.card : ℝ) J.card with he | he
  · rw [min_eq_left he] at hcardW_le
    exact bound _ _ _ (by positivity) rough six
      (by linarith only [hw', hcardW_le, target, hr', hr, hμ, hs, hw])
  rw [min_eq_right he] at hcardW_le
  rcases narrow inner with small | cost
  · exact bound _ _ _ (by positivity) small six
      (by linarith only [he, hw', hcardW_le, target, hr', hr, hμ, hs, hw])
  have size : K.card + 8 * r ≤ 3 * s := by
    linarith only [hcardW_le, hr', hμ, hsmall, hs, hw, Nat.cast_nonneg (α := ℝ) J.card]
  exact bound _ _ _ (by positivity) cost five
    (by linarith only [sharp, hr, hr', hμ, mul_le_mul_of_nonneg_right size hδ.le])

lemma internal_of_near (h : NearFull A E (insert 0 K) K (J.card + Δ))
    (hd : (Δ : ℝ) ≤ r) (hr : 1 ≤ r) :
    InternalRows A E (insert 0 K) J r := by
  refine ⟨{0}, by simpa using hr, ?_⟩
  intro y hy
  obtain ⟨hy', hn⟩ := Finset.mem_sdiff.mp hy
  have hyK := (mem_insert.mp hy').resolve_left (fun e => hn (mem_singleton.mpr e))
  exact le_trans (by exact_mod_cast h _ hyK) (add_le_add le_rfl hd)

omit [AddCommGroup G] [DecidableEq G] in
lemma PivotCounts.tangent {I : Finset G} {s : ℝ} (h : PivotCounts W K I J A.card U.card Δ)
    (hs : 0 < s) (ha : (A.card : ℝ) = s ^ 2) (hδ : 1 ≤ δ * s)
    (hU : 25 * (Δ : ℝ) * U.card ≤ δ * s ^ 2)
    (cases : (W.card : ℝ) ≤ δ * s ∨ 0.98 * s ≤ I.card) :
    0.69 * (W.card : ℝ) + K.card + 1 ≤ (Real.sqrt 2 + 4 * δ) * s ∧
    (K.card : ℝ) + min (K.card : ℝ) J.card ≤ (2 + δ) * s := by
  obtain ⟨w, k, i, j, size, _, hw, hk, _, hi, _, hj, _, _, hinner, _⟩ := h
  have he : 2 * (w : ℝ) * i + k * ((k : ℝ) + j) ≤ 2 * s ^ 2 + δ * s ^ 2 := by
    have h' : 2 * (w : ℝ) * i + k * ((k : ℝ) + j) ≤
        2 * A.card + (Δ : ℝ) * U.card + 24 * Δ * (i : ℝ) := by exact_mod_cast hinner
    rw [ha] at h'
    have hiu : (i : ℝ) ≤ U.card := by exact_mod_cast (show i ≤ U.card by omega)
    linarith only [h', hU, mul_le_mul_of_nonneg_left hiu (Nat.cast_nonneg (α := ℝ) Δ)]
  have hkw : (K.card : ℝ) ≤ k := by exact_mod_cast hk
  have hww : (W.card : ℝ) ≤ w + (1 : ℝ) := by exact_mod_cast hw
  have hii : (I.card : ℝ) ≤ i := by exact_mod_cast hi
  have hjj : (J.card : ℝ) ≤ j := by exact_mod_cast hj
  have hw_nn : (0 : ℝ) ≤ (w : ℝ) * i := by positivity
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) * j := by positivity
  constructor
  · have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsqrt : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hu : Real.sqrt 2 ≤ 1.42 := by nlinarith
    have ht : 2 * (Real.sqrt 2 * s) * k + 2 * w * (i : ℝ) ≤
        2 * (Real.sqrt 2 * s) ^ 2 + δ * s ^ 2 := by
      have hh : (Real.sqrt 2 * s) ^ 2 = 2 * s ^ 2 := by rw [mul_pow, sq]
      linarith only [hh, he, hk_nn, sq_nonneg (Real.sqrt 2 * s - k)]
    have hW : 2 * (Real.sqrt 2 * s) * (0.69 * W.card) ≤
        2 * w * (i : ℝ) + 2 * (Real.sqrt 2 * s) * (δ * s) := by
      have ha : 0 ≤ Real.sqrt 2 * s := by positivity
      rcases cases with h | h
      · linarith only [hw_nn, mul_le_mul_of_nonneg_left
          (show 0.69 * W.card ≤ δ * s by linarith [Nat.cast_nonneg (α := ℝ) W.card]) ha]
      have hi' : 0.69 * (Real.sqrt 2 * s) ≤ i := by
        linarith only [h, hii, mul_le_mul_of_nonneg_right hu hs.le, hs]
      linarith only [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α := ℝ) w),
        mul_le_mul_of_nonneg_left hww ha, mul_le_mul_of_nonneg_left hδ ha, ha]
    have hh : 0 < Real.sqrt 2 * s := by positivity
    have hsl := mul_le_mul_of_nonneg_right hsqrt (mul_nonneg hs.le (zero_le_one.trans hδ))
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (Real.sqrt 2 * s) by positivity)
    linarith only [ht, hW, mul_le_mul_of_nonneg_left hkw hh.le, hsl,
      mul_le_mul_of_nonneg_left hδ hh.le, hh]
  let m := min (k : ℝ) j
  have hml : m ≤ k := min_le_left _ _
  have hmr : m ≤ j := min_le_right _ _
  have hmn : 0 ≤ m := le_min (by positivity) (by positivity)
  have hs' : (k : ℝ) + m ≤ (2 + δ) * s := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [he, hw_nn, sq_nonneg ((k : ℝ) + m - 2 * s), sq_nonneg s,
      mul_le_mul hml hml hmn (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hδ hs.le, hs]
  exact (add_le_add hkw (min_le_min hkw hjj)).trans hs'

/-- Conditions for paying for a first core and projecting to a second one. The width
alternative uses the internal degrees only for a wide union of the two cores. -/
def Projectable (A V W E : Finset G) (s δ r : ℝ) : Prop :=
  ∃ (K J : Finset G) (Δ : ℕ), K ∪ J ⊆ V ∧ 0 ∈ K ∧ Disjoint K J ∧
    A ⊆ ((W + V) ∪ (K + (K ∪ J))) + E ∧
    NearFull A E K J Δ ∧ (Δ : ℝ) ≤ r ∧
    (W.card : ℝ) + K.card + min (K.card : ℝ) J.card ≤ 2.03 * s ∧
    ((W.card : ℝ) + K.card ≤ 1.2 * s ∨
      ((W.card : ℝ) ≤ 0.5 * s ∧ InternalRows A E K J r ∧
        0.69 * (W.card : ℝ) + K.card ≤ (Real.sqrt 2 + 4 * δ) * s))

variable {s σ : ℝ} {R F : Finset G}

lemma Projectable.mono (h : Projectable A V W E s δ r)
    (he : E ⊆ F) (hr : r ≤ σ) : Projectable A V W F s δ σ := by
  obtain ⟨K, J, d, sub, z, disj, cov, full, hd, three, cases⟩ := h
  refine ⟨K, J, d, sub, z, disj, cov.trans (add_subset_add_left he),
    full.restrict Subset.rfl Subset.rfl he, hd.trans hr, three, ?_⟩
  rcases cases with h | ⟨hw, ⟨Z, hz, bad⟩, sharp⟩
  · exact Or.inl h
  refine Or.inr ⟨hw, ⟨Z, hz.trans hr, ?_⟩, sharp⟩
  intro y hy
  apply le_trans _ ((bad y hy).trans (add_le_add le_rfl hr))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨ha, hn⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨hb, h'⟩ := mem_inter.mp hb
  exact hn ⟨b, mem_inter.mpr ⟨hb, add_subset_add_left he h'⟩⟩

open Filter

/-- A projectable cover gives the lower bound for `s` once the least prime factor is
sufficiently large. -/
theorem effective_projection {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000) (hsmall : 40 * δ ≤ ε) :
    ∃ (P₀ t : ℕ) (σ : ℝ), 0 < t ∧ 0 < σ ∧ ∀ᶠ s : ℝ in atTop,
      ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      P₀ ≤ (Nat.card G).minFac →
      ∀ (A V W R D₀ D₁ : Finset G) (r₀ r₁ : ℕ),
        let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
        let E := signedBall r₀ D₀ + signedBall r₁ D₁
        A.Nonempty → Uniform A 3 2 → 0 ∈ W → W ⊆ V → (V.card : ℝ) ≤ C * s →
        0 ∈ R → (R.card : ℝ) ≤ σ * s → Apart W R E t → TernaryMoves W R E →
        (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
        Real.log (2 + (r₀ : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
        (D₁.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
        Real.log (2 + (r₁ : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
        Projectable A V W E s δ (σ * s) →
        Real.log ((Nat.card G).minFac : ℝ) ≤ (Real.sqrt 2 + ε) * Real.log 5 * s := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  let ε' := ε / 2 * Real.log 5
  have he : 0 < ε' := by unfold ε'; positivity
  obtain ⟨P₀, θ, ζ, hθ, hz, hz', proj⟩ := project_rectangle hC he hδ hδ (by linarith)
  let σ := min (θ / 4) (ζ / 128)
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  let t := Nat.ceil (4 * C / θ)
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have htθ := (div_le_iff₀ hθ).mp (show 4 * C / θ ≤ t from Nat.le_ceil _)
  refine ⟨P₀, t, σ, ht, hσ, ?_⟩
  filter_upwards [proj, eventually_ge_atTop (8 / θ)] with s proj hs
  intro G _ _ _ hp A V W R D₀ D₁ r₀ r₁ s₀ u₀ E ha hu zw hw hv zr hr hap hm
    hd₀ hb₀ hd₁ hb₁ split
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hθs := (div_le_iff₀ hθ).mp hs
  have ze : 0 ∈ E := by
    simpa using Finset.add_mem_add (zero_mem_radius_ball r₀ D₀) (zero_mem_radius_ball r₁ D₁)
  have se : ∀ y ∈ E, -y ∈ E := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
    rw [neg_add]
    exact Finset.add_mem_add (neg_mem_radius_ball ha) (neg_mem_radius_ball hb)
  obtain ⟨S, f, _, hc, len, out, path, err⟩ :=
    radix_paths (by decide : 0 < 3) (by decide) ze se zw zr ht hm hap
  have hc' : (t : ℝ) * S.card ≤ 2 * (W.card : ℝ) + t * ((R.card : ℝ) + 2) := by
    exact_mod_cast hc
  have hroot : (S.card : ℝ) ≤ θ * s := by
    have hR : (R.card : ℝ) + 2 ≤ θ * s / 2 := by
      linarith only [hθs, hr, mul_le_mul_of_nonneg_right
        (show σ ≤ θ / 4 from min_le_left _ _) hs'.le]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < t by exact_mod_cast ht)
    linarith only [hc', mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_right htθ hs'.le, (Nat.cast_le.mpr (card_le_card hw)).trans hv]
  have mix : MixedRules W S E f := by
    refine ⟨?_, out, path, ?_⟩
    · intro y hy
      rw [len y hy]
      decide
    intro y hy
    rw [len y hy]
    exact err y hy
  have hσζ : σ ≤ ζ / 128 := min_le_right _ _
  have hh := mul_le_mul_of_nonneg_right hσζ hs'.le
  obtain ⟨K, J, Δ, sub, zk, disj, cover, full, hΔ, three, cases⟩ :=
    split
  have hd : 128 * (Δ : ℝ) ≤ ζ * s := by linarith only [hΔ, hh]
  have hcost : ruleCost W S f δ ≤ W.card * Real.log (3 + δ) := by
    simpa using ruleCost_le (by decide : 0 < 3) hδ.le len
  let x := Real.log ((Nat.card G).minFac : ℝ) - ruleCost W S f δ - ε' * s
  have total : ruleCost W S f δ + x ≤ (Real.sqrt 2 + 20 * δ) * Real.log 5 * s := by
    by_cases hx : 0 < x
    · have hsize : ((K ∪ J ∪ V).card : ℝ) ≤ C * s := by rwa [union_eq_right.mpr sub]
      have h := proj G hp A W S V K J D₀ D₁ r₀ r₁ Δ f ha hu hroot
        hd₀ hb₀ hd₁ hb₁ mix
        ⟨3, by decide, by decide, len⟩ cover hsize zk disj full hd hx
      exact h.log_bound hu (by positivity) (by nlinarith only [mul_pos hz hs'])
        (mul_le_mul_of_nonneg_right hz' hs'.le) hδ hδ' hx
        ((Nat.cast_le.mpr (card_le_card sub)).trans hv) hcost three
        (cases.imp_right fun h => ⟨h.1, by
          obtain ⟨Z, hZ, bad⟩ := h.2.1
          have hle : σ * s ≤ ζ / 32 * s := by linarith only [hh, mul_pos hz hs']
          exact ⟨Z, hZ.trans hle, fun y hy => (bad y hy).trans (add_le_add le_rfl hle)⟩,
            h.2.2⟩)
    have hw' : (W.card : ℝ) ≤ 2.03 * s := by
      linarith only [three, Nat.cast_nonneg (α := ℝ) K.card,
        le_min (Nat.cast_nonneg (α := ℝ) K.card) (Nat.cast_nonneg (α := ℝ) J.card)]
    have hsqrt : 1.41 ≤ Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [le_of_not_gt hx, hcost, mul_le_mul_of_nonneg_left
      (projection_rates hδ hδ').1 (Nat.cast_nonneg (α := ℝ) W.card),
      mul_le_mul_of_nonneg_right hw' hlog.le, mul_le_mul_of_nonneg_right hsqrt (mul_pos
        hlog hs').le,
      mul_pos hlog hs', mul_pos hδ (mul_pos hlog hs')]
  unfold x ε' at total
  linarith only [total, mul_le_mul_of_nonneg_right hsmall (mul_pos hlog hs').le]

lemma RectParts.projectable {X I : Finset G} {b : ℕ}
    (p : RectParts X W K I J) (hx : X ⊆ V)
    (hcov : A ⊆ ((W + X) ∪ (K + (K ∪ J))) + E) (hj : NearFull A E K J b)
    (hE : E ⊆ F) (hb : (b : ℝ) + 1 ≤ r)
    (three : (W.card : ℝ) + K.card + min (K.card : ℝ) J.card + 2 ≤ 2.03 * s)
    (cases : (W.card : ℝ) + K.card + 1 ≤ 1.2 * s ∨
      ((W.card : ℝ) ≤ 0.5 * s ∧ NearFull A E (insert 0 K) K (J.card + b) ∧
        0.69 * (W.card : ℝ) + K.card + 1 ≤ (Real.sqrt 2 + 4 * δ) * s)) :
    Projectable A V W F s δ r := by
  have hw := p.zero
  have hwx : W ⊆ X := by rw [p.cover]; exact subset_union_left.trans subset_union_left
  have hkx : K ⊆ X := by rw [p.cover]; exact subset_union_right.trans subset_union_left
  have hjx : J ⊆ X := by rw [p.cover]; exact subset_union_right.trans subset_union_right
  have inc : K ⊆ insert 0 K := subset_insert _ _
  have hu := union_subset_union inc (Subset.refl J)
  have hK : insert 0 K ⊆ V := insert_subset (hx (hwx hw)) (hkx.trans hx)
  have disj : Disjoint (insert 0 K) J := by
    refine disjoint_insert_left.mpr ⟨?_, p.cross.mono subset_union_right subset_union_right⟩
    exact disjoint_left.mp (p.cross.mono subset_union_left subset_union_right) hw
  have cap : ((insert 0 K).card : ℝ) ≤ K.card + (1 :
    ℝ) := by exact_mod_cast card_insert_le _ _
  refine ⟨insert 0 K, J, b + 1, union_subset hK (hjx.trans hx), mem_insert_self _ _,
    disj, hcov.trans (add_subset_add (union_subset_union (add_subset_add_left hx)
      (add_subset_add inc hu)) hE), ?_, by simpa using hb, ?_, ?_⟩
  · intro y hy
    let g (z : G) := ¬(A ∩ ({y + z} + F)).Nonempty
    have h := hj.restrict (Subset.refl K) (Subset.refl J) hE y hy
    have hsub : (insert 0 K).filter g ⊆ insert 0 (K.filter g) := by
      intro a ha
      obtain ⟨ha, hg⟩ := mem_filter.mp ha
      rcases mem_insert.mp ha with rfl | ha'
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_filter.mpr ⟨ha', hg⟩)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right h 1))
  · have hmin : min ((insert 0 K).card : ℝ) J.card ≤ min (K.card : ℝ) J.card + 1 := by
      rw [← min_add_add_right]
      exact min_le_min cap (by linarith)
    linarith only [cap, hmin, three]
  rcases cases with h | ⟨hw, h, sharp⟩
  · exact Or.inl (by linarith)
  have hr' : 1 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) b]
  exact Or.inr ⟨hw, internal_of_near (h.restrict Subset.rfl Subset.rfl hE)
    (by linarith) hr', by linarith⟩

/-- A sufficiently small first core admits projection. -/
lemma RectParts.projectable_of_small_first_core {X I : Finset G}
    (p : RectParts X W K I J) (hx : X ⊆ V) (h : PivotCounts W K I J A.card V.card Δ)
    (hcov : A ⊆ ((W + X) ∪ (K + (K ∪ J))) + E)
    (hj : NearFull A E K J (24 * Δ + Δ + 1))
    (inner : NearFull A E (insert 0 K) K (J.card + (24 * Δ + Δ + 1)))
    (hE : E ⊆ F) (hb : 4 * ((24 * Δ + Δ + 1 : ℕ) : ℝ) ≤ r)
    (hs : 0 < s) (ha : (A.card : ℝ) = s ^ 2) (hδ : δ ≤ 1 / 10000)
    (hr : 8 * r ≤ δ * s) (hV : r * V.card ≤ δ * s ^ 2)
    (hw : (W.card : ℝ) ≤ 8 * r) : Projectable A V W F s δ (16 * r) := by
  have hcast := Nat.cast_nonneg (α := ℝ) Δ
  have hr_one : 1 ≤ r := by push_cast at hb; linarith only [hb, hcast]
  have hcardΔ_le : 25 * (Δ : ℝ) * V.card ≤ δ * s ^ 2 := by
    have le : 25 * (Δ : ℝ) ≤ r := by push_cast at hb; linarith only [hb, hcast]
    exact (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans hV
  obtain ⟨tangent, combined⟩ := h.tangent hs ha (by linarith) hcardΔ_le (Or.inl (hw.trans hr))
  have hsmall := mul_le_mul_of_nonneg_right hδ hs.le
  refine p.projectable hx hcov hj hE (by linarith only [hb, hr_one]) ?_ (Or.inr ⟨?_,
    inner, tangent⟩)
  · linarith only [hw, combined, hsmall, hr, hr_one, hs]
  linarith only [hw, hr, hsmall, hs]

/-- Exclusion at a given testing radius after a choice of marks. -/
def ProjectionExcluded {G : Type} [AddCommGroup G] [DecidableEq G]
    (A U F R : Finset G) (s ε ζ : ℝ) : Prop :=
  ∀ W ⊆ U, 0 ∈ W → ∀ Z : Finset G, (Z.card : ℝ) ≤ 16 * (ζ * s) →
    TernaryMoves W (R ∪ Z) F →
    ¬Projectable A U W F s (min (ε / 40) (1 / 10000)) (16 * (ζ * s))

lemma eventual_exclusion {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ (P₀ t₃ : ℕ) (σ : ℝ), 0 < σ ∧ ∀ᶠ s : ℝ in atTop,
      ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      P₀ ≤ (Nat.card G).minFac →
      ∀ (A U R X Y F : Finset G) (a b t : ℕ) (ζ : ℝ),
        let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
        A.Nonempty → Uniform A 3 2 → (U.card : ℝ) ≤ C * s →
        0 ∈ R → (R.card : ℝ) ≤ ζ * s → t₃ ≤ t → 0 < ζ → ζ ≤ σ →
        (X.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
        Real.log (2 + (a : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
        (Y.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
        Real.log (2 + (b : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
        0 ∈ F → F ⊆ signedBall a X + signedBall b Y →
        Apart U R (signedBall a X + signedBall b Y) t →
        (¬ Real.log ((Nat.card G).minFac : ℝ) ≤ (Real.sqrt 2 + ε) * Real.log 5 * s) →
        ProjectionExcluded A U F R s ε ζ := by
  let ρ := min (ε / 40) (1 / 10000)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ' : 40 * ρ ≤ ε := by linarith [show ρ ≤ ε / 40 from min_le_left _ _]
  obtain ⟨P₃, t₃, σ, _, hσ, proj⟩ :=
    effective_projection hC hε hρ (min_le_right _ _) hρ'
  refine ⟨P₃, t₃, σ / 32, by positivity, ?_⟩
  filter_upwards [proj, eventually_gt_atTop 0] with s pay hs0
  intro G _ _ _ hP A U R X Y F a b t ζ s₀ u₀ hA hu hU zR hR ht hz hζ hx ha hy hb zF he hap cut
    W hw zw Z hz' hm split
  have hroot : ((R ∪ Z).card : ℝ) ≤ σ * s := by
    have hc : ((R ∪ Z).card : ℝ) ≤ R.card + (Z.card :
      ℝ) := by exact_mod_cast card_union_le _ _
    linarith only [hc, hR, hz', mul_le_mul_of_nonneg_right hζ hs0.le, mul_pos hz hs0]
  have ap := (hap.restrict hw (subset_union_left (s₂ := Z))).shorten
    (he zF) ht
  have hmove : TernaryMoves W (R ∪ Z) (signedBall a X + signedBall b Y) := by
    intro x hxx
    obtain ⟨y, hyy, hn, z, hzz, hrel⟩ := hm x hxx
    exact ⟨y, hyy, hn, z, hzz, he hrel⟩
  have hsize : 16 * (ζ * s) ≤ σ * s := by
    linarith only [mul_le_mul_of_nonneg_right hζ hs0.le, mul_pos hz hs0]
  have hlog := pay G hP A U W _ X Y a b hA hu zw hw hU (mem_union_left _ zR)
    hroot ap hmove hx ha hy hb (split.mono he hsize)
  exact cut hlog

/-- Excluding projection forces the first core to contain more than `8 * ζ * s` letters. -/
lemma ProjectionExcluded.large_first_core {X I : Finset G} {ε ζ : ℝ}
    (h : ProjectionExcluded A V F R s ε ζ) (p : RectParts X W K I J) (hx : X ⊆ V)
    (cnt : PivotCounts W K I J A.card V.card Δ)
    (cov : A ⊆ ((W + X) ∪ (K + (K ∪ J))) + E)
    (hj : NearFull A E K J (24 * Δ + Δ + 1))
    (inner : NearFull A E (insert 0 K) K (J.card + (24 * Δ + Δ + 1)))
    (he : E ⊆ F) (hb : 4 * ((24 * Δ + Δ + 1 : ℕ) : ℝ) ≤ ζ * s)
    (hs : 0 < s) (ha : (A.card : ℝ) = s ^ 2)
    (hr : 8 * ζ ≤ min (ε / 40) (1 / 10000))
    (hV : ζ * V.card ≤ min (ε / 40) (1 / 10000) * s) :
    8 * (ζ * s) < W.card := by
  apply lt_of_not_ge
  intro hw
  have hwx : W ⊆ X := by rw [p.cover]; exact subset_union_left.trans subset_union_left
  have hz : 0 ≤ ζ * s := le_trans (by positivity) hb
  refine h W (hwx.trans hx) p.zero W (by linarith only [hw, hz]) ?_
    (p.projectable_of_small_first_core hx cnt cov hj inner he hb hs ha (min_le_right _ _)
      (by linarith only [mul_le_mul_of_nonneg_right hr hs.le])
      (by linarith only [mul_le_mul_of_nonneg_right hV hs.le]) hw)
  intro y hy
  exact ((Finset.mem_sdiff.mp hy).2 (mem_union_right _ (Finset.mem_sdiff.mp hy).1)).elim

lemma RectParts.projectable_of_price {X I : Finset G} {w k i j : ℝ}
    (p : RectParts X W K I J) (hx : X ⊆ V) (h : PivotCounts W K I J A.card V.card Δ)
    (hcov : A ⊆ ((W + X) ∪ (K + (K ∪ J))) + E)
    (hj : NearFull A E K J (24 * Δ + Δ + 1))
    (inner : NearFull A E (insert 0 K) K (J.card + (24 * Δ + Δ + 1)))
    (hE : E ⊆ F) (hb : 4 * ((24 * Δ + Δ + 1 : ℕ) : ℝ) ≤ r)
    (hs : 1000000 ≤ s) (ha : (A.card : ℝ) = s ^ 2)
    (hr : 8 * r ≤ δ * s) (hV : r * V.card ≤ δ * s ^ 2)
    (deg : NormalizedDegrees W K I J s w k i j) (long : 3.281 * s < X.card)
    (price : 3.28 ≤ w + k + i + j → 1.09 ≤ w + k → w < 0.323 ∧ 0.98 ≤ i) :
    Projectable A V W F s δ (16 * r) := by
  have hs₀ : 0 < s := by linarith only [hs]
  have hn : 3.28 ≤ w + k + i + j := by
    have xc : (X.card : ℝ) ≤ W.card + (K.card : ℝ) + (I.card + (J.card : ℝ)) := by
      rw [p.cover]
      exact_mod_cast (card_union_le (W ∪ K) (I ∪ J)).trans
        (Nat.add_le_add (card_union_le W K) (card_union_le I J))
    apply le_of_mul_le_mul_right _ hs₀
    linarith only [xc, long, deg.highW, deg.highK, deg.highI, deg.highJ, hs]
  have three := deg.combined p hs long (by
    by_cases h : w + k ≤ 1.1
    · exact Or.inl h
    obtain ⟨hw, hi⟩ := price hn (by linarith only [h])
    exact Or.inr ⟨by linarith only [hw], hi⟩)
  have hcast := Nat.cast_nonneg (α := ℝ) Δ
  have hr_one : 1 ≤ r := by push_cast at hb; linarith only [hb, hcast]
  refine p.projectable hx hcov hj hE (by linarith only [hb, hr_one])
    (by linarith only [three, hs]) ?_
  by_cases hshort : w + k < 1.09
  · left
    linarith only [deg.highW, deg.highK, mul_lt_mul_of_pos_right hshort hs₀, hs]
  obtain ⟨hw, hi⟩ := price hn (not_lt.mp hshort)
  have hcardΔ_le : 25 * (Δ : ℝ) * V.card ≤ δ * s ^ 2 := by
    have le : 25 * (Δ : ℝ) ≤ r := by push_cast at hb; linarith only [hb, hcast]
    exact (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans hV
  have hi' : 0.98 * s ≤ I.card := by
    linarith only [deg.lowI, mul_le_mul_of_nonneg_right hi hs₀.le, hs]
  exact Or.inr ⟨by linarith only [deg.highW, mul_lt_mul_of_pos_right hw hs₀, hs],
    inner, (h.tangent hs₀ ha (by linarith only [hr, hr_one]) hcardΔ_le (Or.inr hi')).1⟩

lemma ProjectionExcluded.neighbours {X I D : Finset G} {ε ζ : ℝ} {m : ℕ}
    (h : ProjectionExcluded A V F R s ε ζ) (p : RectParts X W K I J) (hx : X ⊆ V)
    (pr : Projectable A V W F s (min (ε / 40) (1 / 10000)) (16 * (ζ * s)))
    (hi : NearFull A E W I d) (hw : 8 * (ζ * s) < W.card)
    (hd : 4 * (d : ℝ) ≤ ζ * s) (hr : (R.card : ℝ) ≤ ζ * s) (hm : (m : ℝ) ≤ ζ * s)
    (hD : D ⊆ I)
    (move : ∀ Z : Finset G, (∀ x ∈ W \ (R ∪ Z),
      m < (nbhdIn (D \ (R ∪ Z)) (fun a b => (A ∩ ({a + b} + E)).Nonempty) x).card) →
      TernaryMoves W (R ∪ Z) F) : (D.card : ℝ) ≤ 8 * (ζ * s) := by
  by_contra! hlarge
  have hnear : NearFull A E W D d := fun _ hx => hi _ (hD hx)
  obtain ⟨Z, hz, good, _⟩ := hnear.many_neighbours hd hw hlarge
  have hz' : (Z.card : ℝ) ≤ ζ * s := le_trans
    (by exact_mod_cast (show Z.card ≤ 4 * d by omega)) hd
  have hwx : W ⊆ X := by rw [p.cover]; exact subset_union_left.trans subset_union_left
  exact h W (hwx.trans hx) p.zero Z (by linarith [Nat.cast_nonneg (α := ℝ) Z.card])
    (move Z (enough_after_deletion good hr hz' hm).1) pr

/-- If few first-wing letters are distant, many second-wing letters lie outside the sum of two core
letters and the error set. -/
lemma RectParts.many_distant_second_wing_letters {X I : Finset G}
    (p : RectParts X W K I J) (ze : 0 ∈ E) (he : E + E ⊆ F)
    (hc : ((W ∪ K).card : ℝ) ≤ 1.0906 * s)
    (hr : r ≤ s / 1000000) (no : ¬ SmallExpansion X F s)
    (hi : ((I \ ((2 : ℕ) • W + (W ∪ (K ∪ J)) + E)).card : ℝ) ≤ 8 * r) :
    8 * r < (J \ ((W ∪ K) + (W ∪ K) + E)).card := by
  by_contra! hj
  let B := W ∪ K
  let D := I \ ((2 : ℕ) • W + (W ∪ (K ∪ J)) + E)
  let T := J \ (B + B + E)
  let L := B ∪ (D ∪ T)
  have hl : L ⊆ X := by
    rw [p.cover]
    exact union_subset_union Subset.rfl (union_subset_union sdiff_subset sdiff_subset)
  have z : 0 ∈ L := mem_union_left _ (mem_union_left _ p.zero)
  have hB : B ⊆ L := subset_union_left
  have hshort : L ⊆ (2 : ℕ) • L + E := by
    intro y hy
    rw [two_smul]
    simpa using add_mem_add (add_mem_add hy z) ze
  have hJ : J ⊆ (2 : ℕ) • L + E := by
    intro y hy
    by_cases hy' : y ∈ B + B + E
    · rw [two_smul]
      exact add_subset_add (add_subset_add hB hB) Subset.rfl hy'
    exact hshort (mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hy, hy'⟩)))
  have hw : W ∪ (K ∪ J) ⊆ (2 : ℕ) • L + E := union_subset
    (subset_union_left.trans (hB.trans hshort))
    (union_subset (subset_union_right.trans (hB.trans hshort)) hJ)
  have hL_sub : (2 : ℕ) • L + E ⊆ (4 : ℕ) • L + F :=
    add_subset_add (nsmul_subset_nsmul Subset.rfl z (by decide))
      (fun _ hy => he (by simpa using add_mem_add hy ze))
  have hcount : (L.card : ℝ) ≤ B.card + (D.card + (T.card : ℝ)) := by
    exact_mod_cast (card_union_le B (D ∪ T)).trans (Nat.add_le_add_left (card_union_le D T) _)
  change (D.card : ℝ) ≤ _ at hi
  change (T.card : ℝ) ≤ _ at hj
  change (B.card : ℝ) ≤ _ at hc
  apply no
  refine Or.inr (Or.inl ⟨L, hl, by linarith only [hi, hj, hc, hcount, hr], ?_⟩)
  rw [p.cover]
  refine union_subset (hB.trans (hshort.trans hL_sub)) (union_subset ?_ (hJ.trans hL_sub))
  intro y hy
  by_cases hy' : y ∈ (2 : ℕ) • W + (W ∪ (K ∪ J)) + E
  · have sub : (2 : ℕ) • W ⊆ (2 : ℕ) • L :=
      nsmul_subset_nsmul (subset_union_left.trans hB) z le_rfl
    have hx := add_subset_add (add_subset_add sub hw) (Subset.refl E) hy'
    rw [← add_assoc, ← add_nsmul, add_assoc] at hx
    exact add_subset_add Subset.rfl he hx
  exact hL_sub (hshort (mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hy, hy'⟩))))

lemma doubled_radius {D b : ℕ} (hD : 363 ≤ D) (hs : 1000000 ≤ s)
    (hb : 1 ≤ b) (hb' : b ≤ (Nat.floor s) ^ 362) :
    (500 * b + 500) + (500 * b + 500) ≤ testRadius s D := by
  have hm : 4 ≤ Nat.floor s := Nat.le_floor (by push_cast; linarith)
  have hp : 0 < Nat.floor s := lt_of_lt_of_le (by decide : 0 < 4) hm
  have lift (a : ℕ) (ha : b ≤ Nat.floor s ^ a) (hle : a + 1 ≤ D) :
      b * 4 ≤ Nat.floor s ^ D := by
    apply (Nat.mul_le_mul ha hm).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp hle
  have hl := lift 362 hb' hD
  unfold testRadius
  apply le_trans _ (Nat.mul_le_mul_left 500 hl)
  clear * - hb
  linarith only [hb]

/-- If the test at first-wing neighbours can force closed moves, the second wing alone can
still require more than four core letters. -/
lemma RectParts.small_core_and_wing_failure {X I : Finset G} {w k i j : ℝ}
    (p : RectParts X W K I J) (deg : NormalizedDegrees W K I J s w k i j)
    (ze : 0 ∈ E) (he : E + E ⊆ F) (hs : 0 < s) (hr_one : 1 ≤ r) (hr : r ≤ s / 1000000)
    (no : ¬ SmallExpansion X F s)
    (hi : ((I \ ((2 : ℕ) • W + (W ∪ (K ∪ J)) + E)).card : ℝ) ≤ 8 * r)
    (one : ((I \ ((W ∪ K) + (W ∪ K) + E)).card : ℝ) ≤ 8 * r ∨
      ((J \ ((W ∪ K) + (W ∪ K) + E)).card : ℝ) ≤ 8 * r)
    (price : 3.28 ≤ w + k + i + j → 1.09 ≤ w + k →
      w < 0.323 ∧ 0.98 ≤ i ∧ k + j ≤ 2.30 - 2.13 * w ∧
        4 * w + 3 * j < 3.28 ∧ 2 * (w + k) + j < 3.28) :
    ((W ∪ K).card : ℝ) ≤ 1.0905 * s ∧ WingFailure (W ∪ K) J I F r := by
  have lef : E ⊆ F := fun _ h => he (by simpa using add_mem_add h ze)
  have zf := lef ze
  have mono (Y D : Finset G) (h : ((Y \ (D + E)).card : ℝ) ≤ 8 * r) :
      ((Y \ (D + F)).card : ℝ) ≤ 8 * r :=
    (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff Subset.rfl
      (add_subset_add_left lef)))).trans h
  obtain ⟨hc, _⟩ | ⟨_, _, _, _, _, _, hard, _⟩ :=
    deg.width_alternative p zf hs hr hr_one no (one.imp (mono I _) (mono J _)) price
  · have hj := p.many_distant_second_wing_letters ze he (by linarith only [hc, hs]) hr no hi
    exact ⟨hc, small_wing (by rw [p.cover, union_comm J I]) (mem_union_left _ p.zero)
      zf hc hr no (mono I _ (one.resolve_right hj.not_ge))⟩
  exact (hard.not_ge (mono I _ hi)).elim

/-- If projection is excluded, at most `8 * (ζ * s)` letters of `I` lie outside the indicated
sumset. -/
theorem ProjectionExcluded.few_distant {X I : Finset G} {m : ℕ} {ε ζ : ℝ}
    (h : ProjectionExcluded A V F R s ε ζ) (p : RectParts X W K I J) (hx : X ⊆ V)
    (pr : Projectable A V W F s (min (ε / 40) (1 / 10000)) (16 * (ζ * s)))
    (hi : NearFull A E W I d) (hw : 8 * (ζ * s) < W.card)
    (hd : 4 * (d : ℝ) ≤ ζ * s) (hr : (R.card : ℝ) ≤ ζ * s) (hm : (m : ℝ) ≤ ζ * s)
    (zr : 0 ∈ R) (zf : 0 ∈ F) (zh : 0 ∈ H) (hH : H ⊆ F) (hap : Apart V R F t)
    (move : ∀ (R' F' : Finset G) (t : ℕ), 0 ∈ F' → 0 ∈ R' →
      H ⊆ F' → Apart X R' F' t →
      ∀ D ⊆ I, Disjoint D ((2 : ℕ) • W + (W ∪ (K ∪ J)) + F') →
        (∀ x ∈ W \ R', m < (nbhdIn (D \ R')
          (fun a b => (A ∩ ({a + b} + E)).Nonempty) x).card) → TernaryMoves W R' F') :
    ((I \ ((2 : ℕ) • W + (W ∪ (K ∪ J)) + H)).card : ℝ) ≤ 8 * (ζ * s) := by
  apply h.neighbours p hx pr hi hw hd hr hm sdiff_subset
  intro Z hz
  have ht : Apart X (R ∪ Z) H t := by
    intro x hx' y hy hn j hj hj' he
    exact hap.restrict hx subset_union_left x hx' y hy hn j hj hj'
      (nsmul_subset_nsmul hH zf le_rfl he)
  have go := move _ H t zh (mem_union_left _ zr) Subset.rfl ht _
    sdiff_subset (disjoint_left.mpr fun _ hy => (mem_sdiff.mp hy).2) hz
  intro x hx
  obtain ⟨a, ha, hn, b, hb, he⟩ := go x hx
  exact ⟨a, ha, hn, b, hb, hH he⟩

end TripleSums
