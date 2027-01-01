/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.DegreeSum
public import TripleSums.Clusters

/-!
We apply the split Caro–Wei estimate to nonneighbours to bound the weighted sum of
logarithmic radices. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section

/-! ### Degree bounds on nonneighbours -/

section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]

/-- Decomposing `x ∈ A` into a pair `(p.1, p.2) ∈ st.V × st.V` with `x - (p.1 + p.2) ∈ cleanE
st`. -/
private lemma decode_pair {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) {x : G} (hx : x ∈ A) :
    ∃ p : G × G, p.1 ∈ st.V ∧ p.2 ∈ st.V ∧ x - (p.1 + p.2) ∈ cleanE st := by
  obtain ⟨s, hs, e, he, hx_eq⟩ := mem_add.mp (st.hcov hx)
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := mem_add.mp hs
  exact ⟨(v₁, v₂), hv₁, hv₂, by rw [← hx_eq, add_sub_cancel_left]; exact he⟩

/-- If `x ∈ A`, `x - (p.1 + p.2) ∈ cleanE st`, and `bag2 p =
  u ::ₘ v ::ₘ 0`, then `x ∈ pairFibre st
u v`. -/
private lemma mem_pairFibre_of_bag2 {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak)
    {x u v : G} {p : G × G} (hxA : x ∈ A) (he : x - (p.1 + p.2) ∈ cleanE st)
    (hbag : bag2 p = u ::ₘ v ::ₘ 0) : x ∈ pairFibre st u v := by
  have hsum : p.1 + p.2 = u + v := by
    rcases (bag2_eq_iff p u v).mp hbag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  rw [hsum] at he
  exact mem_inter.mpr ⟨hxA, mem_image.mpr ⟨x - (u + v), he, by abel⟩⟩

open scoped Classical in
/-- Any finite set `X` catches at most `X.card` elements of `S ⊆ st.Y'` at radius `r3 6`. -/
private lemma catch_Y'_card_le {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    (S X : Finset G) (hSY : S ⊆ st.Y') :
    (S.filter fun y => ∃ x ∈ X, Cost2 (cleanE st) st.suite.P₃ (r3 6) (y -
      x)).card ≤ X.card := by
  have hsymE : ∀ z ∈ cleanE st, -z ∈ cleanE st := fun _ hx => neg_mem_twoPoolBall hx
  let Bad := S.filter fun y => ∃ x ∈ X, Cost2 (cleanE st) st.suite.P₃ (r3 6) (y - x)
  have hex (y : G) : ∃ x : G, y ∈ Bad → x ∈ X ∧
    Cost2 (cleanE st) st.suite.P₃ (r3 6) (y - x) := by
    by_cases hy : y ∈ Bad
    · obtain ⟨x, hxX, hc⟩ := (mem_filter.mp hy).2; exact ⟨x, fun _ => ⟨hxX, hc⟩⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose f hf using hex
  have hinj : Set.InjOn f (↑Bad : Set G) := by
    intro y₁ hy₁ y₂ hy₂ he
    rw [mem_coe] at hy₁ hy₂
    by_contra hne
    have hleft := (hf y₁ hy₁).2
    have hright := (hf y₂ hy₂).2
    rw [← he] at hright
    have hdiff : y₁ - y₂ ∈ (2 : ℕ) • cleanF3 st := by
      have h := hleft.minus hsymE hright
      rw [show (y₁ - f y₁) - (y₂ - f y₁) = y₁ - y₂ by abel,
        show r3 6 + r3 6 = 2 * r3 6 by omega] at h
      dsimp only [cleanF3]; rw [nsmul_add, ← mul_nsmul, mul_comm (r3 6),
        signedBall_nsmul]; exact h
    have hy₁Y : y₁ ∈ st.Y := by
      have := hSY (mem_filter.mp hy₁).1; rw [st.hY'_eq] at this; exact (mem_sdiff.mp this).1
    have hy₂V : y₂ ∈ st.V := by
      have := hSY (mem_filter.mp hy₂).1
      rw [st.hY'_eq] at this; have hY := (mem_sdiff.mp this).1
      rw [st.hY_eq] at hY; exact (mem_sdiff.mp hY).1
    exact isolated_of_mem_Y st hd hP_den hy₁Y hy₂V hne (by omega : 2 ≤ 4 * (V_max + 1)) hdiff
  calc Bad.card = (Bad.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ X.card := card_le_card (image_subset_iff.mpr fun y hy => (hf y hy).1)

open scoped Classical in
/-- Any finite set `X` catches at most `X.card` elements of `st.partners y` via `vtilde y` at
radius `r3 6`. -/
private lemma catch_Zy_card_le {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) (ex : StabilizedExits st)
    {y : G} (hy : y ∈ st.Y') (X : Finset G) :
    ((st.partners y).filter fun z => ∃ x ∈ X,
      Cost2 (cleanE st) st.suite.P₃ (r3 6) (ex.vtilde y z - x)).card ≤ X.card := by
  have hsymE : ∀ z ∈ cleanE st, -z ∈ cleanE st := fun _ hx => neg_mem_twoPoolBall hx
  let Bad := (st.partners y).filter fun z => ∃ x ∈ X,
    Cost2 (cleanE st) st.suite.P₃ (r3 6) (ex.vtilde y z - x)
  have hex (z : G) : ∃ x : G, z ∈ Bad →
      x ∈ X ∧ Cost2 (cleanE st) st.suite.P₃ (r3 6) (ex.vtilde y z - x) := by
    by_cases hz : z ∈ Bad
    · obtain ⟨x, hxX, hc⟩ := (mem_filter.mp hz).2; exact ⟨x, fun _ => ⟨hxX, hc⟩⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose f hf using hex
  have hinj : Set.InjOn f (↑Bad : Set G) := by
    intro z₁ hz₁ z₂ hz₂ he
    rw [mem_coe] at hz₁ hz₂
    by_contra hne
    have hleft := (hf z₁ hz₁).2
    have hright := (hf z₂ hz₂).2
    rw [← he] at hright
    have hdiff : Cost2 (cleanE st) st.suite.P₃ (2 * r3 6) (ex.vtilde y z₁ -
      ex.vtilde y z₂) := by
      have h := hleft.minus hsymE hright
      rw [show (ex.vtilde y z₁ - f z₁) - (ex.vtilde y z₂ - f z₁) =
        ex.vtilde y z₁ - ex.vtilde y z₂ by abel,
        show r3 6 + r3 6 = 2 * r3 6 by omega] at h
      exact h
    exact ex.hvtilde_sep y hy z₁ (mem_filter.mp hz₁).1 z₂ (mem_filter.mp hz₂).1 hne hdiff
  calc Bad.card = (Bad.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ X.card := card_le_card (image_subset_iff.mpr fun z hz => (hf z hz).1)

omit [Finite G] in
/-- `5 • st.V` contains any 5-term sum of elements of `st.V`. -/
private lemma mem_five_V {V : Finset G} {u₁ u₂ u₃ u₄ u₅ : G}
    (hV_mem'' : u₁ ∈ V) (hV_memBound : u₂ ∈ V) (hV_memUpper : u₃ ∈
      V) (hV_mem' : u₄ ∈
      V) (hV_mem : u₅ ∈ V) :
    u₁ + u₂ + u₃ + u₄ + u₅ ∈ (5 : ℕ) • V := by
  have := multiset_sum_mem_nsmul (A := V) (h := 5) (v :=
    u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ u₄ ::ₘ u₅ ::ₘ 0)
    (by simp) (fun x hx => by
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
  simpa [add_assoc] using this

/-- Relation `Cost2 (cleanE st) ∅ 6 (v_sum - s.sum)` from 3 input elements and 3 decoded output
pairs with equal sum. -/
private lemma cost2_six_of_triple {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak)
    {a₁ a₂ a₃ x₁ x₂ x₃ t₁ t₂ t₃ : G} {p₁ p₂ p₃ : G × G}
    (hsum : x₁ + x₂ + x₃ = a₁ + a₂ + a₃)
    (ha₁ : a₁ - t₁ ∈ cleanE st) (ha₂ : a₂ - t₂ ∈
      cleanE st) (ha₃ : a₃ - t₃ ∈ cleanE st)
    (he₁ : x₁ - (p₁.1 + p₁.2) ∈ cleanE st) (he₂ : x₂ -
      (p₂.1 + p₂.2) ∈ cleanE st)
    (he₃ : x₃ - (p₃.1 + p₃.2) ∈ cleanE st) :
    Cost2 (cleanE st) ∅ 6
      (t₁ + t₂ + t₃ -
        (p₁.1 ::ₘ p₁.2 ::ₘ p₂.1 ::ₘ p₂.2 ::ₘ p₃.1 ::ₘ p₃.2 ::ₘ 0).sum) := by
  have hsymE : ∀ z ∈ cleanE st, -z ∈ cleanE st := fun _ hx => neg_mem_twoPoolBall hx
  have hE1 : (1 : ℕ) • cleanE st + signedBall 1 (∅ : Finset G) = cleanE st := by
    ext x; simp [mem_add, signedBall]
  have hleft : Cost2 (cleanE st) ∅ 1 (x₁ - (p₁.1 + p₁.2)) := by rw [Cost2, hE1]; exact he₁
  have hright : Cost2 (cleanE st) ∅ 1 (x₂ - (p₂.1 + p₂.2)) := by
    rw [Cost2, hE1]
    exact he₂
  have hthird : Cost2 (cleanE st) ∅ 1 (x₃ - (p₃.1 + p₃.2)) := by
    rw [Cost2, hE1]
    exact he₃
  have g1 : Cost2 (cleanE st) ∅ 1 (a₁ - t₁) := by rw [Cost2, hE1]; exact ha₁
  have g2 : Cost2 (cleanE st) ∅ 1 (a₂ - t₂) := by rw [Cost2, hE1]; exact ha₂
  have g3 : Cost2 (cleanE st) ∅ 1 (a₃ - t₃) := by rw [Cost2, hE1]; exact ha₃
  have hdiff := ((hleft.plus hright).plus hthird).minus hsymE ((g1.plus g2).plus g3)
  have hx₁_eq : x₁ + x₂ + x₃ - (a₁ + a₂ + a₃) = 0 := sub_eq_zero.mpr hsum
  have hid : (x₁ - (p₁.1 + p₁.2)) + (x₂ - (p₂.1 + p₂.2)) + (x₃ - (p₃.1 + p₃.2)) -
      ((a₁ - t₁) + (a₂ - t₂) + (a₃ - t₃)) =
      t₁ + t₂ + t₃ -
        (p₁.1 ::ₘ p₁.2 ::ₘ p₂.1 ::ₘ p₂.2 ::ₘ p₃.1 ::ₘ p₃.2 ::ₘ 0).sum := by
    calc _ = (x₁ + x₂ + x₃ - (a₁ + a₂ + a₃)) +
          (t₁ + t₂ + t₃ - (p₁.1 ::ₘ p₁.2 ::ₘ p₂.1 ::ₘ
            p₂.2 ::ₘ p₃.1 ::ₘ p₃.2 ::ₘ 0).sum) := by
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]; abel
      _ = _ := by rw [hx₁_eq, zero_add]
  rwa [hid] at hdiff

/-- For every `b ∈ ex.B₄`, letting `G₁ := occupiedGraph A (cleanE st) st.Y'` and `I_b :=
(st.Y'.erase b).filter fun u => ¬ ∃ hu hb, G₁.Adj ⟨b, hb⟩ ⟨u, hu⟩`,
  the directed edge count
inside `I_b` is at most `2 * M_exc * I_b.card`, where `M_exc = (2 * (7 * d_ss ^ 7) + 1) ^ 6`
(provided `M_exc < tau_weak`). -/
theorem edges_among_nonneighbours_le {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) (ex : StabilizedExits st)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    (htau : (2 * (7 * d_ss ^ 7) + 1) ^ 6 < tau_weak)
    {b : G} (hbB4 : b ∈ ex.B₄) :
    let M_exc := (2 * (7 * d_ss ^ 7) + 1) ^ 6
    let I_b := (st.Y'.erase b).filter fun u => ¬ (pairFibre st b u).Nonempty
    ((I_b ×ˢ I_b).filter fun p => p.1 ≠ p.2 ∧ (pairFibre st p.1 p.2).Nonempty).card ≤
      2 * M_exc * I_b.card := by
  classical
  intro M_exc I_b
  let errors := cleanE st
  have h0E : (0 : G) ∈ errors := zero_mem_twoPoolBall st.D₀ st.S₁ st.R₀ st.R₁
  have hsymE : ∀ x ∈ errors, -x ∈ errors := fun _ hx => neg_mem_twoPoolBall hx
  have hm := r_chain_mono 6
  have hsub13 : st.suite.P₁ ⊆ st.suite.P₃ := st.suite.hsub12.trans st.suite.hsub23
  rw [ex.hB4_def] at hbB4
  obtain ⟨hbY', hB4⟩ := mem_filter.mp hbB4
  have hY'_subV : st.Y' ⊆ st.V := by
    rw [st.hY'_eq, st.hY_eq]; exact sdiff_subset.trans sdiff_subset
  have hbV : b ∈ st.V := hY'_subV hbY'
  have hb0 : b ≠ 0 := (not_cost2_zero_Y' st hd hP_den hbY').1
  have hIb_subY' : I_b ⊆ st.Y' := (filter_subset _ _).trans (erase_subset b st.Y')
  have h3b_5V : (3 : ℕ) • b ∈ (5 : ℕ) • st.V := by
    simpa [show (3 : ℕ) • b = b + b + b by rw [succ_nsmul, two_nsmul]] using
      mem_five_V hbV hbV hbV st.h0V st.h0V
  obtain ⟨X₃, hX₃c, hX₃u⟩ := st.suite.hM3 ((3 : ℕ) • b) h3b_5V 4 (by decide)
  rw [← r3_eq] at hX₃u
  let Bad₁ := I_b.filter fun u => ∃ x ∈ X₃, Cost2 errors st.suite.P₃ (r3 6) (u - x)
  have hBad₁_le : Bad₁.card ≤ M_exc :=
    (catch_Y'_card_le st hd hP_den I_b X₃ hIb_subY').trans
      (hX₃c.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  -- For each `u ∈ I_b \ Bad₁`, extract Level-2 exceptional set `X₂(u)`.
  have hX₂_ex (u : G) : ∃ X₂ : Finset G, u ∈ I_b →
      X₂.card ≤ M_exc ∧
      ∀ y ∈ st.V, ∀ s : Multiset G, s.card = 5 → (∀ a ∈ s, a ∈ st.V) →
        Cost2 errors st.suite.P₁ (r1In 6) (((3 : ℕ) • b + u) + y - s.sum) →
        (∃ x ∈ X₂, Cost2 errors st.suite.P₂ (r2 6) (y - x)) ∨
        (∃ a ∈ s, Cost2 errors st.suite.P₂ (r2 6) (y - a)) ∨
        (∃ w ≤ s, w.card + 2 ≤ 5 ∧
          Cost2 errors st.suite.P₂ (r2 6) (((3 : ℕ) • b + u) - w.sum)) := by
    by_cases hu : u ∈ I_b
    · have h5V : (3 : ℕ) • b + u ∈ (5 : ℕ) • st.V := by
        simpa [show (3 : ℕ) • b = b + b + b by rw [succ_nsmul, two_nsmul]] using
          mem_five_V hbV hbV hbV (hY'_subV (hIb_subY' hu)) st.h0V
      obtain ⟨X₂, hX₂c, hX₂u⟩ := st.suite.hM2 ((3 : ℕ) • b + u) h5V 5 (by decide)
      rw [← r2_eq] at hX₂u
      exact ⟨X₂, fun _ => ⟨hX₂c.trans (Nat.pow_le_pow_right (by omega) (by decide)),
        hX₂u⟩⟩
    · exact ⟨∅, fun h => (hu h).elim⟩
  choose X₂ hX₂ using hX₂_ex
  let Bad₂ (u : G) := I_b.filter fun w => ∃ x ∈ X₂ u,
    Cost2 errors st.suite.P₃ (r3 6) (w - x)
  have hBad₂_le (u : G) (hu : u ∈ I_b) : (Bad₂ u).card ≤ M_exc :=
    (catch_Y'_card_le st hd hP_den I_b (X₂ u) hIb_subY').trans (hX₂ u hu).1
  -- Show every directed edge `(u, w)` in `I_b` has EITHER `u ∈ Bad₁` OR `w ∈ Bad₂ u`.
  let DirE := (I_b ×ˢ I_b).filter fun p => p.1 ≠ p.2 ∧ (pairFibre st p.1 p.2).Nonempty
  have hsub_bad : DirE ⊆ Bad₁ ×ˢ I_b ∪ I_b.biUnion fun u =>
    (Bad₂ u).image fun w => (u, w) := by
    intro p hp
    obtain ⟨hpI, hne_uw, hne_pair⟩ := mem_filter.mp hp
    obtain ⟨huI, hwI⟩ := mem_product.mp hpI
    by_cases huB : p.1 ∈ Bad₁
    · exact mem_union_left _ (mem_product.mpr ⟨huB, hwI⟩)
    by_cases hwB : p.2 ∈ Bad₂ p.1
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p.1, huI, mem_image.mpr ⟨p.2, hwB, rfl⟩⟩)
    -- Contradiction via `triple_peel_from_B4` + `six_pair_extract`.
    exfalso
    have huY' : p.1 ∈ st.Y' := hIb_subY' huI
    have hwY' : p.2 ∈ st.Y' := hIb_subY' hwI
    have h5V : (3 : ℕ) • b + p.1 + p.2 ∈ (5 : ℕ) • st.V := by
      simpa [show (3 : ℕ) • b = b + b + b by rw [succ_nsmul, two_nsmul]] using
        mem_five_V hbV hbV hbV (hY'_subV huY') (hY'_subV hwY')
    obtain ⟨X₁, hX₁c, hX₁u⟩ := st.suite.hM1 ((3 : ℕ) • b +
      p.1 + p.2) h5V 6 (by decide)
    rw [← r1_eq] at hX₁u
    let BadZ := (st.partners b).filter fun z => ∃ x ∈ X₁,
      Cost2 errors st.suite.P₃ (r3 6) (ex.vtilde b z - x)
    have hBadZ_le : BadZ.card ≤ M_exc := (catch_Zy_card_le st ex hbY' X₁).trans hX₁c
    have hZ_ge : tau_weak ≤ (st.partners b).card := st.hZy_card b hbY'
    have hex_z : (st.partners b \ BadZ).Nonempty := card_pos.mp (by
      have := card_sdiff_add_card_inter (st.partners b) BadZ
      have hi : (st.partners b ∩ BadZ).card ≤ BadZ.card := card_le_card inter_subset_right
      omega)
    obtain ⟨z, hz_sd⟩ := hex_z
    have hzZ : z ∈ st.partners b := (mem_sdiff.mp hz_sd).1
    have hz_not : z ∉ BadZ := (mem_sdiff.mp hz_sd).2
    have hloop_b : (pairFibre st b b).Nonempty :=
      ex.hB4_loop b (ex.hB4_def.symm ▸ mem_filter.mpr ⟨hbY', hB4⟩)
    obtain ⟨x₁, hx₁A, x₂, hx₂A, x₃, hx₃A, hsum_x, hex⟩ := ex.hexit_gen
      (ex.apair b b) (ex.atilde b z) (ex.apair p.1 p.2)
      (pairFibre st b b) ((ex.Cl z).biUnion fun v => pairFibre st b v) (pairFibre st p.1 p.2)
      (.inr ⟨b, hbY', b, hbY', hloop_b, rfl, rfl⟩)
      (.inl ⟨b, hbY', z, hzZ, rfl, rfl⟩)
      (.inr ⟨p.1, huY', p.2, hwY', hne_pair, rfl, rfl⟩)
    obtain ⟨q₁, hq₁1, hq₁2, he₁⟩ := decode_pair st hx₁A
    obtain ⟨q₂, hq₂1, hq₂2, he₂⟩ := decode_pair st hx₂A
    obtain ⟨q₃, hq₃1, hq₃2, he₃⟩ := decode_pair st hx₃A
    have ha_bb : ex.apair b b - (b + b) ∈ errors := by
      obtain ⟨e, he, heq⟩ := mem_image.mp (mem_inter.mp (ex.hapair_mem b hbY' b hbY' hloop_b)).2
      rw [← heq, add_sub_cancel_left]; exact he
    have ha_uw : ex.apair p.1 p.2 - (p.1 + p.2) ∈ errors := by
      obtain ⟨e, he, heq⟩ :=
        mem_image.mp (mem_inter.mp (ex.hapair_mem p.1 huY' p.2 hwY' hne_pair)).2
      rw [← heq, add_sub_cancel_left]; exact he
    have ha_bz : ex.atilde b z - (b + ex.vtilde b z) ∈ errors := (ex.hatilde_mem b hbY' z hzZ).2
    let s : Multiset G :=
      q₁.1 ::ₘ q₁.2 ::ₘ q₂.1 ::ₘ q₂.2 ::ₘ q₃.1 ::ₘ q₃.2 ::ₘ 0
    have hrel : Cost2 errors ∅ 6 ((3 : ℕ) • b + p.1 + p.2 + ex.vtilde b z - s.sum) := by
      have h := cost2_six_of_triple st hsum_x ha_bb ha_bz ha_uw he₁ he₂ he₃
      rwa [show (b + b) + (b + ex.vtilde b z) + (p.1 + p.2) = (3 : ℕ) • b +
        p.1 + p.2 + ex.vtilde b z by
        rw [show (3 : ℕ) • b = b + b + b by rw [succ_nsmul, two_nsmul]]; abel] at h
    have hvzV : ex.vtilde b z ∈ st.V :=
      ex.hCl_sub z (st.hZy_sub b hbY' hzZ) (ex.hvtilde_mem b hbY' z hzZ)
    obtain ⟨a₁, ha₁V, a₂, ha₂V, a₃, ha₃V, hs_eq, hc₁, hc₂, hc₃⟩ :=
      triple_peel_from_B4 st.suite h0E hsymE st.h0V hb0
        (hY'_subV huY') (hY'_subV hwY') hvzV hB4
        (not_cost2_zero_Y' st hd hP_den huY').2 (not_cost2_zero_Y' st hd hP_den hwY').2
        X₃ hX₃u (X₂ p.1) (hX₂ p.1 huI).2 X₁ hX₁u
        (fun x hx hc => huB (mem_filter.mpr ⟨huI, x, hx, hc⟩))
        (fun x hx hc => hwB (mem_filter.mpr ⟨hwI, x, hx, hc.up h0E st.suite.hsub23 (by omega)⟩))
        (fun x hx hc => hz_not (mem_filter.mpr ⟨hzZ, x, hx, hc.up h0E hsub13 (by omega)⟩))
        (by simp [s])
        (fun a ha => by
          simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq₁1
          · exact hq₁2
          · exact hq₂1
          · exact hq₂2
          · exact hq₃1
          · exact hq₃2)
        hrel
    have ha₁_eq : a₁ = p.1 := eq_of_cost2_Y' st hd hP_den huY' ha₁V hc₁
    have ha₂_eq : a₂ = p.2 := eq_of_cost2_Y' st hd hP_den hwY' ha₂V hc₂
    subst ha₁_eq; subst ha₂_eq
    have ha₃_cl : a₃ ∈ ex.Cl z :=
      ex.hCl_stab z (st.hZy_sub b hbY' hzZ) (ex.vtilde b z)
        (ex.hvtilde_mem b hbY' z hzZ) a₃ ha₃V hc₃
    have hno_bu (q : G × G) (x : G) (hxA : x ∈ A) (hqe : x - (q.1 + q.2) ∈ errors)
        {u : G} (huIb : u ∈ I_b) : bag2 q ≠ b ::ₘ u ::ₘ 0 := fun hbag =>
      (mem_filter.mp huIb).2 ⟨x, mem_pairFibre_of_bag2 st hxA hqe hbag⟩
    have hbag_sum : bag2 q₁ + bag2 q₂ + bag2 q₃ =
      b ::ₘ b ::ₘ b ::ₘ p.1 ::ₘ p.2 ::ₘ a₃ ::ₘ 0 := by
      rw [bag2_add_three]; exact hs_eq
    obtain ⟨σ, hσ⟩ := six_pair_extract hbag_sum
      ⟨hno_bu q₁ x₁ hx₁A he₁ huI, hno_bu q₂ x₂ hx₂A he₂ huI,
        hno_bu q₃ x₃ hx₃A he₃ huI⟩
      ⟨hno_bu q₁ x₁ hx₁A he₁ hwI, hno_bu q₂ x₂ hx₂A he₂ hwI,
        hno_bu q₃ x₃ hx₃A he₃ hwI⟩
    apply not_perm_match_of_exit (x := ![x₁, x₂, x₃])
      (F := ![pairFibre st b b, (ex.Cl z).biUnion fun v => pairFibre st b v,
        pairFibre st p.1 p.2]) hex
    refine ⟨σ, fun i => ?_⟩
    have hi := hσ i
    have hxi : (![x₁, x₂, x₃] : Fin 3 → G) i ∈ A ∧
        (![x₁, x₂, x₃] : Fin 3 → G) i -
          ((![q₁, q₂, q₃] : Fin 3 → G × G) i).1 - ((![q₁, q₂,
            q₃] : Fin 3 → G × G) i).2 ∈ errors := by
      fin_cases i
      · exact ⟨hx₁A, by simpa [sub_sub] using he₁⟩
      · exact ⟨hx₂A, by simpa [sub_sub] using he₂⟩
      · exact ⟨hx₃A, by simpa [sub_sub] using he₃⟩
    have hxe : (![x₁, x₂, x₃] : Fin 3 → G) i -
        (((![q₁, q₂, q₃] : Fin 3 → G × G) i).1 + ((![q₁, q₂,
          q₃] : Fin 3 → G × G) i).2) ∈ errors := by
      simpa [sub_sub] using hxi.2
    rcases hsig : σ i with ⟨k, hk⟩
    rw [hsig] at hi
    match k, hk with
    | 0, _ =>
      have hmem := mem_pairFibre_of_bag2 st hxi.1 hxe hi
      simpa [hsig] using hmem
    | 1, _ =>
      have hmem := mem_pairFibre_of_bag2 st hxi.1 hxe hi
      simpa [hsig] using mem_biUnion.mpr ⟨a₃, ha₃_cl, hmem⟩
    | 2, _ =>
      have hmem := mem_pairFibre_of_bag2 st hxi.1 hxe hi
      simpa [hsig] using hmem
  calc
    DirE.card ≤ (Bad₁ ×ˢ I_b).card + (I_b.biUnion fun u =>
      (Bad₂ u).image fun w => (u, w)).card :=
      (card_le_card hsub_bad).trans (card_union_le _ _)
    _ ≤ Bad₁.card * I_b.card + I_b.card * M_exc := by
      rw [card_product]
      exact Nat.add_le_add_left (card_biUnion_le_card_mul _ _ M_exc fun u hu =>
        card_image_le.trans (hBad₂_le u hu)) _
    _ ≤ M_exc * I_b.card + I_b.card * M_exc :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hBad₁_le) _
    _ = 2 * M_exc * I_b.card := by ring

/-- Every `b₁ ∈ ex.B₄` misses at most `M_exc = (2 * (7 * d_ss ^ 7) + 1) ^ 6` vertices of
`ex.B₄.erase b₁` in the occupied-pair graph `G₁`. -/
theorem missing_pairs_le {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) (ex : StabilizedExits st)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    (htau : (2 * (7 * d_ss ^ 7) + 1) ^ 6 < tau_weak)
    {b₁ : G} (hb₁B4 : b₁ ∈ ex.B₄) :
    ((ex.B₄.erase b₁).filter fun b₂ => ¬ (pairFibre st b₁ b₂).Nonempty).card ≤
      (2 * (7 * d_ss ^ 7) + 1) ^ 6 := by
  classical
  let errors := cleanE st
  let M_exc := (2 * (7 * d_ss ^ 7) + 1) ^ 6
  have h0E : (0 : G) ∈ errors := zero_mem_twoPoolBall st.D₀ st.S₁ st.R₀ st.R₁
  have hsymE : ∀ x ∈ errors, -x ∈ errors := fun _ hx => neg_mem_twoPoolBall hx
  have hm := r_chain_mono 6
  have hsub13 : st.suite.P₁ ⊆ st.suite.P₃ := st.suite.hsub12.trans st.suite.hsub23
  have hb₁_filt : b₁ ∈ st.Y'.filter fun y =>
    HasNo3Tuple st.V errors st.suite.P₃ (2 * r3 6) y := by
    rwa [← ex.hB4_def]
  obtain ⟨hb₁Y', hB4₁⟩ := mem_filter.mp hb₁_filt
  have hY'_subV : st.Y' ⊆ st.V := by
    rw [st.hY'_eq, st.hY_eq]; exact sdiff_subset.trans sdiff_subset
  have hb₁V : b₁ ∈ st.V := hY'_subV hb₁Y'
  have hb₁0 : b₁ ≠ 0 := (not_cost2_zero_Y' st hd hP_den hb₁Y').1
  have h3b1_5V : (3 : ℕ) • b₁ ∈ (5 : ℕ) • st.V := by
    simpa [show (3 : ℕ) • b₁ = b₁ + b₁ + b₁ by rw [succ_nsmul, two_nsmul]] using
      mem_five_V hb₁V hb₁V hb₁V st.h0V st.h0V
  obtain ⟨X_c2, hXc2_c, hXc2_u⟩ := st.suite.hC2 ((3 : ℕ) • b₁) h3b1_5V 5 (by decide)
  rw [← r2_eq] at hXc2_u
  -- Every `b₂ ∈ ex.B₄.erase b₁` with `¬ (pairFibre st b₁ b₂).Nonempty` must be caught
  -- by `X_c2` via `2 • b₂`.
  let Miss := (ex.B₄.erase b₁).filter fun b₂ => ¬ (pairFibre st b₁ b₂).Nonempty
  have hcaught (b₂ : G) (hb₂M : b₂ ∈ Miss) :
      ∃ x ∈ X_c2, Cost2 errors st.suite.P₂ (r2 6) ((2 : ℕ) • b₂ - x) := by
    by_contra hno
    push Not at hno
    obtain ⟨hb₂_er, hno_pair⟩ := mem_filter.mp hb₂M
    obtain ⟨_, hb₂B4⟩ := mem_erase.mp hb₂_er
    have hb₂_filt : b₂ ∈ st.Y'.filter fun y =>
      HasNo3Tuple st.V errors st.suite.P₃ (2 * r3 6) y := by
      rwa [← ex.hB4_def]
    obtain ⟨hb₂Y', hB4₂⟩ := mem_filter.mp hb₂_filt
    have hb₂V : b₂ ∈ st.V := hY'_subV hb₂Y'
    have hb₂0 : b₂ ≠ 0 := (not_cost2_zero_Y' st hd hP_den hb₂Y').1
    have h5V : (3 : ℕ) • b₁ + (2 : ℕ) • b₂ ∈ (5 : ℕ) • st.V := by
      simpa [show (3 : ℕ) • b₁ = b₁ + b₁ + b₁ by rw [succ_nsmul, two_nsmul],
        two_nsmul, add_assoc] using mem_five_V hb₁V hb₁V hb₁V hb₂V hb₂V
    obtain ⟨X₁, hX₁c, hX₁u⟩ := st.suite.hM1 ((3 : ℕ) • b₁ +
      (2 : ℕ) • b₂) h5V 6 (by decide)
    rw [← r1_eq] at hX₁u
    let BadZ := (st.partners b₁).filter fun z => ∃ x ∈ X₁,
      Cost2 errors st.suite.P₃ (r3 6) (ex.vtilde b₁ z - x)
    have hBadZ_le : BadZ.card ≤ M_exc := (catch_Zy_card_le st ex hb₁Y' X₁).trans hX₁c
    have hZ_ge : tau_weak ≤ (st.partners b₁).card := st.hZy_card b₁ hb₁Y'
    have hex_z : (st.partners b₁ \ BadZ).Nonempty := card_pos.mp (by
      have := card_sdiff_add_card_inter (st.partners b₁) BadZ
      have hi : (st.partners b₁ ∩ BadZ).card ≤ BadZ.card := card_le_card inter_subset_right
      omega)
    obtain ⟨z, hz_sd⟩ := hex_z
    have hzZ : z ∈ st.partners b₁ := (mem_sdiff.mp hz_sd).1
    have hz_not : z ∉ BadZ := (mem_sdiff.mp hz_sd).2
    have hl1 := ex.hB4_loop b₁ hb₁B4
    have hl2 := ex.hB4_loop b₂ hb₂B4
    obtain ⟨x₁, hx₁A, x₂, hx₂A, x₃, hx₃A, hsum_x, hex⟩ := ex.hexit_gen
      (ex.apair b₁ b₁) (ex.atilde b₁ z) (ex.apair b₂ b₂)
      (pairFibre st b₁ b₁)
        ((ex.Cl z).biUnion fun v => pairFibre st b₁ v) (pairFibre st b₂ b₂)
      (.inr ⟨b₁, hb₁Y', b₁, hb₁Y', hl1, rfl, rfl⟩)
      (.inl ⟨b₁, hb₁Y', z, hzZ, rfl, rfl⟩)
      (.inr ⟨b₂, hb₂Y', b₂, hb₂Y', hl2, rfl, rfl⟩)
    obtain ⟨q₁, hq₁1, hq₁2, he₁⟩ := decode_pair st hx₁A
    obtain ⟨q₂, hq₂1, hq₂2, he₂⟩ := decode_pair st hx₂A
    obtain ⟨q₃, hq₃1, hq₃2, he₃⟩ := decode_pair st hx₃A
    have ha1 : ex.apair b₁ b₁ - (b₁ + b₁) ∈ errors := by
      obtain ⟨e, he, heq⟩ :=
        mem_image.mp (mem_inter.mp (ex.hapair_mem b₁ hb₁Y' b₁ hb₁Y' hl1)).2
      rw [← heq, add_sub_cancel_left]; exact he
    have ha2 : ex.apair b₂ b₂ - (b₂ + b₂) ∈ errors := by
      obtain ⟨e, he, heq⟩ :=
        mem_image.mp (mem_inter.mp (ex.hapair_mem b₂ hb₂Y' b₂ hb₂Y' hl2)).2
      rw [← heq, add_sub_cancel_left]; exact he
    have haZ : ex.atilde b₁ z - (b₁ + ex.vtilde b₁ z) ∈ errors :=
      (ex.hatilde_mem b₁ hb₁Y' z hzZ).2
    let s : Multiset G :=
      q₁.1 ::ₘ q₁.2 ::ₘ q₂.1 ::ₘ q₂.2 ::ₘ q₃.1 ::ₘ q₃.2 ::ₘ 0
    have hrel : Cost2 errors ∅ 6 ((3 : ℕ) • b₁ + (2 : ℕ) • b₂ +
      ex.vtilde b₁ z - s.sum) := by
      have h := cost2_six_of_triple st hsum_x ha1 haZ ha2 he₁ he₂ he₃
      rwa [show (b₁ + b₁) + (b₁ + ex.vtilde b₁ z) + (b₂ + b₂) =
          (3 : ℕ) • b₁ + (2 : ℕ) • b₂ + ex.vtilde b₁ z by
        rw [show (3 : ℕ) • b₁ = b₁ + b₁ + b₁ by rw [succ_nsmul,
          two_nsmul], two_nsmul]; abel] at h
    have hvzV : ex.vtilde b₁ z ∈ st.V :=
      ex.hCl_sub z (st.hZy_sub b₁ hb₁Y' hzZ) (ex.hvtilde_mem b₁ hb₁Y' z hzZ)
    obtain ⟨a₃, ha₃V, hs_eq, hc₃⟩ :=
      coeff2_peel_from_B4 st.suite h0E hsymE st.h0V hb₁0 hb₂V hb₂0 hvzV hB4₁ hB4₂
        X_c2 hXc2_u X₁ hX₁u hno
        (fun x hx hc => hz_not (mem_filter.mpr ⟨hzZ, x, hx, hc.up h0E hsub13 (by omega)⟩))
        (by simp [s])
        (fun a ha => by
          simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq₁1
          · exact hq₁2
          · exact hq₂1
          · exact hq₂2
          · exact hq₃1
          · exact hq₃2)
        hrel
    have ha₃_cl : a₃ ∈ ex.Cl z :=
      ex.hCl_stab z (st.hZy_sub b₁ hb₁Y' hzZ) (ex.vtilde b₁ z)
        (ex.hvtilde_mem b₁ hb₁Y' z hzZ) a₃ ha₃V hc₃
    have hno_b12 (q : G × G) (x : G) (hxA : x ∈ A) (hqe : x - (q.1 + q.2) ∈ errors) :
        bag2 q ≠ b₁ ::ₘ b₂ ::ₘ 0 := fun hbag =>
      hno_pair ⟨x, mem_pairFibre_of_bag2 st hxA hqe hbag⟩
    have hbag_sum : bag2 q₁ + bag2 q₂ + bag2 q₃ =
      b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ b₂ ::ₘ a₃ ::ₘ 0 := by
      rw [bag2_add_three]; exact hs_eq
    obtain ⟨σ, hσ⟩ := six_pair_extract hbag_sum
      ⟨hno_b12 q₁ x₁ hx₁A he₁, hno_b12 q₂ x₂ hx₂A he₂,
        hno_b12 q₃ x₃ hx₃A he₃⟩
      ⟨hno_b12 q₁ x₁ hx₁A he₁, hno_b12 q₂ x₂ hx₂A he₂,
        hno_b12 q₃ x₃ hx₃A he₃⟩
    apply not_perm_match_of_exit (x := ![x₁, x₂, x₃])
      (F := ![pairFibre st b₁ b₁, (ex.Cl z).biUnion fun v => pairFibre st b₁ v,
        pairFibre st b₂ b₂]) hex
    refine ⟨σ, fun i => ?_⟩
    have hi := hσ i
    have hxi : (![x₁, x₂, x₃] : Fin 3 → G) i ∈ A ∧
        (![x₁, x₂, x₃] : Fin 3 → G) i -
          (((![q₁, q₂, q₃] : Fin 3 → G × G) i).1 + ((![q₁, q₂,
            q₃] : Fin 3 → G × G) i).2) ∈ errors := by
      fin_cases i
      · exact ⟨hx₁A, he₁⟩
      · exact ⟨hx₂A, he₂⟩
      · exact ⟨hx₃A, he₃⟩
    rcases hsig : σ i with ⟨k, hk⟩
    rw [hsig] at hi
    match k, hk with
    | 0, _ => simpa [hsig] using mem_pairFibre_of_bag2 st hxi.1 hxi.2 hi
    | 1, _ => simpa [hsig] using mem_biUnion.mpr ⟨a₃, ha₃_cl,
      mem_pairFibre_of_bag2 st hxi.1 hxi.2 hi⟩
    | 2, _ => simpa [hsig] using mem_pairFibre_of_bag2 st hxi.1 hxi.2 hi
  -- Each `x ∈ X_c2` catches AT MOST ONE `b₂ ∈ Miss` by denominator-2 isolation in `D_star`.
  have hex_x (b₂ : G) : ∃ x : G, b₂ ∈ Miss → x ∈ X_c2 ∧
    Cost2 errors st.suite.P₂ (r2 6) ((2 : ℕ) • b₂ - x) := by
    by_cases h : b₂ ∈ Miss
    · obtain ⟨x, hx, hc⟩ := hcaught b₂ h; exact ⟨x, fun _ => ⟨hx, hc⟩⟩
    · exact ⟨0, fun hm => (h hm).elim⟩
  choose f hf using hex_x
  have hinj : Set.InjOn f (↑Miss : Set G) := by
    intro u₁ hu₁ u₂ hu₂ he
    rw [mem_coe] at hu₁ hu₂
    by_contra hne
    have hleft := (hf u₁ hu₁).2
    have hright := (hf u₂ hu₂).2
    rw [← he] at hright
    have hdiff : Cost2 errors st.suite.P₃ (2 * r3 6) ((2 : ℕ) • (u₁ - u₂)) := by
      have h := (hleft.minus hsymE hright).up h0E st.suite.hsub23 (by omega : r2 6 +
        r2 6 ≤ 2 * r3 6)
      rwa [show ((2 : ℕ) • u₁ - f u₁) - ((2 : ℕ) • u₂ -
        f u₁) = (2 : ℕ) • (u₁ - u₂) by
        rw [two_nsmul, two_nsmul, two_nsmul]; abel] at h
    -- Clear denominator `2 ≤ 6^d < minFac |G|` into `D_star`.
    have h2le : 2 ≤ 6 ^ d := by
      calc 2 ≤ 6 ^ 1 := by decide
        _ ≤ 6 ^ d := Nat.pow_le_pow_right (by decide) hd
    have hDstar : u₁ - u₂ ∈
        signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * st.R₀)
            (groupFractions st.D₀ (6 ^ d)) +
          signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * (st.R₁ + 1))
            (groupFractions (st.S₁ ∪ st.suite.P₃) (6 ^ d)) := by
      obtain ⟨e, he, p, hp, hsum⟩ := mem_add.mp hdiff
      rw [nsmul_twoPoolBall] at he
      obtain ⟨e₀, he₀, e₁, he₁, rfl⟩ := mem_add.mp he
      have hr3_6 : r3 6 = 171 := hm.2.2.2.2.2.2
      have hL : 2 * r3 6 ≤ max (684 * 42 ^ d) (4 * (V_max + 1) * 171) := by
        have hRadiusPos : 1 ≤ 42 ^ d := Nat.one_le_pow d 42 (by decide)
        exact (by rw [hr3_6]; nlinarith only [hRadiusPos] : 2 * r3 6 ≤
          684 * 42 ^ d).trans (le_max_left _ _)
      have h2m : (2 : ℕ) • (u₁ - u₂) ∈
          signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) * st.R₀) st.D₀ +
            signedBall (max (684 * 42 ^ d) (4 * (V_max + 1) * 171) *
              (st.R₁ + 1)) (st.S₁ ∪ st.suite.P₃) := by
        rw [← hsum, show e₀ + e₁ + p = e₀ + (e₁ + p) by abel]
        refine add_mem_add (signedBall_mono_radius (Nat.mul_le_mul_right
          st.R₀ hL) st.D₀ he₀) ?_
        have he₁' : e₁ ∈ signedBall (2 * r3 6 * st.R₁) (st.S₁ ∪ st.suite.P₃) :=
          signedBall_subset_signedBall subset_union_left he₁
        have hp' : p ∈ signedBall (2 * r3 6) (st.S₁ ∪ st.suite.P₃) :=
          signedBall_subset_signedBall subset_union_right hp
        have hs := signedBall_add_mem he₁' hp'
        rw [show 2 * r3 6 * st.R₁ + 2 * r3 6 = 2 * r3 6 * (st.R₁ + 1) by ring] at hs
        exact signedBall_mono_radius (Nat.mul_le_mul_right (st.R₁ + 1) hL) _ hs
      obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp h2m
      have hj0 : 0 < 2 := by decide
      have hjp : 2 < (Nat.card G).minFac := lt_of_le_of_lt h2le hP_den
      have ha' : invNat G 2 • a ∈ signedBall (max (684 * 42 ^ d) (4 *
        (V_max + 1) * 171) * st.R₀)
          (groupFractions st.D₀ (6 ^ d)) := by
        apply mem_signedBall_groupFractions (j := 2) (by decide) h2le hP_den
        rwa [← mul_nsmul, mul_comm (invNat G 2) 2, mul_nsmul, invNat_smul_cancel hj0 hjp]
      have hb' : invNat G 2 • b ∈ signedBall (max (684 * 42 ^ d) (4 *
        (V_max + 1) * 171) * (st.R₁ + 1))
          (groupFractions (st.S₁ ∪ st.suite.P₃) (6 ^ d)) := by
        apply mem_signedBall_groupFractions (j := 2) (by decide) h2le hP_den
        rwa [← mul_nsmul, mul_comm (invNat G 2) 2, mul_nsmul, invNat_smul_cancel hj0 hjp]
      have hinv : invNat G 2 • a + invNat G 2 • b = u₁ - u₂ := by
        rw [← smul_add, hab, invNat_smul_cancel hj0 hjp]
      exact hinv ▸ add_mem_add ha' hb'
    have hu₁B4 : u₁ ∈ ex.B₄ := (mem_erase.mp (mem_filter.mp hu₁).1).2
    have hu₂B4 : u₂ ∈ ex.B₄ := (mem_erase.mp (mem_filter.mp hu₂).1).2
    rw [ex.hB4_def] at hu₁B4 hu₂B4
    have hu₁Y : u₁ ∈ st.Y := by
      have := (mem_filter.mp hu₁B4).1; rw [st.hY'_eq] at this; exact (mem_sdiff.mp this).1
    have hu₂V : u₂ ∈ st.V := hY'_subV (mem_filter.mp hu₂B4).1
    exact st.hiso u₁ hu₁Y u₂ hu₂V hne hDstar
  calc Miss.card = (Miss.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ X_c2.card := card_le_card (image_subset_iff.mpr fun u hu => (hf u hu).1)
    _ ≤ (2 * (7 * d_ss ^ 7) + 1) ^ 5 := hXc2_c
    _ ≤ M_exc := Nat.pow_le_pow_right (by omega) (by decide)

/-- Among the neighbours of a fixed exceptional letter, every independent triple meets
one of three small exceptional sets. The set at each position may depend on earlier entries. -/
private lemma exception_sets_hit_independent_triples {A : Finset G}
    {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) (ex : StabilizedExits st)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    {b : G} (hbB4 : b ∈ ex.B₄) (S : Finset G)
    (hS_sub : S ⊆ st.Y'.erase b) (hS_adj : ∀ u ∈ S, (pairFibre st b u).Nonempty) :
    let M_exc := (2 * (7 * d_ss ^ 7) + 1) ^ 6
    ∃ E₁ : Finset G, E₁.card ≤ M_exc ∧
      ∃ E₂ : G → Finset G, (∀ x₁ ∈ S, (E₂ x₁).card ≤ M_exc) ∧
      ∃ E₃ : G → G → Finset G, (∀ x₁ ∈ S, ∀ x₂ ∈ S,
        (E₃ x₁ x₂).card ≤ M_exc) ∧
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ x₃ ∈ S,
        x₁ ∉ E₁ → x₂ ∉ E₂ x₁ → x₃ ∉ E₃ x₁ x₂ →
        x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        (pairFibre st x₁ x₂).Nonempty ∨ (pairFibre st x₁ x₃).Nonempty ∨
          (pairFibre st x₂ x₃).Nonempty := by
  classical
  intro M_exc
  let errors := cleanE st
  have h0E : (0 : G) ∈ errors := zero_mem_twoPoolBall st.D₀ st.S₁ st.R₀ st.R₁
  have hsymE : ∀ x ∈ errors, -x ∈ errors := fun _ hx => neg_mem_twoPoolBall hx
  have hm := r_chain_mono 6
  have hsub13 : st.suite.P₁ ⊆ st.suite.P₃ := st.suite.hsub12.trans st.suite.hsub23
  rw [ex.hB4_def] at hbB4
  obtain ⟨hbY', hB4⟩ := mem_filter.mp hbB4
  have hY'_subV : st.Y' ⊆ st.V := by
    rw [st.hY'_eq, st.hY_eq]; exact sdiff_subset.trans sdiff_subset
  have hSY' : S ⊆ st.Y' := hS_sub.trans (erase_subset b st.Y')
  have hbV : b ∈ st.V := hY'_subV hbY'
  have hb0 : b ≠ 0 := (not_cost2_zero_Y' st hd hP_den hbY').1
  have h3b_5V : (3 : ℕ) • b ∈ (5 : ℕ) • st.V := by
    simpa [show (3 : ℕ) • b = b + b + b by rw [succ_nsmul, two_nsmul]] using
      mem_five_V hbV hbV hbV st.h0V st.h0V
  obtain ⟨X₃, hX₃c, hX₃u⟩ := st.suite.hM3 ((3 : ℕ) • b) h3b_5V 4 (by decide)
  rw [← r3_eq] at hX₃u
  let E₁ := S.filter fun u => ∃ x ∈ X₃, Cost2 errors st.suite.P₃ (r3 6) (u - x)
  have hE₁c : E₁.card ≤ M_exc :=
    (catch_Y'_card_le st hd hP_den S X₃ hSY').trans
      (hX₃c.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hX₂_ex (x₁ : G) : ∃ X₂ : Finset G, x₁ ∈ S → X₂.card ≤ M_exc ∧
      ∀ y ∈ st.V, ∀ s : Multiset G, s.card = 5 → (∀ a ∈ s, a ∈ st.V) →
        Cost2 errors st.suite.P₁ (r1In 6) (((3 : ℕ) • b + x₁) + y - s.sum) →
        (∃ x ∈ X₂, Cost2 errors st.suite.P₂ (r2 6) (y - x)) ∨
        (∃ a ∈ s, Cost2 errors st.suite.P₂ (r2 6) (y - a)) ∨
        (∃ w ≤ s, w.card + 2 ≤ 5 ∧
          Cost2 errors st.suite.P₂ (r2 6) (((3 : ℕ) • b + x₁) - w.sum)) := by
    by_cases h : x₁ ∈ S
    · have h5V : (3 : ℕ) • b + x₁ ∈ (5 : ℕ) • st.V := by
        simpa [show (3 : ℕ) • b = b + b + b by rw [succ_nsmul, two_nsmul]] using
          mem_five_V hbV hbV hbV (hY'_subV (hSY' h)) st.h0V
      obtain ⟨X₂, hX₂c, hX₂u⟩ := st.suite.hM2 ((3 : ℕ) • b + x₁) h5V 5 (by decide)
      rw [← r2_eq] at hX₂u
      exact ⟨X₂, fun _ => ⟨hX₂c.trans (Nat.pow_le_pow_right (by omega) (by decide)),
        hX₂u⟩⟩
    · exact ⟨∅, fun hx => (h hx).elim⟩
  choose X₂ hX₂ using hX₂_ex
  let E₂ (x₁ : G) := S.filter fun u => ∃ x ∈ X₂ x₁,
    Cost2 errors st.suite.P₃ (r3 6) (u - x)
  have hX₁_ex (x₁ x₂ : G) : ∃ X₁ : Finset G, x₁ ∈ S →
    x₂ ∈ S → X₁.card ≤ M_exc ∧
      ∀ y ∈ st.V, ∀ s : Multiset G, s.card = 6 → (∀ a ∈ s, a ∈ st.V) →
        Cost2 errors ∅ 6 (((3 : ℕ) • b + x₁ + x₂) + y - s.sum) →
        (∃ x ∈ X₁, Cost2 errors st.suite.P₁ (r1 6) (y - x)) ∨
        (∃ a ∈ s, Cost2 errors st.suite.P₁ (r1 6) (y - a)) ∨
        (∃ w ≤ s, w.card + 2 ≤ 6 ∧
          Cost2 errors st.suite.P₁ (r1 6) (((3 : ℕ) • b + x₁ + x₂) - w.sum)) := by
    by_cases h : x₁ ∈ S ∧ x₂ ∈ S
    · have h5V : (3 : ℕ) • b + x₁ + x₂ ∈ (5 : ℕ) • st.V := by
        simpa [show (3 : ℕ) • b = b + b + b by rw [succ_nsmul, two_nsmul]] using
          mem_five_V hbV hbV hbV (hY'_subV (hSY' h.1)) (hY'_subV (hSY' h.2))
      obtain ⟨X₁, hX₁c, hX₁u⟩ := st.suite.hM1 ((3 : ℕ) • b +
        x₁ + x₂) h5V 6 (by decide)
      rw [← r1_eq] at hX₁u
      exact ⟨X₁, fun _ _ => ⟨hX₁c, hX₁u⟩⟩
    · exact ⟨∅, fun hleft hright => (h ⟨hleft, hright⟩).elim⟩
  choose X₁ hX₁ using hX₁_ex
  let E₃ (x₁ x₂ : G) := S.filter fun u => ∃ x ∈ X₁ x₁ x₂,
    Cost2 errors st.suite.P₃ (r3 6) (u - x)
  refine ⟨E₁, hE₁c, E₂, fun x₁ hx₁ =>
    (catch_Y'_card_le st hd hP_den S (X₂ x₁) hSY').trans (hX₂ x₁ hx₁).1,
    E₃, fun x₁ hx₁ x₂ hx₂ =>
      (catch_Y'_card_le st hd hP_den S (X₁ x₁ x₂) hSY').trans (hX₁ x₁ x₂ hx₁ hx₂).1,
    fun x₁ hx₁ x₂ hx₂ x₃ hx₃ hleft hright hthird _ _ _ => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hno12, hno13, hno23⟩ := hno
  have hx₁Y' := hSY' hx₁; have hx₂Y' := hSY' hx₂; have hx₃Y' := hSY' hx₃
  obtain ⟨z₁, hz₁A, z₂, hz₂A, z₃, hz₃A, hsum_z, hex⟩ := ex.hexit_gen
    (ex.apair b x₁) (ex.apair b x₂) (ex.apair b x₃)
    (pairFibre st b x₁) (pairFibre st b x₂) (pairFibre st b x₃)
    (.inr ⟨b, hbY', x₁, hx₁Y', hS_adj x₁ hx₁, rfl, rfl⟩)
    (.inr ⟨b, hbY', x₂, hx₂Y', hS_adj x₂ hx₂, rfl, rfl⟩)
    (.inr ⟨b, hbY', x₃, hx₃Y', hS_adj x₃ hx₃, rfl, rfl⟩)
  obtain ⟨q₁, hq₁1, hq₁2, he₁⟩ := decode_pair st hz₁A
  obtain ⟨q₂, hq₂1, hq₂2, he₂⟩ := decode_pair st hz₂A
  obtain ⟨q₃, hq₃1, hq₃2, he₃⟩ := decode_pair st hz₃A
  have ha_of {u : G} (hu : u ∈ S) : ex.apair b u - (b + u) ∈ errors := by
    obtain ⟨e, he, heq⟩ :=
      mem_image.mp (mem_inter.mp (ex.hapair_mem b hbY' u (hSY' hu) (hS_adj u hu))).2
    rw [← heq, add_sub_cancel_left]; exact he
  let s : Multiset G :=
    q₁.1 ::ₘ q₁.2 ::ₘ q₂.1 ::ₘ q₂.2 ::ₘ q₃.1 ::ₘ q₃.2 ::ₘ 0
  have hrel : Cost2 errors ∅ 6 ((3 : ℕ) • b + x₁ + x₂ + x₃ - s.sum) := by
    have h := cost2_six_of_triple st hsum_z (ha_of hx₁) (ha_of hx₂)
      (ha_of hx₃) he₁ he₂ he₃
    rwa [show (b + x₁) + (b + x₂) + (b + x₃) = (3 : ℕ) • b + x₁ + x₂ + x₃ by
      rw [show (3 : ℕ) • b = b + b + b by rw [succ_nsmul, two_nsmul]]; abel] at h
  obtain ⟨a₁, ha₁V, a₂, ha₂V, a₃, ha₃V, hs_eq, hc₁, hc₂, hc₃⟩ :=
    triple_peel_from_B4 st.suite h0E hsymE st.h0V hb0
      (hY'_subV hx₁Y') (hY'_subV hx₂Y') (hY'_subV hx₃Y') hB4
      (not_cost2_zero_Y' st hd hP_den hx₁Y').2 (not_cost2_zero_Y' st hd hP_den hx₂Y').2
      X₃ hX₃u (X₂ x₁) (hX₂ x₁ hx₁).2 (X₁ x₁ x₂) (hX₁ x₁ x₂ hx₁ hx₂).2
      (fun x hx hc => hleft (mem_filter.mpr ⟨hx₁, x, hx, hc⟩))
      (fun x hx hc => hright (mem_filter.mpr ⟨hx₂, x, hx,
        hc.up h0E st.suite.hsub23 (by omega)⟩))
      (fun x hx hc => hthird (mem_filter.mpr ⟨hx₃, x, hx, hc.up h0E hsub13 (by omega)⟩))
      (by simp [s])
      (fun a ha => by
        simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq₁1
        · exact hq₁2
        · exact hq₂1
        · exact hq₂2
        · exact hq₃1
        · exact hq₃2)
      hrel
  have ha₁_eq : a₁ = x₁ := eq_of_cost2_Y' st hd hP_den hx₁Y' ha₁V hc₁
  have ha₂_eq : a₂ = x₂ := eq_of_cost2_Y' st hd hP_den hx₂Y' ha₂V hc₂
  have ha₃_eq : a₃ = x₃ := eq_of_cost2_Y' st hd hP_den hx₃Y' ha₃V hc₃
  rw [ha₁_eq, ha₂_eq, ha₃_eq] at hs_eq
  have hno_pr (q : G × G) (z : G) (hzA : z ∈ A) (hqe : z - (q.1 + q.2) ∈ errors)
      {u v : G} (hno_uv : pairFibre st u v = ∅) : bag2 q ≠ u ::ₘ v ::ₘ 0 := fun hbag =>
    notMem_empty z (hno_uv ▸ mem_pairFibre_of_bag2 st hzA hqe hbag)
  have hbag_sum : bag2 q₁ + bag2 q₂ + bag2 q₃ =
    b ::ₘ b ::ₘ b ::ₘ x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ 0 := by
    rw [bag2_add_three]; exact hs_eq
  obtain ⟨σ, hσ⟩ := six_pair_indep_triple hbag_sum
    ⟨hno_pr q₁ z₁ hz₁A he₁ hno12, hno_pr q₂ z₂ hz₂A he₂ hno12,
      hno_pr q₃ z₃ hz₃A he₃ hno12⟩
    ⟨hno_pr q₁ z₁ hz₁A he₁ hno13, hno_pr q₂ z₂ hz₂A he₂ hno13,
      hno_pr q₃ z₃ hz₃A he₃ hno13⟩
    ⟨hno_pr q₁ z₁ hz₁A he₁ hno23, hno_pr q₂ z₂ hz₂A he₂ hno23,
      hno_pr q₃ z₃ hz₃A he₃ hno23⟩
  apply not_perm_match_of_exit (x := ![z₁, z₂, z₃])
    (F := ![pairFibre st b x₁, pairFibre st b x₂, pairFibre st b x₃]) hex
  refine ⟨σ, fun i => ?_⟩
  have hi := hσ i
  have hzi : (![z₁, z₂, z₃] : Fin 3 → G) i ∈ A ∧
      (![z₁, z₂, z₃] : Fin 3 → G) i -
        (((![q₁, q₂, q₃] : Fin 3 → G × G) i).1 + ((![q₁, q₂,
          q₃] : Fin 3 → G × G) i).2) ∈ errors := by
    fin_cases i
    · exact ⟨hz₁A, he₁⟩
    · exact ⟨hz₂A, he₂⟩
    · exact ⟨hz₃A, he₃⟩
  rcases hsig : σ i with ⟨k, hk⟩
  rw [hsig] at hi
  match k, hk with
  | 0, _ => simpa [hsig] using mem_pairFibre_of_bag2 st hzi.1 hzi.2 hi
  | 1, _ => simpa [hsig] using mem_pairFibre_of_bag2 st hzi.1 hzi.2 hi
  | 2, _ => simpa [hsig] using mem_pairFibre_of_bag2 st hzi.1 hzi.2 hi

/-- Once `2 * M_exc + 1 < ex.B₄.card` and `M_exc < tau_weak`, every `b₁ ∈
  ex.B₄` misses at most
`34 * M_exc + 6` vertices of `st.Y'.erase b₁`! -/
theorem nonneighbours_le {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) (ex : StabilizedExits st)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    (htau : (2 * (7 * d_ss ^ 7) + 1) ^ 6 < tau_weak)
    (hB4_big : 2 * (2 * (7 * d_ss ^ 7) + 1) ^ 6 + 1 < ex.B₄.card)
    {b₁ : G} (hb₁B4 : b₁ ∈ ex.B₄) :
    let M_exc := (2 * (7 * d_ss ^ 7) + 1) ^ 6
    ((st.Y'.erase b₁).filter fun u => ¬ (pairFibre st b₁ u).Nonempty).card ≤
      34 * M_exc + 6 := by
  classical
  intro M_exc
  let errors := cleanE st
  have h0E : (0 : G) ∈ errors := zero_mem_twoPoolBall st.D₀ st.S₁ st.R₀ st.R₁
  have hsymE : ∀ x ∈ errors, -x ∈ errors := fun _ hx => neg_mem_twoPoolBall hx
  have hm := r_chain_mono 6
  have hsub13 : st.suite.P₁ ⊆ st.suite.P₃ := st.suite.hsub12.trans st.suite.hsub23
  have hb₁_filt : b₁ ∈ st.Y'.filter fun y =>
    HasNo3Tuple st.V errors st.suite.P₃ (2 * r3 6) y := by
    rwa [← ex.hB4_def]
  obtain ⟨hb₁Y', hB4₁⟩ := mem_filter.mp hb₁_filt
  have hY'_subV : st.Y' ⊆ st.V := by
    rw [st.hY'_eq, st.hY_eq]; exact sdiff_subset.trans sdiff_subset
  have hb₁V : b₁ ∈ st.V := hY'_subV hb₁Y'
  have hb₁0 : b₁ ≠ 0 := (not_cost2_zero_Y' st hd hP_den hb₁Y').1
  let I := (st.Y'.erase b₁).filter fun u => ¬ (pairFibre st b₁ u).Nonempty
  by_contra hbig
  push Not at hbig
  have hI_big : 34 * M_exc + 6 < I.card := by
    simpa [I, Finset.not_nonempty_iff_eq_empty] using hbig
  -- pick ONE `b₂ ∈ ex.B₄.erase b₁` adjacent to `b₁` avoiding Level-3 exception set
  -- `X₃`.
  have h3b1_5V : (3 : ℕ) • b₁ ∈ (5 : ℕ) • st.V := by
    simpa [show (3 : ℕ) • b₁ = b₁ + b₁ + b₁ by rw [succ_nsmul, two_nsmul]] using
      mem_five_V hb₁V hb₁V hb₁V st.h0V st.h0V
  obtain ⟨X₃, hX₃c, hX₃u⟩ := st.suite.hM3 ((3 : ℕ) • b₁) h3b1_5V 4 (by decide)
  rw [← r3_eq] at hX₃u
  let B_adj := (ex.B₄.erase b₁).filter fun b₂ => (pairFibre st b₁ b₂).Nonempty
  have hBadj_card : ex.B₄.card - 1 ≤ B_adj.card + M_exc := by
    have hmiss := missing_pairs_le st ex hd hP_den htau hb₁B4
    have hpart := card_filter_add_card_filter_not (s := ex.B₄.erase b₁)
      (p := fun b₂ => (pairFibre st b₁ b₂).Nonempty)
    rw [card_erase_of_mem hb₁B4] at hpart
    dsimp only [B_adj, M_exc] at hpart ⊢; omega
  have hBadj_subY' : B_adj ⊆ st.Y' := by
    intro u hu
    have huB4 : u ∈ ex.B₄ := (mem_erase.mp (mem_filter.mp hu).1).2
    rw [ex.hB4_def] at huB4; exact (mem_filter.mp huB4).1
  let BadB := B_adj.filter fun b₂ => ∃ x ∈ X₃, Cost2 errors st.suite.P₃ (r3 6) (b₂ - x)
  have hBadB_le : BadB.card ≤ M_exc :=
    (catch_Y'_card_le st hd hP_den B_adj X₃ hBadj_subY').trans
      (hX₃c.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hex_b₂ : (B_adj \ BadB).Nonempty := card_pos.mp (by
    have := card_sdiff_add_card_inter B_adj BadB
    have hi : (B_adj ∩ BadB).card ≤ BadB.card := card_le_card inter_subset_right
    omega)
  obtain ⟨b₂, hb₂_sd⟩ := hex_b₂
  have hb₂_adj_mem : b₂ ∈ B_adj := (mem_sdiff.mp hb₂_sd).1
  have hb₂_notBad : b₂ ∉ BadB := (mem_sdiff.mp hb₂_sd).2
  have hb₂B4 : b₂ ∈ ex.B₄ := (mem_erase.mp (mem_filter.mp hb₂_adj_mem).1).2
  have hb₂_adj : (pairFibre st b₁ b₂).Nonempty := (mem_filter.mp hb₂_adj_mem).2
  have hb₂Y' : b₂ ∈ st.Y' := hBadj_subY' hb₂_adj_mem
  have hb₂V : b₂ ∈ st.V := hY'_subV hb₂Y'
  -- show `b₂` is adjacent to every `y ∈ I` outside a Level-2 exception set `BadI` (`|BadI|
  -- ≤ M_exc`).
  have h5V_b12 : (3 : ℕ) • b₁ + b₂ ∈ (5 : ℕ) • st.V := by
    simpa [show (3 : ℕ) • b₁ = b₁ + b₁ + b₁ by rw [succ_nsmul, two_nsmul]] using
      mem_five_V hb₁V hb₁V hb₁V hb₂V st.h0V
  obtain ⟨X₂, hX₂c, hX₂u⟩ := st.suite.hM2 ((3 : ℕ) • b₁ +
    b₂) h5V_b12 5 (by decide)
  rw [← r2_eq] at hX₂u
  have hI_subY' : I ⊆ st.Y' := (filter_subset _ _).trans (erase_subset b₁ st.Y')
  let BadI := I.filter fun y => ∃ x ∈ X₂, Cost2 errors st.suite.P₃ (r3 6) (y - x)
  have hBadI_le : BadI.card ≤ M_exc :=
    (catch_Y'_card_le st hd hP_den I X₂ hI_subY').trans
      (hX₂c.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  let I' := I \ BadI
  have hI'_adj (y : G) (hy : y ∈ I') : (pairFibre st b₂ y).Nonempty := by
    obtain ⟨hyI, hyNot⟩ := mem_sdiff.mp hy
    have hyY' : y ∈ st.Y' := hI_subY' hyI
    have hyV : y ∈ st.V := hY'_subV hyY'
    have h5V : (3 : ℕ) • b₁ + b₂ + y ∈ (5 : ℕ) • st.V := by
      simpa [show (3 : ℕ) • b₁ = b₁ + b₁ + b₁ by rw [succ_nsmul, two_nsmul]] using
        mem_five_V hb₁V hb₁V hb₁V hb₂V hyV
    obtain ⟨X₁, hX₁c, hX₁u⟩ := st.suite.hM1 ((3 : ℕ) • b₁ +
      b₂ + y) h5V 6 (by decide)
    rw [← r1_eq] at hX₁u
    let BadW := (st.partners y).filter fun w => ∃ x ∈ X₁,
      Cost2 errors st.suite.P₃ (r3 6) (ex.vtilde y w - x)
    have hBadW_le : BadW.card ≤ M_exc := (catch_Zy_card_le st ex hyY' X₁).trans hX₁c
    have hZ_ge : tau_weak ≤ (st.partners y).card := st.hZy_card y hyY'
    have hex_w : (st.partners y \ BadW).Nonempty := card_pos.mp (by
      have := card_sdiff_add_card_inter (st.partners y) BadW
      have hi : (st.partners y ∩ BadW).card ≤ BadW.card := card_le_card inter_subset_right
      omega)
    obtain ⟨w, hw_sd⟩ := hex_w
    have hwZ : w ∈ st.partners y := (mem_sdiff.mp hw_sd).1
    have hwNot : w ∉ BadW := (mem_sdiff.mp hw_sd).2
    have hl1 := ex.hB4_loop b₁ hb₁B4
    obtain ⟨x₁, hx₁A, x₂, hx₂A, x₃, hx₃A, hsum_x, hex⟩ := ex.hexit_gen
      (ex.apair b₁ b₁) (ex.apair b₁ b₂) (ex.atilde y w)
      (pairFibre st b₁ b₁) (pairFibre st b₁ b₂)
        ((ex.Cl w).biUnion fun v => pairFibre st y v)
      (.inr ⟨b₁, hb₁Y', b₁, hb₁Y', hl1, rfl, rfl⟩)
      (.inr ⟨b₁, hb₁Y', b₂, hb₂Y', hb₂_adj, rfl, rfl⟩)
      (.inl ⟨y, hyY', w, hwZ, rfl, rfl⟩)
    obtain ⟨q₁, hq₁1, hq₁2, he₁⟩ := decode_pair st hx₁A
    obtain ⟨q₂, hq₂1, hq₂2, he₂⟩ := decode_pair st hx₂A
    obtain ⟨q₃, hq₃1, hq₃2, he₃⟩ := decode_pair st hx₃A
    have ha1 : ex.apair b₁ b₁ - (b₁ + b₁) ∈ errors := by
      obtain ⟨e, he, heq⟩ :=
        mem_image.mp (mem_inter.mp (ex.hapair_mem b₁ hb₁Y' b₁ hb₁Y' hl1)).2
      rw [← heq, add_sub_cancel_left]; exact he
    have ha2 : ex.apair b₁ b₂ - (b₁ + b₂) ∈ errors := by
      obtain ⟨e, he, heq⟩ :=
        mem_image.mp (mem_inter.mp (ex.hapair_mem b₁ hb₁Y' b₂ hb₂Y' hb₂_adj)).2
      rw [← heq, add_sub_cancel_left]; exact he
    have haW : ex.atilde y w - (y + ex.vtilde y w) ∈ errors := (ex.hatilde_mem y hyY' w hwZ).2
    let s : Multiset G :=
      q₁.1 ::ₘ q₁.2 ::ₘ q₂.1 ::ₘ q₂.2 ::ₘ q₃.1 ::ₘ q₃.2 ::ₘ 0
    have hrel : Cost2 errors ∅ 6 ((3 : ℕ) • b₁ + b₂ + y + ex.vtilde y w - s.sum) := by
      have h := cost2_six_of_triple st hsum_x ha1 ha2 haW he₁ he₂ he₃
      rwa [show (b₁ + b₁) + (b₁ + b₂) + (y + ex.vtilde y w) =
          (3 : ℕ) • b₁ + b₂ + y + ex.vtilde y w by
        rw [show (3 : ℕ) • b₁ = b₁ + b₁ + b₁ by rw [succ_nsmul, two_nsmul]]; abel] at h
    have hvwV : ex.vtilde y w ∈ st.V :=
      ex.hCl_sub w (st.hZy_sub y hyY' hwZ) (ex.hvtilde_mem y hyY' w hwZ)
    obtain ⟨a₁, ha₁V, a₂, ha₂V, a₃, ha₃V, hs_eq, hc₁, hc₂, hc₃⟩ :=
      triple_peel_from_B4 st.suite h0E hsymE st.h0V hb₁0 hb₂V hyV hvwV hB4₁
        (not_cost2_zero_Y' st hd hP_den hb₂Y').2 (not_cost2_zero_Y' st hd hP_den hyY').2
        X₃ hX₃u X₂ hX₂u X₁ hX₁u
        (fun x hx hc => hb₂_notBad (mem_filter.mpr ⟨hb₂_adj_mem, x, hx, hc⟩))
        (fun x hx hc => hyNot (mem_filter.mpr ⟨hyI, x, hx,
          hc.up h0E st.suite.hsub23 (by omega)⟩))
        (fun x hx hc => hwNot (mem_filter.mpr ⟨hwZ, x, hx, hc.up h0E hsub13 (by omega)⟩))
        (by simp [s])
        (fun a ha => by
          simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq₁1
          · exact hq₁2
          · exact hq₂1
          · exact hq₂2
          · exact hq₃1
          · exact hq₃2)
        hrel
    have ha₁_eq : a₁ = b₂ := eq_of_cost2_Y' st hd hP_den hb₂Y' ha₁V hc₁
    have ha₂_eq : a₂ = y := eq_of_cost2_Y' st hd hP_den hyY' ha₂V hc₂
    rw [ha₁_eq, ha₂_eq] at hs_eq
    have ha₃_cl : a₃ ∈ ex.Cl w :=
      ex.hCl_stab w (st.hZy_sub y hyY' hwZ) (ex.vtilde y w)
        (ex.hvtilde_mem y hyY' w hwZ) a₃ ha₃V hc₃
    have hno_b1y (q : G × G) (x : G) (hxA : x ∈ A) (hqe : x - (q.1 + q.2) ∈ errors) :
        bag2 q ≠ b₁ ::ₘ y ::ₘ 0 := fun hbag =>
      (mem_filter.mp hyI).2 ⟨x, mem_pairFibre_of_bag2 st hxA hqe hbag⟩
    have hbag_sum : bag2 q₁ + bag2 q₂ + bag2 q₃ =
      b₁ ::ₘ b₁ ::ₘ b₁ ::ₘ b₂ ::ₘ y ::ₘ a₃ ::ₘ 0 := by
      rw [bag2_add_three]; exact hs_eq
    rcases six_pair_force_adj hbag_sum
        ⟨hno_b1y q₁ x₁ hx₁A he₁, hno_b1y q₂ x₂ hx₂A he₂,
          hno_b1y q₃ x₃ hx₃A he₃⟩ with
      (hleft | hdegI_right | hle_third) | ⟨σ, hσ⟩
    · exact ⟨x₁, pairFibre_comm st y b₂ ▸ mem_pairFibre_of_bag2 st hx₁A he₁ hleft⟩
    · exact ⟨x₂, pairFibre_comm st y b₂ ▸
        mem_pairFibre_of_bag2 st hx₂A he₂ hdegI_right⟩
    · exact ⟨x₃, pairFibre_comm st y b₂ ▸
        mem_pairFibre_of_bag2 st hx₃A he₃ hle_third⟩
    · exfalso
      apply not_perm_match_of_exit (x := ![x₁, x₂, x₃])
        (F := ![pairFibre st b₁ b₁, pairFibre st b₁ b₂, (ex.Cl w).biUnion fun v =>
          pairFibre st y v]) hex
      refine ⟨σ, fun i => ?_⟩
      have hi := hσ i
      have hxi : (![x₁, x₂, x₃] : Fin 3 → G) i ∈ A ∧
          (![x₁, x₂, x₃] : Fin 3 → G) i -
            (((![q₁, q₂, q₃] : Fin 3 → G × G) i).1 + ((![q₁,
              q₂, q₃] : Fin 3 → G × G) i).2) ∈ errors := by
        fin_cases i
        · exact ⟨hx₁A, he₁⟩
        · exact ⟨hx₂A, he₂⟩
        · exact ⟨hx₃A, he₃⟩
      rcases hsig : σ i with ⟨k, hk⟩
      rw [hsig] at hi
      match k, hk with
      | 0, _ => simpa [hsig] using mem_pairFibre_of_bag2 st hxi.1 hxi.2 hi
      | 1, _ => simpa [hsig] using mem_pairFibre_of_bag2 st hxi.1 hxi.2 hi
      | 2, _ => simpa [hsig] using mem_biUnion.mpr ⟨a₃, ha₃_cl,
        mem_pairFibre_of_bag2 st hxi.1 hxi.2 hi⟩
  -- find a generic independent triple `{y₁, y₂, y₃} ⊆ I'` contradicting
  -- `exception_sets_hit_independent_triples`.
  have hI'_sub_er : I' ⊆ st.Y'.erase b₂ := fun y hy => by
    have hyI : y ∈ I := (mem_sdiff.mp hy).1
    refine mem_erase.mpr ⟨fun he => ?_, hI_subY' hyI⟩
    exact (mem_filter.mp hyI).2 (he ▸ hb₂_adj)
  obtain ⟨E₁, hE₁c, E₂, hE₂c, E₃, hE₃c, hforb⟩ :=
    exception_sets_hit_independent_triples st ex hd hP_den hb₂B4 I' hI'_sub_er hI'_adj
  -- Claim 1 bounds directed edges inside `I' ⊆ I` by `2 * M_exc * I.card`.
  let degI' (y : G) : Finset G := I'.filter fun u => u ≠ y ∧ (pairFibre st y u).Nonempty
  have hdeg_sum : ∑ y ∈ I', (degI' y).card ≤ 2 * M_exc * I.card := by
    let DirI' := (I' ×ˢ I').filter fun p => p.1 ≠ p.2 ∧ (pairFibre st p.1 p.2).Nonempty
    have hfib : ∑ y ∈ I', (degI' y).card = DirI'.card := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := I')
        (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)]
      refine sum_congr rfl fun y hy => ?_
      have hmap : (degI' y).image (fun u => (y, u)) = DirI'.filter fun p => p.1 = y := by
        ext ⟨a, c⟩
        simp only [degI', DirI', mem_image, mem_filter, mem_product]
        constructor
        · rintro ⟨u, ⟨huI', huy, hne⟩, he⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          exact ⟨⟨⟨hy, huI'⟩, huy.symm, hne⟩, rfl⟩
        · rintro ⟨⟨⟨_, hcI'⟩, hac, hne⟩, rfl⟩
          exact ⟨c, ⟨hcI', hac.symm, hne⟩, rfl⟩
      rw [← hmap, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    rw [hfib]
    exact (card_le_card (filter_subset_filter _
      (product_subset_product sdiff_subset sdiff_subset))).trans
      (edges_among_nonneighbours_le st ex hd hP_den htau hb₁B4)
  -- Markov: `I'' := {y ∈ I' : (degI' y).card ≤ 8 * M_exc}` has `I''.card > 17 * M_exc + 2`.
  let I'' := I'.filter fun y => (degI' y).card ≤ 8 * M_exc
  have hI''_big : 17 * M_exc + 2 < I''.card := by
    have hM_pos : 0 < M_exc := pow_pos (by omega) 6
    have hbad_deg : (I' \ I'').card * (8 * M_exc) ≤ 2 * M_exc * I.card := by
      calc (I' \ I'').card * (8 * M_exc)
          = ∑ _y ∈ I' \ I'', (8 * M_exc) := by simp
        _ ≤ ∑ y ∈ I' \ I'', (degI' y).card := sum_le_sum fun y hy => by
            have hyI' := (mem_sdiff.mp hy).1
            have hyNot := (mem_sdiff.mp hy).2
            have : ¬ (degI' y).card ≤ 8 * M_exc := fun h => hyNot (mem_filter.mpr ⟨hyI', h⟩)
            omega
        _ ≤ ∑ y ∈ I', (degI' y).card := sum_le_sum_of_subset sdiff_subset
        _ ≤ 2 * M_exc * I.card := hdeg_sum
    have hbad_le : 4 * (I' \ I'').card ≤ I.card := by
      have : (I' \ I'').card * (4 * (2 * M_exc)) ≤ I.card * (2 * M_exc) := by
        linarith only [hbad_deg]
      have h2m : 0 < 2 * M_exc := by omega
      have hle := Nat.le_of_mul_le_mul_right (by linarith only [this] :
        4 * (I' \ I'').card * (2 * M_exc) ≤ I.card * (2 * M_exc)) h2m
      exact hle
    have hI'_card : I.card ≤ I'.card + M_exc := by
      have := card_sdiff_add_card_inter I BadI
      have hi : (I ∩ BadI).card ≤ BadI.card := card_le_card inter_subset_right
      dsimp only [I']; omega
    have hI''_sd : (I' \ I'').card + I''.card = I'.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  -- Greedily pick `y₁, y₂, y₃ ∈ I''` pairwise distinct, pairwise non-adjacent, avoiding
  -- `E₁, E₂, E₃`.
  have hex_y₁ : (I'' \ E₁).Nonempty := card_pos.mp (by
    have := card_sdiff_add_card_inter I'' E₁
    have hi : (I'' ∩ E₁).card ≤ E₁.card := card_le_card inter_subset_right
    have hE₁c' : E₁.card ≤ M_exc := hE₁c
    omega)
  obtain ⟨y₁, hy₁_sd⟩ := hex_y₁
  have hy₁I'' := (mem_sdiff.mp hy₁_sd).1
  have hy₁E₁ := (mem_sdiff.mp hy₁_sd).2
  have hy₁I' : y₁ ∈ I' := (mem_filter.mp hy₁I'').1
  have hdeg1 : (degI' y₁).card ≤ 8 * M_exc := (mem_filter.mp hy₁I'').2
  let Forb₂ := E₂ y₁ ∪ insert y₁ (degI' y₁)
  have hForb₂_le : Forb₂.card ≤ 9 * M_exc + 1 := by
    have hleft := card_union_le (E₂ y₁) (insert y₁ (degI' y₁))
    have hcard' := card_insert_le y₁ (degI' y₁)
    have hcardE₂_le : (E₂ y₁).card ≤ M_exc := hE₂c y₁ hy₁I'
    dsimp only [Forb₂]; omega
  have hex_y₂ : (I'' \ Forb₂).Nonempty := card_pos.mp (by
    have := card_sdiff_add_card_inter I'' Forb₂
    have hi : (I'' ∩ Forb₂).card ≤ Forb₂.card := card_le_card inter_subset_right
    omega)
  obtain ⟨y₂, hy₂_sd⟩ := hex_y₂
  have hy₂I'' := (mem_sdiff.mp hy₂_sd).1
  have hy₂Not := (mem_sdiff.mp hy₂_sd).2
  have hy₂I' : y₂ ∈ I' := (mem_filter.mp hy₂I'').1
  have hdeg2 : (degI' y₂).card ≤ 8 * M_exc := (mem_filter.mp hy₂I'').2
  let Forb₃ := E₃ y₁ y₂ ∪ (insert y₁ (degI' y₁) ∪ insert y₂ (degI' y₂))
  have hForb₃_le : Forb₃.card ≤ 17 * M_exc + 2 := by
    have hleft := card_union_le (E₃ y₁ y₂) (insert y₁ (degI' y₁) ∪
      insert y₂ (degI' y₂))
    have hcard' := card_union_le (insert y₁ (degI' y₁)) (insert y₂ (degI' y₂))
    have hcard'' := card_insert_le y₁ (degI' y₁)
    have hcard := card_insert_le y₂ (degI' y₂)
    have hcardE₃_le : (E₃ y₁ y₂).card ≤ M_exc := hE₃c y₁ hy₁I' y₂ hy₂I'
    dsimp only [Forb₃]; omega
  have hex_y₃ : (I'' \ Forb₃).Nonempty := card_pos.mp (by
    have := card_sdiff_add_card_inter I'' Forb₃
    have hi : (I'' ∩ Forb₃).card ≤ Forb₃.card := card_le_card inter_subset_right
    omega)
  obtain ⟨y₃, hy₃_sd⟩ := hex_y₃
  have hy₃I'' := (mem_sdiff.mp hy₃_sd).1
  have hy₃Not := (mem_sdiff.mp hy₃_sd).2
  have hy₃I' : y₃ ∈ I' := (mem_filter.mp hy₃I'').1
  have hne12 : y₁ ≠ y₂ := fun h => hy₂Not (mem_union_right _ (h ▸ mem_insert_self y₁ _))
  have hne13 : y₁ ≠ y₃ := fun h =>
    hy₃Not (mem_union_right _ (mem_union_left _ (h ▸ mem_insert_self y₁ _)))
  have hne23 : y₂ ≠ y₃ := fun h =>
    hy₃Not (mem_union_right _ (mem_union_right _ (h ▸ mem_insert_self y₂ _)))
  have hnot12 : ¬ (pairFibre st y₁ y₂).Nonempty := fun h =>
    hy₂Not (mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨hy₂I', hne12.symm, h⟩)))
  have hnot13 : ¬ (pairFibre st y₁ y₃).Nonempty := fun h =>
    hy₃Not (mem_union_right _ (mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨hy₃I',
      hne13.symm, h⟩))))
  have hnot23 : ¬ (pairFibre st y₂ y₃).Nonempty := fun h =>
    hy₃Not (mem_union_right _ (mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨hy₃I',
      hne23.symm, h⟩))))
  rcases hforb y₁ hy₁I' y₂ hy₂I' y₃ hy₃I' hy₁E₁
      (fun h => hy₂Not (mem_union_left _ h)) (fun h => hy₃Not (mem_union_left _ h))
      hne12 hne13 hne23 with h | h | h
  · exact hnot12 h
  · exact hnot13 h
  · exact hnot23 h

/-- Irreducible constant `6` for calling `unique_pairs_degree_sum_le` without unfolding `38 •
errors`. -/
private def rDeg6 : ℕ := 6

attribute [irreducible] rDeg6

private lemma rDeg6_eq : rDeg6 = 6 := by unfold rDeg6; rfl

/-- Complete finitary dense weighted radix bound: combining Claim 3, double-counting of
`lossCount`, 2-step greedy split Caro-Wei with hierarchical exceptions `E₁, E₂(x₁), E₃(x₁,
x₂)`, Cauchy-Schwarz, and `unique_pairs_degree_sum_le`. -/
theorem weighted_radix_bound {A : Finset G} {d V_max d_ss tau_pair tau_weak : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) (ex : StabilizedExits st)
    (hd : 0 < d) (hP_den : 6 ^ d < (Nat.card G).minFac)
    (htau : (2 * (7 * d_ss ^ 7) + 1) ^ 6 < tau_weak)
    (hB4_big : 2 * (2 * (7 * d_ss ^ 7) + 1) ^ 6 + 1 < ex.B₄.card)
    {η_deg : ℝ} (hη0 : 0 < η_deg) (hη1 : η_deg < 1) :
    let m : ℕ := 7 * d_ss ^ 7
    let M_exc : ℕ := (2 * m + 1) ^ 6
    let D_miss : ℕ := 34 * M_exc + 7
    ∃ N' : Finset G,
      ex.B₄ ⊆ N' ∧ N' ⊆ st.Y' ∧
      ((st.Y' \ N').card : ℝ) ≤ (D_miss : ℝ) * (1 + 1 / η_deg) ∧
      (D_miss < N'.card →
        let k (x : G) : ℕ := if x ∈ ex.B₄ then 5 else 3
        (∑ x ∈ N', Real.log (k x : ℝ)) ^ 2 ≤
          ((2 * A.card + st.Y'.card * (2 * m + 1) ^ 2 : ℕ) : ℝ) *
            (((ex.B₄.card : ℝ) / ((N'.card : ℝ) - (D_miss : ℝ))) * (Real.log 5) ^ 2 +
             (2 / (1 - η_deg)) * (((N'.card - ex.B₄.card : ℕ) : ℝ) /
               (N'.card : ℝ)) * (Real.log 3) ^ 2 +
             ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (ex.B₄.card :
               ℝ)) * (Real.log 3) ^ 2)) := by
  classical
  intro m M_exc D_miss
  let errors := cleanE st
  have h0E : (0 : G) ∈ errors := zero_mem_twoPoolBall st.D₀ st.S₁ st.R₀ st.R₁
  have hsymE : ∀ x ∈ errors, -x ∈ errors := fun _ hx => neg_mem_twoPoolBall hx
  have hB4_subY' : ex.B₄ ⊆ st.Y' := by rw [ex.hB4_def]; exact filter_subset _ _
  have hB4_ne : ex.B₄.Nonempty := card_pos.mp (by omega)
  obtain ⟨b₁, hb₁B4⟩ := hB4_ne
  -- Define `lossCount` inside `T := st.Y' \ ex.B₄`: vertices missing `> η_deg * |B₄|` of
  -- `B₄` or missing `b₁`.
  let T := st.Y' \ ex.B₄
  let missB (x : G) : Finset G := ex.B₄.filter fun b => ¬ (pairFibre st b x).Nonempty
  let exceptional := T.filter fun x =>
    ¬ (pairFibre st b₁ x).Nonempty ∨ η_deg * (ex.B₄.card : ℝ) < ((missB x).card : ℝ)
  let T' := T \ exceptional
  let N' := ex.B₄ ∪ T'
  have hdisj_BT' : Disjoint ex.B₄ T' :=
    disjoint_sdiff_self_right.mono_right sdiff_subset
  have hN'_subY' : N' ⊆ st.Y' := union_subset hB4_subY' (sdiff_subset.trans sdiff_subset)
  have hY'_sdiff : st.Y' \ N' = exceptional := by
    ext x
    simp only [N', T', T, mem_sdiff, mem_union, not_or]
    constructor
    · rintro ⟨hxY', hxNotB, hxNotT'⟩
      by_contra hnot
      exact hxNotT' ⟨⟨hxY', hxNotB⟩, hnot⟩
    · intro hxBad
      have hxT := (mem_filter.mp hxBad).1
      exact ⟨(mem_sdiff.mp hxT).1, (mem_sdiff.mp hxT).2, fun h => h.2 hxBad⟩
  -- Bound `exceptional.card`: `miss(b₁)` has `≤ 34 M_exc + 6`, and
  -- double-counting bounds `missB
  -- > η_deg |B₄|`.
  have hTbad_card : (exceptional.card : ℝ) ≤ (D_miss : ℝ) * (1 + 1 / η_deg) := by
    let T_b1 := T.filter fun x => ¬ (pairFibre st b₁ x).Nonempty
    let T_deg := T.filter fun x => η_deg * (ex.B₄.card : ℝ) < ((missB x).card : ℝ)
    have hsub : exceptional ⊆ T_b1 ∪ T_deg := fun x hx => by
      obtain ⟨hxT, hleft | hle_right⟩ := mem_filter.mp hx
      · exact mem_union_left _ (mem_filter.mpr ⟨hxT, hleft⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hxT, hle_right⟩)
    have hTb1_le : T_b1.card ≤ D_miss := by
      have hsub1 : T_b1 ⊆ (st.Y'.erase b₁).filter fun u =>
        ¬ (pairFibre st b₁ u).Nonempty := fun x hx => by
        obtain ⟨hxT, hno⟩ := mem_filter.mp hx
        obtain ⟨hxY', hxNotB⟩ := mem_sdiff.mp hxT
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hxNotB (h ▸ hb₁B4), hxY'⟩, hno⟩
      exact (card_le_card hsub1).trans
        ((nonneighbours_le st ex hd hP_den htau hB4_big hb₁B4).trans
          (by dsimp only [D_miss, M_exc, m]; omega))
    have hTdeg_le : (T_deg.card : ℝ) ≤ (D_miss : ℝ) / η_deg := by
      have hsum_nonedge : (∑ x ∈ T_deg, ((missB x).card : ℝ)) ≤
          (ex.B₄.card : ℝ) * (D_miss : ℝ) := by
        have hnat : ∑ x ∈ T_deg, (missB x).card ≤ ex.B₄.card * D_miss := by
          calc
            ∑ x ∈ T_deg, (missB x).card
                = ∑ x ∈ T_deg, ∑ b ∈ ex.B₄,
                  if ¬ (pairFibre st b x).Nonempty then 1 else 0 :=
              sum_congr rfl fun x _ => Finset.card_filter _ _
            _ = ∑ b ∈ ex.B₄, ∑ x ∈ T_deg,
              if ¬ (pairFibre st b x).Nonempty then 1 else 0 :=
              Finset.sum_comm
            _ ≤ ∑ _b ∈ ex.B₄, D_miss := sum_le_sum fun b hbB => by
              rw [← Finset.card_filter]
              have hsubb : (T_deg.filter fun x => ¬ (pairFibre st b x).Nonempty) ⊆
                  (st.Y'.erase b).filter fun u => ¬ (pairFibre st b u).Nonempty := fun x hx => by
                obtain ⟨hxTd, hno⟩ := mem_filter.mp hx
                obtain ⟨hxY', hxNotB⟩ := mem_sdiff.mp (mem_filter.mp hxTd).1
                exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h =>
                  hxNotB (h ▸ hbB), hxY'⟩, hno⟩
              exact (card_le_card hsubb).trans
                ((nonneighbours_le st ex hd hP_den htau hB4_big hbB).trans
                  (by dsimp only [D_miss, M_exc, m]; omega))
            _ = ex.B₄.card * D_miss := by simp
        exact_mod_cast hnat
      have hlb : (T_deg.card : ℝ) * (η_deg * (ex.B₄.card : ℝ)) ≤
          ∑ x ∈ T_deg, ((missB x).card : ℝ) := by
        calc (T_deg.card : ℝ) * (η_deg * (ex.B₄.card : ℝ))
            = ∑ _x ∈ T_deg, (η_deg * (ex.B₄.card : ℝ)) := by simp
          _ ≤ ∑ x ∈ T_deg, ((missB x).card : ℝ) :=
            sum_le_sum fun x hx => le_of_lt (mem_filter.mp hx).2
      have hBpos : (0 : ℝ) < (ex.B₄.card : ℝ) := by
        exact_mod_cast card_pos.mpr ⟨b₁, hb₁B4⟩
      rw [le_div_iff₀ hη0]
      have hleft : (T_deg.card : ℝ) * η_deg * (ex.B₄.card : ℝ) ≤
        (D_miss : ℝ) * (ex.B₄.card : ℝ) := by
        linarith only [hlb, hsum_nonedge]
      exact le_of_mul_le_mul_right hleft hBpos
    have hleft : (exceptional.card : ℝ) ≤ (T_b1.card : ℝ) + (T_deg.card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le T_b1 T_deg)
    have hcardT_le : (T_b1.card : ℝ) ≤ (D_miss : ℝ) := by exact_mod_cast hTb1_le
    have hD_eq : (D_miss : ℝ) * (1 + 1 / η_deg) = (D_miss : ℝ) + (D_miss :
      ℝ) / η_deg := by ring
    linarith only [hleft, hcardT_le, hTdeg_le, hD_eq]
  refine ⟨N', subset_union_left, hN'_subY', by rwa [hY'_sdiff], fun hN'_big => ?_⟩
  intro k
  -- Degree inside `N'` and inside `T'`.
  let degN (x : G) : ℕ := (N'.filter fun u => u ≠ x ∧ (pairFibre st x u).Nonempty).card
  let degT (x : G) : ℕ := (T'.filter fun u => u ≠ x ∧ (pairFibre st x u).Nonempty).card
  -- Lower bound `degN b ≥ N'.card - D_miss` for every `b ∈ ex.B₄`.
  have hdeg_B (b : G) (hb : b ∈ ex.B₄) : N'.card - D_miss ≤ degN b := by
    have hmiss :
        (N'.filter fun u => ¬ (u ≠ b ∧ (pairFibre st b u).Nonempty)).card ≤ D_miss := by
      have hsub : (N'.filter fun u => ¬ (u ≠ b ∧ (pairFibre st b u).Nonempty)) ⊆
          insert b ((st.Y'.erase b).filter fun u => ¬ (pairFibre st b u).Nonempty) := by
        intro u hu
        obtain ⟨huN, hnot⟩ := mem_filter.mp hu
        by_cases hub : u = b
        · rw [hub]; exact mem_insert_self b _
        · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hub,
            hN'_subY' huN⟩, fun h => hnot ⟨hub, h⟩⟩)
      have hleft := (card_le_card hsub).trans (card_insert_le _ _)
      have hle_right := nonneighbours_le st ex hd hP_den htau hB4_big hb
      dsimp only [D_miss, M_exc, m] at hleft hle_right ⊢; omega
    have hpart := card_filter_add_card_filter_not (s := N')
      (p := fun u => u ≠ b ∧ (pairFibre st b u).Nonempty)
    dsimp only [degN]; omega
  -- Lower bound `degN x ≥ (1 - η_deg) * |B₄| + degT x` for every `x ∈ T'`.
  have hdeg_T (x : G) (hx : x ∈ T') :
      (1 - η_deg) * (ex.B₄.card : ℝ) + (degT x : ℝ) ≤ (degN x : ℝ) := by
    have hxT : x ∈ T := (mem_sdiff.mp hx).1
    have hxNotBad : x ∉ exceptional := (mem_sdiff.mp hx).2
    have hmiss_le : ((missB x).card : ℝ) ≤ η_deg * (ex.B₄.card : ℝ) := by
      by_contra hgt; push Not at hgt
      exact hxNotBad (mem_filter.mpr ⟨hxT, .inr hgt⟩)
    have hB_adj_le : ((ex.B₄.filter fun b => (pairFibre st b x).Nonempty).card : ℝ) ≥
        (1 - η_deg) * (ex.B₄.card : ℝ) := by
      have hpart : ((ex.B₄.filter fun b => (pairFibre st b x).Nonempty).card : ℝ) +
          ((missB x).card : ℝ) = (ex.B₄.card : ℝ) := by
        exact_mod_cast card_filter_add_card_filter_not (s := ex.B₄)
          (p := fun b => (pairFibre st b x).Nonempty)
      linarith only [hpart, hmiss_le]
    have hsplit :
        (ex.B₄.filter fun b => (pairFibre st b x).Nonempty).card + degT x ≤ degN x := by
      have hdisj : Disjoint (ex.B₄.filter fun b => (pairFibre st b x).Nonempty)
          (T'.filter fun u => u ≠ x ∧ (pairFibre st x u).Nonempty) :=
        hdisj_BT'.mono (filter_subset _ _) (filter_subset _ _)
      rw [← card_union_of_disjoint hdisj]
      refine card_le_card (union_subset ?_ ?_)
      · intro b hb
        obtain ⟨hbB, hadj⟩ := mem_filter.mp hb
        have hne : b ≠ x := fun h => (mem_sdiff.mp hxT).2 (h ▸ hbB)
        exact mem_filter.mpr ⟨mem_union_left _ hbB, hne, pairFibre_comm st b x ▸ hadj⟩
      · intro u hu
        obtain ⟨huT', hne, hadj⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨mem_union_right _ huT', hne, hadj⟩
    have hsplit_r : ((ex.B₄.filter fun b =>
      (pairFibre st b x).Nonempty).card : ℝ) + (degT x : ℝ) ≤
        (degN x : ℝ) := by exact_mod_cast hsplit
    linarith only [hB_adj_le, hsplit_r]
  -- Positivity of `degN x` for every `x ∈ N'`.
  have hBpos : (0 : ℝ) < (ex.B₄.card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨b₁, hb₁B4⟩
  have h1mη : 0 < 1 - η_deg := by linarith only [hη1]
  have hdegN_pos (x : G) (hx : x ∈ N') : (0 : ℝ) < (degN x : ℝ) := by
    rcases mem_union.mp hx with hxB | hxT'
    · have hleft := hdeg_B x hxB
      have : 0 < degN x := by omega
      exact_mod_cast this
    · have hleft := hdeg_T x hxT'
      have hcardη_pos : 0 < (1 - η_deg) * (ex.B₄.card : ℝ) := mul_pos h1mη hBpos
      linarith only [hleft, hcardη_pos, Nat.cast_nonneg (α := ℝ) (degT x)]
  -- Bound `∑ x ∈ N', degN x ≤ 2 * A.card + st.Y'.card * (2 * m + 1)^2` via
  -- `unique_pairs_degree_sum_le`.
  have hdeg_sum_le : (∑ x ∈ N', (degN x : ℝ)) ≤
      ((2 * A.card + st.Y'.card * (2 * m + 1) ^ 2 : ℕ) : ℝ) := by
    have hnat : ∑ x ∈ N', degN x ≤ 2 * A.card + st.Y'.card * (2 * m + 1) ^ 2 := by
      let G₁ := occupiedGraph A errors st.Y'
      have hG₁_le : ∑ u : ↥st.Y', G₁.degree u ≤ 2 * A.card +
        st.Y'.card * (2 * m + 1) ^ 2 := by
        have hY'_subV : st.Y' ⊆ st.V := by
          rw [st.hY'_eq, st.hY_eq]; exact sdiff_subset.trans sdiff_subset
        have h0sub : (∅ : Finset G) ⊆ st.suite.P₁ := empty_subset _
        have hsub13 : st.suite.P₁ ⊆ st.suite.P₃ := st.suite.hsub12.trans st.suite.hsub23
        have hEeq : (1 : ℕ) • errors + signedBall 1 (∅ : Finset G) = errors := by
          ext x; simp [mem_add, signedBall]
        have hup := unique_pairs_degree_sum_le (A := A) (V := st.V) (Y := st.Y') (E₀ := errors)
          (P := ∅) (Q := st.suite.P₁) (qMax := rDeg6) (r_E := 1) (r := rDeg6) (m := m)
          h0E hsymE hY'_subV h0sub (by rw [rDeg6_eq]; decide)
          (fun u hu hc => by
            have hleft : Cost2 errors st.suite.P₃ (r3 6) u :=
              hc.up h0E hsub13 (by have := (r_chain_mono 6).2.2.2.2.2.2; rw [rDeg6_eq]; omega)
            exact (not_cost2_zero_Y' st hd hP_den hu).2 hleft)
          (fun u hu v hv hne hc => by
            have hleft : Cost2 errors st.suite.P₃ (r3 6) (u - v) :=
              hc.up h0E hsub13 (by have := (r_chain_mono 6).2.2.2.2.2.2; rw [rDeg6_eq]; omega)
            exact hne (eq_of_cost2_Y' st hd hP_den hu (hY'_subV hv) hleft).symm)
          (fun u hu => by
            have hu5 : u ∈ (5 : ℕ) • st.V := by
              simpa using mem_five_V (hY'_subV hu) st.h0V st.h0V st.h0V st.h0V
            have hm1 := st.suite.hM1 u hu5 2 (by decide)
            rw [rDeg6_eq]
            exact hm1)
        dsimp only at hup
        rw [hEeq] at hup
        exact hup
      have hsub_deg : ∑ x ∈ N', degN x ≤ ∑ u : ↥st.Y', G₁.degree u := by
        calc
          ∑ x ∈ N', degN x
              = ∑ x ∈ N'.attach, degN x.1 := (sum_attach N' degN).symm
          _ ≤ ∑ x ∈ N'.attach, G₁.degree ⟨x.1, hN'_subY' x.2⟩ :=
            sum_le_sum fun x _ => by
              rw [← G₁.card_neighborFinset_eq_degree]
              let Sx := N'.filter fun u => u ≠ x.1 ∧ (pairFibre st x.1 u).Nonempty
              have hsub : Sx.attach.image (fun u => (⟨u.1,
                hN'_subY' (mem_filter.mp u.2).1⟩ : ↥st.Y')) ⊆
                  G₁.neighborFinset ⟨x.1, hN'_subY' x.2⟩ := by
                intro v hv
                obtain ⟨u, _, rfl⟩ := mem_image.mp hv
                obtain ⟨_, hne, hpair⟩ := mem_filter.mp u.2
                refine (G₁.mem_neighborFinset _ _).mpr
                  ⟨fun h => hne (congrArg Subtype.val h).symm, hpair⟩
              have hinj : Function.Injective (fun u : ↥Sx => (⟨u.1,
                hN'_subY' (mem_filter.mp u.2).1⟩ : ↥st.Y')) :=
                fun u₁ u₂ h => Subtype.ext (by simpa using congrArg Subtype.val h)
              calc degN x.1 = Sx.attach.card := (card_attach).symm
                _ = (Sx.attach.image fun u => (⟨u.1,
                  hN'_subY' (mem_filter.mp u.2).1⟩ : ↥st.Y')).card :=
                  (card_image_of_injective _ hinj).symm
                _ ≤ (G₁.neighborFinset ⟨x.1, hN'_subY' x.2⟩).card := card_le_card hsub
          _ = ∑ u ∈ N'.attach.image (fun x => (⟨x.1,
            hN'_subY' x.2⟩ : ↥st.Y')), G₁.degree u := by
              rw [Finset.sum_image]
              intro a _ b _ h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
          _ ≤ ∑ u : ↥st.Y', G₁.degree u := sum_le_sum_of_subset (subset_univ _)
      exact hsub_deg.trans hG₁_le
    exact_mod_cast hnat
  -- Bound the `B₄`-sum of `(log 5)^2 / degN b`.
  have hsum_B : ∑ b ∈ ex.B₄, (Real.log 5) ^ 2 / (degN b : ℝ) ≤
      ((ex.B₄.card : ℝ) / ((N'.card : ℝ) - (D_miss : ℝ))) * (Real.log 5) ^ 2 := by
    have hden_pos : (0 : ℝ) < (N'.card : ℝ) - (D_miss : ℝ) := by
      have : (D_miss : ℝ) < (N'.card : ℝ) := by exact_mod_cast hN'_big
      linarith only [this]
    calc
      ∑ b ∈ ex.B₄, (Real.log 5) ^ 2 / (degN b : ℝ)
          ≤ ∑ _b ∈ ex.B₄, (Real.log 5) ^ 2 / ((N'.card : ℝ) - (D_miss : ℝ)) :=
        sum_le_sum fun b hb => div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by
          have hleft := hdeg_B b hb
          have hcardN_le : (N'.card - D_miss : ℕ) ≤ degN b := hleft
          have hcardN_le' : ((N'.card - D_miss : ℕ) : ℝ) ≤ (degN b :
            ℝ) := by exact_mod_cast hcardN_le
          rw [Nat.cast_sub hN'_big.le] at hcardN_le'; exact hcardN_le')
      _ = ((ex.B₄.card : ℝ) / ((N'.card : ℝ) - (D_miss : ℝ))) * (Real.log 5) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]; ring
  -- Bound the `T'`-sum via 2-step greedy split Caro-Wei with hierarchical exceptions `E₁,
  -- E₂, E₃`.
  have hT'_sub_er : T' ⊆ st.Y'.erase b₁ := fun x hx => by
    have hxT : x ∈ T := (mem_sdiff.mp hx).1
    exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hxT).2 (h ▸ hb₁B4), (mem_sdiff.mp hxT).1⟩
  have hT'_adj_b1 : ∀ x ∈ T', (pairFibre st b₁ x).Nonempty := fun x hx => by
    by_contra hno
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, .inl hno⟩)
  obtain ⟨E₁, hE₁c, E₂, hE₂c, E₃, hE₃c, hforb⟩ :=
    exception_sets_hit_independent_triples st ex hd hP_den hb₁B4 T' hT'_sub_er hT'_adj_b1
  have hN'_card_eq : ex.B₄.card + T'.card = N'.card := (card_union_of_disjoint hdisj_BT').symm
  have hT'_card_eq : T'.card = N'.card - ex.B₄.card := by omega
  have hsum_T_inv : ∑ x ∈ T', (1 : ℝ) / (degN x : ℝ) ≤
      (2 / (1 - η_deg)) * ((T'.card : ℝ) / (N'.card : ℝ)) +
        ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (ex.B₄.card : ℝ)) := by
    rw [← hN'_card_eq]
    exact greedy_split_caro_wei ex.B₄ T' ⟨b₁, hb₁B4⟩
      (fun u v => (pairFibre st u v).Nonempty)
      degN degT M_exc hη0 hη1
      (fun _ _ => card_le_card fun u hu => by simp only [mem_filter] at hu ⊢; exact hu)
      (fun _ _ => card_le_card (filter_subset _ _))
      hdeg_T E₁ hE₁c E₂ hE₂c E₃ hE₃c hforb
  -- Combine `B₄`-sum and `T'`-sum and finish via Cauchy-Schwarz.
  have hsum_sq_div : ∑ x ∈ N', (Real.log (k x : ℝ)) ^ 2 / (degN x : ℝ) ≤
      ((ex.B₄.card : ℝ) / ((N'.card : ℝ) - (D_miss : ℝ))) * (Real.log 5) ^ 2 +
      (2 / (1 - η_deg)) * (((N'.card - ex.B₄.card : ℕ) : ℝ) /
        (N'.card : ℝ)) * (Real.log 3) ^ 2 +
      ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - η_deg) * (ex.B₄.card : ℝ)) * (Real.log 3) ^ 2 := by
    rw [show N' = ex.B₄ ∪ T' from rfl, sum_union hdisj_BT']
    have hB_eq : ∑ x ∈ ex.B₄, (Real.log (k x : ℝ)) ^ 2 / (degN x : ℝ) =
        ∑ x ∈ ex.B₄, (Real.log 5) ^ 2 / (degN x : ℝ) :=
      sum_congr rfl fun x hx => by simp [k, hx]
    have hT_eq : ∑ x ∈ T', (Real.log (k x : ℝ)) ^ 2 / (degN x : ℝ) =
        (Real.log 3) ^ 2 * ∑ x ∈ T', (1 : ℝ) / (degN x : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have hxNotB : x ∉ ex.B₄ := disjoint_right.mp hdisj_BT' hx
      simp only [k, hxNotB, ↓reduceIte, Nat.cast_ofNat]; ring
    rw [hB_eq, hT_eq, ← hT'_card_eq]
    have hT_mul := mul_le_mul_of_nonneg_left hsum_T_inv (sq_nonneg (Real.log 3))
    linarith only [hsum_B, hT_mul]
  -- Apply Cauchy-Schwarz: `(∑ x ∈ N', log (k x))^2 ≤ (∑ x ∈ N', degN x) * (∑ x ∈
  -- N', (log (k x))^2 / degN x)`.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq N'
    (fun x => Real.sqrt (degN x : ℝ))
    (fun x => Real.log (k x : ℝ) / Real.sqrt (degN x : ℝ))
  have hlhs : ∑ x ∈ N', Real.sqrt (degN x : ℝ) * (Real.log (k x :
    ℝ) / Real.sqrt (degN x : ℝ)) =
      ∑ x ∈ N', Real.log (k x : ℝ) :=
    sum_congr rfl fun x hx => mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hdegN_pos x hx)).ne'
  have hrhs1 : ∑ x ∈ N', (Real.sqrt (degN x : ℝ)) ^ 2 = ∑ x ∈ N', (degN x : ℝ) :=
    sum_congr rfl fun x _ => Real.sq_sqrt (Nat.cast_nonneg _)
  have hrhs2 : ∑ x ∈ N', (Real.log (k x : ℝ) / Real.sqrt (degN x : ℝ)) ^ 2 =
      ∑ x ∈ N', (Real.log (k x : ℝ)) ^ 2 / (degN x : ℝ) :=
    sum_congr rfl fun x _ => by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hsum2_nn : 0 ≤ ∑ x ∈ N', (Real.log (k x : ℝ)) ^ 2 / (degN x : ℝ) :=
    sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  exact hcs.trans (mul_le_mul hdeg_sum_le hsum_sq_div hsum2_nn (Nat.cast_nonneg _))
end
end
end TripleSums
