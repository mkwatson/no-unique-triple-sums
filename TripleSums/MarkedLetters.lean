/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.CostGraph

/-!
In Section 8 the marked graph supplies two pivots. We locate the corresponding parts of the
graph and derive an alternative for the widths of the two wings.
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

-- The matching inequality expands (q^10000)^12 as q^120000.
set_option exponentiation.threshold 120000

variable {q c n m v : ℕ}

private lemma absorption_fuel (hm : 2 ≤ m) (hn : 0 < n) (hs : n ≤ m ^ 5)
    (hq : n < 4 ^ q) :
    ∃ f : ℕ, f ≤ 12 * q ∧ 1000 ^ f + 1 ≤ m ^ 361 ∧ 7 ^ f * n < 8 ^ f := by
  let l := Nat.log 2 n + 1
  have hl : l ≤ 2 * q := by
    have h : n < 2 ^ (2 * q) := by rw [pow_mul]; exact hq
    exact Nat.log_lt_of_lt_pow hn.ne' h
  refine ⟨6 * l, by omega, ?_, ?_⟩
  · have hs' : 2 ^ l ≤ m ^ 6 := by
      rw [show l = Nat.log 2 n + 1 from rfl, pow_succ, show 6 = 5 + 1 from rfl, pow_succ]
      exact Nat.mul_le_mul ((Nat.pow_log_le_self 2 hn.ne').trans hs) hm
    have hf : 1000 ^ (6 * l) ≤ m ^ 360 := calc
      _ = (1000 ^ 6) ^ l := pow_mul _ _ _
      _ ≤ (2 ^ 60) ^ l := Nat.pow_le_pow_left (by decide) _
      _ = (2 ^ l) ^ 60 := by rw [← pow_mul, mul_comm 60, pow_mul]
      _ ≤ (m ^ 6) ^ 60 := Nat.pow_le_pow_left hs' _
      _ = m ^ 360 := (pow_mul m 6 60).symm
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hf (Nat.pow_lt_pow_right hm (by decide)))
  · have hn' : n < 2 ^ l := Nat.lt_pow_succ_log_self (by decide) n
    calc
      _ < 7 ^ (6 * l) * 2 ^ l := Nat.mul_lt_mul_of_pos_left hn' (by positivity)
      _ = (7 ^ 6 * 2) ^ l := by rw [pow_mul, mul_pow]
      _ ≤ (8 ^ 6) ^ l := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul _ _ _).symm
private lemma absorption_threshold (hq : 7 * 15 ^ 6 ≤ q) :
    let d := q ^ 1000
    4 * (7 * (2 * (7 * d ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d ^ 6) + 1) ^ 5 + 1) ≤
      q ^ 43000 := by
  intro d
  have h : 1 ≤ q := (by decide : 1 ≤ 7 * 15 ^ 6).trans hq
  have hd : 1 ≤ d := Nat.one_le_pow 1000 q h
  have hseventh := Nat.one_le_pow 7 d hd
  let t := 15 * d ^ 7
  have hd_le : 2 * (7 * d ^ 7) + 1 ≤ t := by
    unfold t
    omega
  have hd_le' : 2 * (6 * d ^ 6) + 1 ≤ t := by
    have hPowStep : d ^ 6 ≤ d ^ 7 := Nat.pow_le_pow_right hd (by decide)
    unfold t
    omega
  have ht : 1 ≤ t := by omega
  have hl := Nat.pow_le_pow_left hd_le 6
  have hr := (Nat.pow_le_pow_left hd_le' 5).trans (Nat.pow_le_pow_right ht (by decide : 5 ≤ 6))
  have hq' : 56 * 15 ^ 6 ≤ q ^ 2 := by
    rw [sq]
    exact le_trans (by decide : 56 * 15 ^ 6 ≤ (7 * 15 ^ 6) * (7 * 15 ^ 6))
      (Nat.mul_le_mul hq hq)
  calc
    _ ≤ 56 * t ^ 6 := by have := Nat.one_le_pow 6 t ht; omega
    _ = 56 * 15 ^ 6 * q ^ 42000 := by
      unfold t d
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
    _ ≤ q ^ 2 * q ^ 42000 := Nat.mul_le_mul_right _ hq'
    _ ≤ q ^ 43000 := by rw [← pow_add]; exact Nat.pow_le_pow_right h (by decide)
private lemma absorption_scale (hq : 7 * 15 ^ 6 ≤ q) (hqm : q ^ 50000 ≤ m)
    (hm : m ≤ v) (hc : v ≤ c * q ^ 3) (hv : 2 * v + 1 ≤ m ^ 4)
    (hex : (2 * v + 1) ^ 12 * (q ^ 10000) ^ 12 < 4 ^ q) :
    let n := (2 * v + 1) * q ^ 850
    let d := q ^ 1000
    ∃ a f : ℕ, 0 < a ∧ n ≤ a * d ∧ n ^ 11 * d ^ 7 < 4 ^ q ∧
      1000 ^ f + 1 ≤ m ^ 361 ∧ 7 ^ f * n < 8 ^ f ∧
      f * (26 * q * a) + q ^ 43000 ≤ 600 * q * c := by
  intro n d
  have hq' : 2 ≤ q := (by decide : 2 ≤ 7 * 15 ^ 6).trans hq
  have h : 0 < q := by omega
  have hm' : 2 ≤ m := hq'.trans ((le_self_pow₀ h (by decide)).trans hqm)
  have hn : 0 < n := by unfold n; positivity
  have hnm : n ≤ m ^ 5 := by
    rw [show 5 = 4 + 1 from rfl, pow_succ]
    exact Nat.mul_le_mul hv ((Nat.pow_le_pow_right h (by decide : 850 ≤ 50000)).trans hqm)
  have he : n ^ 11 * d ^ 7 < 4 ^ q := by
    refine lt_of_le_of_lt ?_ hex
    unfold n d
    rw [mul_pow, mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide))
      (Nat.pow_le_pow_right h (by decide))
  have hsmall : n < 4 ^ q := by
    have hd : 0 < d := by unfold d; positivity
    exact lt_of_le_of_lt ((le_self_pow₀ hn (by decide : (11 : ℕ) ≠ 0)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hd 7))) he
  obtain ⟨f, hf, hrad, hrem⟩ := absorption_fuel hm' hn hnm hsmall
  let a := c / q ^ 2 + 1
  have ha : c ≤ a * q ^ 2 := le_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mp
    (Nat.lt_succ_self _))
  have hbig : q ^ 43000 ≤ c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q ^ 3 by positivity)
    rw [← pow_add]
    exact (Nat.pow_le_pow_right h (by decide)).trans (hqm.trans (hm.trans hc))
  refine ⟨a, f, Nat.succ_pos _, ?_, he, hrad, hrem, ?_⟩
  · have hv' : 2 * v + 1 ≤ q * (a * q ^ 2 * q ^ 3) := by
      have hconst_le : 3 ≤ q := (by decide : 3 ≤ 7 * 15 ^ 6).trans hq
      have hv_le : v ≤ a * q ^ 2 * q ^ 3 := hc.trans (Nat.mul_le_mul_right _ ha)
      exact le_trans (show 2 * v + 1 ≤ 3 * v by omega) (Nat.mul_le_mul hconst_le hv_le)
    apply le_trans (Nat.mul_le_mul_right _ hv')
    rw [mul_comm q, mul_assoc a, ← pow_add, mul_assoc a, ← pow_succ, mul_assoc a, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide))
  · have ha' : a * q ^ 2 ≤ 2 * c := by
      unfold a
      rw [add_mul, one_mul]
      have hsnd := (Nat.pow_le_pow_right h (by decide : 2 ≤ 43000)).trans hbig
      have := Nat.div_mul_le_self c (q ^ 2)
      omega
    have hc_le : 2 * c ≤ q * c := Nat.mul_le_mul_right _ hq'
    have hmul := Nat.mul_le_mul_left (26 * 12) (ha'.trans hc_le)
    have hmul' := Nat.mul_le_mul_right (26 * q * a) hf
    rw [sq] at hmul
    linarith only [hmul, hmul', hbig, hc_le]

section Absorption

variable {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
  {A E P S V : Finset G} {r : ℕ}

/-- Sparse exceptional centres can be removed while retaining all the old errors. -/
def Absorbs (A E : Finset G) (m v c q : ℕ) : Prop :=
  ∀ (V S P : Finset G) (r : ℕ) (R : G → G → Prop) [DecidableRel R],
    CorePairProp V R → (V ∪ S).card ≤ (2 * v + 1) * q ^ 850 →
    P.card ≤ 300 * q * c → 1 ≤ r → r ≤ m →
    A ⊆ (coreSumset V R ∪ S) + cost2Ball E P r →
    ∃ (Q : Finset G) (b : ℕ), P ⊆ Q ∧ Q.card ≤ 900 * q * c ∧
      r ≤ b ∧ b ≤ m ^ 362 ∧
      A ⊆ coreSumset V R + cost2Ball E Q b

/-- The box inequalities for the allowed sets of marks imply absorption. -/
theorem absorbs_of_boxes (hu : Uniform A 3 2) (zE : 0 ∈ E) (sym : -E = E)
    (hq : 7 * 15 ^ 6 ≤ q) (hqm : q ^ 50000 ≤ m) (hm : m ≤ v)
    (hc : v ≤ c * q ^ 3) (hv : 2 * v + 1 ≤ m ^ 4)
    (hex : (2 * v + 1) ^ 12 * (q ^ 10000) ^ 12 < 4 ^ q)
    (hbox : ∀ (P : Finset G) (r : ℕ), P.card ≤ 900 * q * c → r ≤ m ^ 362 →
      let F := cost2Ball E P r
      ∃ l : ℕ, 0 < l ∧ 2 ^ l * (l • F).card ^ 2 < 3 ^ l ∧
        ((3 * l) • F).card < (Nat.card G).minFac) :
    Absorbs A E m v c q := by
  intro V S P r R _ hcore hsize hP hr hr' hcov
  let n := (2 * v + 1) * q ^ 850
  have hq' : 0 < q := (by decide : 0 < 7 * 15 ^ 6).trans_le hq
  have hs (x) (hx : x ∈ E) : -x ∈ E := by rw [← sym]; exact neg_mem_neg hx
  obtain ⟨a, f, ha, hn, he, hf, hrem, hp⟩ := absorption_scale hq hqm hm hc hv hex
  have hrad : 1000 ^ f * r + 1 ≤ m ^ 362 := by
    calc
      _ ≤ (1000 ^ f + 1) * r := by rw [add_mul, one_mul]; omega
      _ ≤ m ^ 361 * m := Nat.mul_le_mul hf hr'
      _ = m ^ 362 := (pow_succ m 361).symm
  have hcap : P.card + f * (26 * q * a) + q ^ 43000 ≤ 900 * q * c := by
    linarith only [hp, hP]
  have hno : ∀ (Q : Finset G) (b : ℕ), P ⊆ Q → Q.card ≤ P.card + f * (26 * q * a) →
      b ≤ 1000 ^ f * r → ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G),
      (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + cost2Ball E Q b) →
      ¬ ClosedBox U := by
    intro Q b _ hQ hb U x hne hsub hcl
    obtain ⟨l, hl, hdom, hsmall⟩ := hbox Q b (by omega) (by omega)
    exact hsmall.not_ge (closedBox_minFac_le
      (by decide : 2 ≤ 3) _ U x hne hsub hcl hl hdom)
  have hpow := lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize 11)) he
  obtain ⟨T, Q, b, _, hPQ, hrb, hQ, hb, hcov', ht⟩ :=
    twoPool_split_core_single_letter_absorb hcore hu zE hs ha (by positivity)
      (absorption_threshold hq) S P r hr (hsize.trans hn) hpow hcov hno
  have ht' : T.card ≤ q ^ 43000 := by
    rcases ht with ht | ht
    · exact ht
    have hS : S.card ≤ n := (card_le_card subset_union_right).trans hsize
    have hh := ht.trans_lt ((Nat.mul_le_mul_left _ hS).trans_lt hrem)
    have hzero : T.card < 1 := Nat.lt_of_mul_lt_mul_left (by rwa [mul_one])
    omega
  refine ⟨Q ∪ T, b + 1, hPQ.trans subset_union_left, ?_, by omega, by omega, ?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add hQ ht').trans hcap)
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp (hcov' hx)
  rcases mem_union.mp hy with hy | hy
  · exact add_mem_add hy (cost_increase zE subset_union_left (Nat.le_succ b) hz)
  have hy' : Cost2 E (Q ∪ T) 1 y := Cost2.unit zE (mem_union_right _ hy)
  have hz' : Cost2 E (Q ∪ T) b z := (mem_cost2Ball_iff.mp hz).up zE subset_union_left le_rfl
  exact mem_add.mpr ⟨0, zero_mem_coreSumset hcore, z + y,
    mem_cost2Ball_iff.mpr (hz'.plus hy'), by rw [zero_add, add_comm]⟩

end Absorption

lemma absorption_radius {s : ℝ} {D : ℕ} (hD : 363 ≤ D) (hm : 2 ≤ Nat.floor s) :
    500 * (Nat.floor s) ^ 362 + 500 ≤ testRadius s D := by
  unfold testRadius
  rw [← mul_add_one]
  exact Nat.mul_le_mul_left 500 (Nat.succ_le_of_lt (Nat.pow_lt_pow_right hm hD))

/-- Box estimates up to the test radius imply absorption with budget `Nat.floor s`. -/
theorem absorbs_of_scale {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A E : Finset G} {s : ℝ} {D : ℕ}
    (hu : Uniform A 3 2) (zE : 0 ∈ E) (sym : -E = E)
    (hq : 7 * 15 ^ 6 ≤ q) (hqm : (q : ℝ) ^ 50000 ≤ s) (hm : Nat.floor s ≤ v)
    (hc : v ≤ c * q ^ 3) (hv : ((2 * v + 1 : ℕ) : ℝ) ≤ s ^ 2)
    (hex : (2 * v + 1) ^ 12 * (q ^ 10000) ^ 12 < 4 ^ q)
    (hD : 363 ≤ D)
    (hbox : ∀ P : Finset G, P.card ≤ 900 * q * c →
      ∀ F : Finset G, 0 ∈ F → F ⊆ cost2Ball E P (testRadius s D) →
        ∃ l : ℕ, 0 < l ∧ 2 ^ l * (l • F).card ^ 2 < 3 ^ l ∧
          ((3 * l) • F).card < (Nat.card G).minFac) :
    Absorbs A E (Nat.floor s) v c q := by
  let m := Nat.floor s
  have hq' : 2 ≤ q := (by decide : 2 ≤ 7 * 15 ^ 6).trans hq
  have hqm' : q ^ 50000 ≤ m := Nat.le_floor (by push_cast; exact hqm)
  have hm' : 2 ≤ m := hq'.trans ((le_self_pow₀ (by omega : 1 ≤ q) (by decide)).trans hqm')
  have hs : 0 ≤ s := le_trans (by positivity) hqm
  have hle : s ≤ (m : ℝ) ^ 2 := by
    have hm'' : (2 : ℝ) ≤ m := by exact_mod_cast hm'
    nlinarith only [hm'', Nat.lt_floor_add_one s, sq_nonneg ((m : ℝ) - 2)]
  have hv' : 2 * v + 1 ≤ m ^ 4 := by
    have h := hv.trans (pow_le_pow_left₀ hs hle 2)
    rw [← pow_mul] at h
    exact_mod_cast h
  refine absorbs_of_boxes hu zE sym hq hqm' hm hc hv' hex ?_
  intro P r hp hr
  have hrad := absorption_radius hD hm'
  exact hbox P hp _ (zero_mem_cost2Ball zE P r) (cost_increase zE Subset.rfl (by omega))

lemma conflict_budget (hq : 7 * 15 ^ 6 ≤ q) :
    let D := q ^ 3 * (1 + 11 * (24 * (24 * (q ^ 3) ^ 12 + 1) ^ 11))
    100 * (1 + D + D ^ 2) ≤ q ^ 824 := by
  intro D
  have h : 300 ≤ q := (by decide : 300 ≤ 7 * 15 ^ 6).trans hq
  have hq' : 0 < q := by omega
  have hPowLower := Nat.one_le_pow 36 q hq'
  have hBaseBound : 24 * (q ^ 3) ^ 12 + 1 ≤ q ^ 37 := by
    rw [← pow_mul, pow_succ q 36]
    have hScaleStep := Nat.mul_le_mul_left (q ^ 36) (show 25 ≤ q by omega)
    change 24 * q ^ 36 + 1 ≤ _
    omega
  have hIterBound := Nat.pow_le_pow_left hBaseBound 11
  rw [← pow_mul q 37, show 37 * 11 = 407 from rfl] at hIterBound
  have hMarksBound : 1 + 11 * (24 * (24 * (q ^ 3) ^ 12 + 1) ^ 11) ≤ q ^ 408 := by
    rw [pow_succ q 407]
    have hFinalScale := Nat.mul_le_mul_left (q ^ 407) (show 265 ≤ q by omega)
    have hleft := Nat.one_le_pow 407 q hq'
    omega
  have hD : D ≤ q ^ 411 := by
    rw [show 411 = 3 + 408 from rfl, pow_add]
    exact Nat.mul_le_mul_left _ hMarksBound
  have hD' : D ^ 2 ≤ q ^ 822 := by
    rw [show 822 = 411 * 2 from rfl, pow_mul]
    exact Nat.pow_le_pow_left hD 2
  have hD'' := hD.trans (Nat.pow_le_pow_right hq' (by decide : 411 ≤ 822))
  have hleft := Nat.one_le_pow 822 q hq'
  refine le_trans ?_ (Nat.pow_le_pow_right hq' (by decide : 823 ≤ 824))
  rw [pow_succ q 822]
  have := Nat.mul_le_mul_left (q ^ 822) h
  omega

section Centres

variable {α : Type*} [DecidableEq α] {G : Type} [AddCommGroup G] [DecidableEq G]
    {N : α → α → Prop} [DecidableRel N] {V W I K J : Finset α} {d : ℕ}

/-- The allowed pairs after the two pivots. -/
def rectanglePairs (W K J : Finset G) (x y : G) : Prop :=
  x ∈ W ∨ y ∈ W ∨ ((x ∈ K ∨ y ∈ K) ∧ (x ∈ K ∨ x ∈ J) ∧
    (y ∈ K ∨ y ∈ J))

instance (W K J : Finset G) : DecidableRel (rectanglePairs W K J) :=
  fun _ _ => by unfold rectanglePairs; infer_instance

/-- A partition into two cores and two wings, with enough occupied neighbours to use either
wing for tests. -/
structure Frame (V : Finset α) (N : α → α → Prop) [DecidableRel N]
    (d : ℕ) (W I K J : Finset α) : Prop where
  cover : W ∪ I ∪ (K ∪ J) = V
  first : Disjoint W I
  second : Disjoint K J
  cross : Disjoint (W ∪ I) (K ∪ J)
  wing₁ : ∀ x ∈ I, (W \ nbhdIn V N x).card ≤ d
  wing₂ : ∀ x ∈ J, (K \ nbhdIn V N x).card ≤ d

lemma PivotParts.frame {u v e : ℕ} (h : PivotParts V N d W I K J u v e) :
    Frame V N (d + e) W I K J :=
  ⟨h.cover, h.first, h.second, h.cross, fun _ hx => (h.wing₁ _ hx).1,
    fun _ hx => (h.wing₂ _ hx).1⟩

lemma Frame.core (h : Frame V N d W I K J) (f : α → G) :
    CorePairProp (insert 0 (V.image f))
      (rectanglePairs (insert 0 (W.image f)) ((K.image f).erase 0) ((J.image f).erase 0)) := by
  have e : insert 0 (V.image f) = insert 0 (W.image f) ∪ (K.image f).erase 0 ∪
      (I.image f).erase 0 ∪ (J.image f).erase 0 := by
    rw [← h.cover, image_union, image_union, image_union]
    ext x
    simp only [mem_insert, mem_union, mem_erase]
    tauto
  rw [e]
  exact corePairProp_four_parts _ _ _ _ (mem_insert_self _ _)
lemma rectangle_centres (W K J X : Finset G) :
    coreSumset X (rectanglePairs W K J) ⊆ (W + X) ∪ (K + (K ∪ J)) := by
  intro z hz
  obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.mp hz
  obtain ⟨hm, hp⟩ := mem_filter.mp h
  obtain ⟨hx, hy⟩ := mem_product.mp hm
  change x + y ∈ _
  rcases hp with hw | hw | ⟨hk | hk, ha, hb⟩
  · exact mem_union_left _ (add_mem_add hw hy)
  · rw [add_comm x y]; exact mem_union_left _ (add_mem_add hw hx)
  · exact mem_union_right _ (add_mem_add hk (mem_union.mpr hb))
  · rw [add_comm x y]; exact mem_union_right _ (add_mem_add hk (mem_union.mpr ha))
lemma PivotParts.sparse_cover {u v e : ℕ} (h : PivotParts V N d W I K J u v e)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x) (f : α → G) :
    let X := insert 0 (V.image f)
    let W' := insert 0 (W.image f)
    let K' := (K.image f).erase 0
    let J' := (J.image f).erase 0
    ∃ S : Finset G, S.card ≤ 2 * V.card * d ∧
      ∀ x ∈ V, ∀ y ∈ V, N x y →
        f x + f y ∈ coreSumset X (rectanglePairs W' K' J') ∪ S := by
  intro X W' K' J'
  let B (x : α) := (nbhdIn V N x \ W).image (fun y => f x + f y)
  let C (x : α) := (nbhdIn J N x).image (fun y => f x + f y)
  have hI : (I.biUnion B).card ≤ I.card * d :=
    card_biUnion_le_card_mul _ _ _ fun x hx => card_image_le.trans (h.wing₁ x hx).2
  have hJ : (J.biUnion C).card ≤ J.card * d :=
    card_biUnion_le_card_mul _ _ _ fun x hx => card_image_le.trans (h.wing₂ x hx).2
  refine ⟨I.biUnion B ∪ J.biUnion C, ?_, ?_⟩
  · have hi : I ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_left
    have hj : J ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_right
    refine (card_union_le _ _).trans ((Nat.add_le_add hI hJ).trans ?_)
    rw [← add_mul, two_mul]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add (card_le_card hi) (card_le_card hj))
  intro x hx y hy hxy
  have hx' : f x ∈ X := mem_insert_of_mem (mem_image_of_mem f hx)
  have hy' : f y ∈ X := mem_insert_of_mem (mem_image_of_mem f hy)
  by_cases hp : rectanglePairs W' K' J' (f x) (f y)
  · exact mem_union_left _ (add_mem_coreSumset hx' hy' hp)
  have hxw : f x ∉ W' := fun hh => hp (Or.inl hh)
  have hyw : f y ∉ W' := fun hh => hp (Or.inr (Or.inl hh))
  have classify (u) (hu : u ∈ V) (hw : f u ∉ W') :
      u ∉ W ∧ f u ≠ 0 ∧ (u ∈ I ∨ f u ∈ K' ∨ (u ∈ J ∧ f u ∈ J')) := by
    have hw' : u ∉ W := fun hh => hw (mem_insert_of_mem (mem_image_of_mem f hh))
    have hz : f u ≠ 0 := fun hh => hw (mem_insert.mpr (Or.inl hh))
    refine ⟨hw', hz, ?_⟩
    rw [← h.cover] at hu
    simp only [mem_union] at hu
    rcases hu with (hfst | hfst) | hfst | hfst
    · exact (hw' hfst).elim
    · exact Or.inl hfst
    · exact Or.inr (Or.inl (mem_erase.mpr ⟨hz, mem_image_of_mem f hfst⟩))
    exact Or.inr (Or.inr ⟨hfst, mem_erase.mpr ⟨hz, mem_image_of_mem f hfst⟩⟩)
  obtain ⟨hnx, _, px⟩ := classify x hx hxw
  obtain ⟨hny, _, py⟩ := classify y hy hyw
  apply mem_union_right
  by_cases xi : x ∈ I
  · exact mem_union_left _ (mem_biUnion.mpr ⟨x, xi, mem_image_of_mem _
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy, hxy⟩, hny⟩)⟩)
  by_cases yi : y ∈ I
  · rw [add_comm (f x) (f y)]
    exact mem_union_left _ (mem_biUnion.mpr ⟨y, yi, mem_image_of_mem _
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx, hsym x hx y hy hxy⟩, hnx⟩)⟩)
  have hj : x ∈ J ∧ y ∈ J := by
    rcases px.resolve_left xi with xk | ⟨xj, xj'⟩
    · have p : f y ∈ K' ∨ f y ∈ J' := (py.resolve_left yi).imp_right And.right
      exact (hp (Or.inr (Or.inr ⟨Or.inl xk, Or.inl xk, p⟩))).elim
    rcases py.resolve_left yi with yk | ⟨yj, _⟩
    · exact (hp (Or.inr (Or.inr ⟨Or.inr yk, Or.inr xj', Or.inl yk⟩))).elim
    exact ⟨xj, yj⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨x, hj.1, mem_image_of_mem _
    (mem_filter.mpr ⟨hj.2, hxy⟩)⟩)

/-- For each letter of the independent part I, the count of missing occupied pairs in W is at
most d. -/
def NearFull (A H W I : Finset G) (d : ℕ) : Prop :=
  ∀ y ∈ I, (W.filter fun x => ¬(A ∩ ({y + x} + H)).Nonempty).card ≤ d

/-- A partition of the representatives, with zero assigned to W. -/
structure RectParts (X W K I J : Finset G) : Prop where
  cover : X = (W ∪ K) ∪ (I ∪ J)
  zero : 0 ∈ W
  wk : Disjoint W K
  ij : Disjoint I J
  cross : Disjoint (W ∪ K) (I ∪ J)

/-- The degree bounds before the possible transfer of zero. Each of the four cardinalities
changes by at most one. -/
def PivotCounts (W K I J : Finset G) (a u Δ : ℕ) : Prop :=
  ∃ w k i j : ℕ, w + k + i + j ≤ u ∧ w ≤ W.card ∧ W.card ≤ w + 1 ∧
    K.card ≤ k ∧ k ≤ K.card + 1 ∧ I.card ≤ i ∧ i ≤ I.card + 1 ∧
    J.card ≤ j ∧ j ≤ J.card + 1 ∧
    let M := 2 * a + Δ * u
    w ^ 2 + k ^ 2 + w * i + k * j ≤ M ∧
    2 * w * i + k * (k + j) ≤ M + 24 * Δ * i ∧
    2 * (w * i + max w k * j) ≤ M + 24 * Δ * (2 * i + j)

lemma Frame.reps (h : Frame V N d W I K J)
    (f : α → G) (hf : Set.InjOn f ↑V) :
    RectParts (insert 0 (V.image f)) (insert 0 (W.image f)) ((K.image f).erase 0)
      ((I.image f).erase 0) ((J.image f).erase 0) := by
  have hw : W ⊆ V := by rw [← h.cover]; exact subset_union_left.trans subset_union_left
  have hi : I ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_left
  have hk : K ⊆ V := by rw [← h.cover]; exact subset_union_left.trans subset_union_right
  have hj : J ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_right
  have dis {S T : Finset α} (hs : S ⊆ V) (ht : T ⊆ V) (hd : Disjoint S T) :
      Disjoint (insert 0 (S.image f)) ((T.image f).erase 0) := by
    refine disjoint_insert_left.mpr ⟨notMem_erase _ _, disjoint_left.mpr ?_⟩
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, he⟩ := mem_image.mp (mem_erase.mp hy).2
    exact disjoint_left.mp hd ha (hf (ht hb) (hs ha) he ▸ hb)
  obtain ⟨⟨wk, wj⟩, ik, ij⟩ := (disjoint_union_left.mp h.cross).imp
    disjoint_union_right.mp disjoint_union_right.mp
  have he (X : Finset α) : (X.image f).erase 0 ⊆ insert 0 (X.image f) :=
    (erase_subset _ _).trans (subset_insert _ _)
  refine ⟨?_, mem_insert_self _ _, dis hw hk wk, (dis hi hj ij).mono_left (he _), ?_⟩
  · rw [← h.cover, image_union, image_union, image_union]
    ext x
    simp only [mem_insert, mem_union, mem_erase]
    tauto
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨dis hw hi h.first, dis hw hj wj⟩, (dis hk hi ik.symm).mono_left (he _),
    (dis hk hj h.second).mono_left (he _)⟩
lemma PivotParts.counts {Δ a u : ℕ} (h : PivotParts V N (24 * Δ) W I K J)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x) (f : α → G) (hf : Set.InjOn f ↑V)
    (hv : V.card ≤ u) (hsum : ∑ x ∈ V, (nbhdIn V N x).card ≤ 2 * a + Δ * V.card) :
    PivotCounts (insert 0 (W.image f)) ((K.image f).erase 0)
      ((I.image f).erase 0) ((J.image f).erase 0) a u Δ := by
  have hw : W ⊆ V := by rw [← h.cover]; exact subset_union_left.trans subset_union_left
  have hi : I ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_left
  have hk : K ⊆ V := by rw [← h.cover]; exact subset_union_left.trans subset_union_right
  have hj : J ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_right
  have size {S : Finset α} (hs : S ⊆ V) : (S.image f).card = S.card :=
    card_image_of_injOn (hf.mono (by exact hs))
  have bounds {S : Finset α} (hs : S ⊆ V) :
      ((S.image f).erase 0).card ≤ S.card ∧ S.card ≤ ((S.image f).erase 0).card + 1 := by
    have eq := size hs
    by_cases hz : 0 ∈ S.image f
    · rw [card_erase_of_mem hz, eq]; omega
    rw [erase_eq_of_notMem hz, eq]
    omega
  have hs : W.card + I.card + (K.card + J.card) = V.card := by
    rw [← card_union_of_disjoint h.first, ← card_union_of_disjoint h.second,
      ← card_union_of_disjoint h.cross, h.cover]
  refine ⟨W.card, K.card, I.card, J.card, by omega, ?_, ?_, (bounds hk).1, (bounds hk).2,
    (bounds hi).1, (bounds hi).2, (bounds hj).1, (bounds hj).2, ?_⟩
  · exact (size hw).symm.trans_le (card_le_card (subset_insert _ _))
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have hl := hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left Δ hv) _)
  obtain ⟨hfst, hsnd, hother⟩ := h.degree_inequalities hsym
  exact ⟨hfst.trans hl, hsnd.trans (Nat.add_le_add_right hl _),
    hother.trans (Nat.add_le_add_right hl _)⟩
lemma near_of_witnesses {Δ : ℕ} {A H B : Finset G} {C : α → α → Prop} [DecidableRel C]
    (hi : I ⊆ V) (hw : W ⊆ V) (f : α → G)
    (hb : B ⊆ insert 0 (W.image f))
    (hc : ∀ x ∈ V, (nbhdIn V C x).card ≤ Δ)
    (hmiss : ∀ x ∈ I, (W \ nbhdIn V N x).card ≤ d)
    (hwit : ∀ x ∈ V, ∀ y ∈ V, N x y → ¬C x y → ∃ a ∈ A, a - (f x + f y) ∈ H) :
    NearFull A H B ((I.image f).erase 0) (d + Δ + 1) := by
  intro y hy
  obtain ⟨i, hi', rfl⟩ := mem_image.mp (mem_erase.mp hy).2
  let T := (W \ nbhdIn V N i) ∪ nbhdIn V C i
  have ht : T.card ≤ d + Δ :=
    (card_union_le _ _).trans (Nat.add_le_add (hmiss i hi') (hc i (hi hi')))
  refine le_trans ?_ ((card_insert_le 0 (T.image f)).trans
    (Nat.add_le_add_right (card_image_le.trans ht) _))
  apply card_le_card
  intro x hx
  obtain ⟨hx', hno⟩ := mem_filter.mp hx
  rcases mem_insert.mp (hb hx') with he | he
  · exact mem_insert.mpr (Or.inl he)
  obtain ⟨j, hj, rfl⟩ := mem_image.mp he
  apply mem_insert_of_mem
  apply mem_image_of_mem
  by_cases hij : N i j
  · apply mem_union_right
    refine mem_filter.mpr ⟨hw hj, ?_⟩
    by_contra! hc'
    obtain ⟨a, ha, ha'⟩ := hwit i (hi hi') j (hw hj) hij hc'
    exact hno ⟨a, mem_inter.mpr ⟨ha, mem_add.mpr
      ⟨_, mem_singleton_self _, _, ha', add_sub_cancel _ _⟩⟩⟩
  exact mem_union_left _ (mem_sdiff.mpr ⟨hj, fun h => hij (mem_filter.mp h).2⟩)

lemma PivotParts.internal_witnesses {Δ u e : ℕ} {A H : Finset G}
    {C : α → α → Prop} [DecidableRel C] (h : PivotParts V N (24 * Δ) W I K J u K.card e)
    (hd : 1 ≤ Δ) (f : α → G) (hf : Set.InjOn f ↑V)
    (hc : ∀ x ∈ V, (nbhdIn V C x).card ≤ Δ)
    (hwit : ∀ x ∈ V, ∀ y ∈ V, N x y → ¬C x y → ∃ a ∈ A, a - (f x + f y) ∈ H) :
    NearFull A H (insert 0 ((K.image f).erase 0)) ((K.image f).erase 0)
      (((J.image f).erase 0).card + (24 * Δ + Δ + 1)) := by
  have hr : K ∪ J ⊆ V := by rw [← h.cover]; exact subset_union_right
  have hk := subset_union_left.trans hr
  have hj := subset_union_right.trans hr
  have miss (x) (hx : x ∈ K) : (K \ nbhdIn V N x).card ≤ J.card := by
    have sub : K \ nbhdIn V N x ⊆ (K ∪ J) \ nbhdIn (K ∪ J) N x := by
      intro y hy
      obtain ⟨hK, hn⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_sdiff.mpr ⟨mem_union_left _ hK, fun h' =>
        hn (filter_subset_filter _ hr h')⟩
    have hdeg := h.internal x (mem_union_left _ hx)
    refine (card_le_card sub).trans ?_
    rw [card_sdiff_of_subset (show nbhdIn (K ∪ J) N x ⊆ K ∪ J from filter_subset _ _)]
    have := card_union_le K J
    omega
  have hnear := near_of_witnesses hk hk f
    (insert_subset_insert 0 (erase_subset 0 (K.image f)))
    hc miss hwit
  have hj' : J.card ≤ ((J.image f).erase 0).card + 1 := by
    have eq := card_image_of_injOn (hf.mono (show (↑J : Set α) ⊆ ↑V from hj))
    by_cases hz : 0 ∈ J.image f
    · rw [card_erase_of_mem hz, eq]
      omega
    rw [erase_eq_of_notMem hz, eq]
    omega
  exact fun x hx => (hnear x hx).trans (by omega)

/-- Absorb the omitted edges and retain the witnesses on both rectangles. -/
lemma Frame.realize {A U E P Z : Finset G} {r c q m Δ : ℕ}
    (h : Frame V N d W I K J)
    (f : α → G) (hf : Set.InjOn f ↑V) {C : α → α → Prop} [DecidableRel C]
    (hc : ∀ x ∈ V, (nbhdIn V C x).card ≤ Δ)
    (zE : 0 ∈ E) (hP : P.card ≤ 300 * q * c) (hr : 1 ≤ r) (hr' : r ≤ m)
    (hΔ : 100 * Δ ≤ q ^ 850) (hd : 1 ≤ Δ) (hv : V.card ≤ U.card)
    (hz : Z.card ≤ 1 + U.card + 11 * Δ * U.card)
    (habs : Absorbs A E m (U.card + m) c q)
    (hcov : ∀ a ∈ A, (∃ z ∈ Z, a - z ∈ cost2Ball E P r) ∨
      ∃ u ∈ V, ∃ v ∈ V, N u v ∧ a - (f u + f v) ∈ cost2Ball E P r)
    (hwit : ∀ x ∈ V, ∀ y ∈ V, N x y → ¬C x y →
      ∃ a ∈ A, a - (f x + f y) ∈ cost2Ball E P r)
    {S : Finset G} (hs : S.card ≤ 3 * V.card * (24 * Δ))
    (hp : ∀ x ∈ V, ∀ y ∈ V, N x y →
      f x + f y ∈ coreSumset (insert 0 (V.image f)) (rectanglePairs
        (insert 0 (W.image f)) ((K.image f).erase 0) ((J.image f).erase 0)) ∪ S) :
    let X := insert 0 (V.image f)
    let W' := insert 0 (W.image f)
    let K' := (K.image f).erase 0
    let I' := (I.image f).erase 0
    let J' := (J.image f).erase 0
    ∃ (Q : Finset G) (b : ℕ), P ⊆ Q ∧ Q.card ≤ 900 * q * c ∧
      r ≤ b ∧ b ≤ m ^ 362 ∧
      RectParts X W' K' I' J' ∧
      A ⊆ ((W' + X) ∪ (K' + (K' ∪ J'))) + cost2Ball E Q b ∧
      NearFull A (cost2Ball E Q b) W' I' (d + Δ + 1) ∧
      NearFull A (cost2Ball E Q b) K' J' (d + Δ + 1) ∧
      ∀ x ∈ V, ∀ y ∈ V, N x y → ¬C x y → ∃ a ∈ A,
        a - (f x + f y) ∈ cost2Ball E Q b := by
  intro X W' K' I' J'
  let R := rectanglePairs W' K' J'
  have hsize : (X ∪ (Z ∪ S)).card ≤ (2 * (U.card + m) + 1) * q ^ 850 := by
    have hx : X.card ≤ V.card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    have hS : S.card ≤ 3 * U.card * (24 * Δ) :=
      hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv))
    have hsu := Nat.mul_le_mul_right U.card hd
    have hq := Nat.mul_le_mul_left (2 * (U.card + m) + 1) hΔ
    refine (card_union_le _ _).trans
      ((Nat.add_le_add hx (card_union_le _ _)).trans (le_trans ?_ hq))
    linarith only [hv, hz, hS, hd, hsu, Nat.zero_le (m * Δ)]
  have hcov' : A ⊆ (coreSumset X R ∪ (Z ∪ S)) + cost2Ball E P r := by
    intro a ha
    rcases hcov a ha with ⟨z, hz', he⟩ | ⟨u, hu, w, hw, huw, he⟩
    · exact mem_add.mpr ⟨z, mem_union_right _ (mem_union_left _ hz'),
        _, he, add_sub_cancel _ _⟩
    have ha' := (union_subset_union (Subset.rfl (s := coreSumset X R))
      (subset_union_right (s₁ := Z))) (hp u hu w hw huw)
    exact mem_add.mpr ⟨_, ha', _, he, add_sub_cancel _ _⟩
  obtain ⟨Q, b, hpq, hQ, hb, hb', hA⟩ := habs X (Z ∪ S) P r R (h.core f)
    hsize hP hr hr' hcov'
  have hwit' (x) (hx : x ∈ V) (y) (hy : y ∈ V) (hxy : N x y) (hC : ¬C x y) :
      ∃ a ∈ A, a - (f x + f y) ∈ cost2Ball E Q b := by
    obtain ⟨a, ha, hmem⟩ := hwit x hx y hy hxy hC
    exact ⟨a, ha, cost_increase zE hpq hb hmem⟩
  refine ⟨Q, b, hpq, hQ, hb, hb', h.reps f hf,
    hA.trans (add_subset_add (rectangle_centres _ _ _ _) Subset.rfl), ?_, ?_, hwit'⟩
  · have hw : W ⊆ V := by rw [← h.cover]; exact subset_union_left.trans subset_union_left
    have hi : I ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_left
    exact near_of_witnesses hi hw f Subset.rfl hc h.wing₁ hwit'
  · have hk : K ⊆ V := by rw [← h.cover]; exact subset_union_left.trans subset_union_right
    have hj : J ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_right
    exact near_of_witnesses hj hk f ((erase_subset _ _).trans (subset_insert _ _)) hc
      h.wing₂ hwit'

/-- Retain the actual graph, so a second choice of pivot can use the same set of
representatives and the same initial cover. -/
def PivotSource (A U E H X W K I J : Finset G) (Δ c q m : ℕ) (proper : Bool := true)
    (e : ℕ := 0) (inner : Bool := true) : Prop :=
  ∃ (V W₀ K₀ I₀ J₀ : Finset (Finset G)) (f : Finset G → G)
      (N C : Finset G → Finset G → Prop) (Z P : Finset G) (r : ℕ),
    let _ := Classical.decRel N
    let _ := Classical.decRel C
    X = insert 0 (V.image f) ∧ W = insert 0 (W₀.image f) ∧ K = (K₀.image f).erase 0 ∧
    I = (I₀.image f).erase 0 ∧ J = (J₀.image f).erase 0 ∧
    V.card ≤ U.card ∧ Set.InjOn f ↑V ∧ PivotParts V N (24 * Δ) W₀ I₀ K₀ J₀
      (if proper then W₀.card else 0) (if inner then K₀.card else 0) e ∧
    (∀ x ∈ V, ∀ y ∈ V, N x y → N y x) ∧
    (∀ x ∈ V, (nbhdIn V C x).card ≤ Δ) ∧
    (∑ x ∈ V, (nbhdIn V N x).card ≤ 2 * A.card + Δ * V.card) ∧
    (∀ x ∈ V, ∀ y ∈ V, N x y → ¬C x y → ∃ a ∈ A, a - (f x + f y) ∈ H) ∧
    ThreeWay V N (24 * Δ) ∧
    Z.card ≤ 1 + U.card + 11 * Δ * U.card ∧ P.card ≤ 300 * q * c ∧
    1 ≤ r ∧ r ≤ m ∧ cost2Ball E P r ⊆ H ∧
    (∀ a ∈ A, (∃ z ∈ Z, a - z ∈ cost2Ball E P r) ∨
      ∃ u ∈ V, ∃ v ∈ V, N u v ∧ a - (f u + f v) ∈ cost2Ball E P r) ∧
    ∀ x ∈ V, ∀ y ∈ V, N x y → ¬C x y →
      ∃ a ∈ A, a - (f x + f y) ∈ cost2Ball E P r

/-- A cover by actual occupied centres, with the missing pairs and the finite degree
inequalities measured before taking limits. -/
def Located (A U E : Finset G) (c q m Δ : ℕ) : Prop :=
  ∃ (P X W K I J : Finset G) (r : ℕ),
    let H := cost2Ball E P r
    P.card ≤ 900 * q * c ∧ 1 ≤ r ∧ r ≤ m ^ 362 ∧ X ⊆ U ∧
    RectParts X W K I J ∧ PivotCounts W K I J A.card U.card Δ ∧
    A ⊆ ((W + X) ∪ (K + (K ∪ J))) + H ∧
    NearFull A H W I (24 * Δ + Δ + 1) ∧ NearFull A H K J (24 * Δ + Δ + 1) ∧
    NearFull A H (insert 0 K) K (J.card + (24 * Δ + Δ + 1)) ∧
    PivotSource A U E H X W K I J Δ c q m
/-- Absorption gives a location for the parts of a peeled graph at the prescribed degree bound.
-/
theorem PeeledGraph.locate {A U E P : Finset G} {r Δ : ℕ} (zU : 0 ∈ U)
    (zE : 0 ∈ E) (hP : P.card ≤ 300 * q * c) (hr : 1 ≤ r) (hr' : r ≤ m)
    (hΔ : 100 * Δ ≤ q ^ 850) (hd : 1 ≤ Δ)
    (habs : Absorbs A E m (U.card + m) c q)
    (g : PeeledGraph A U (cost2Ball E P r) Δ) :
    Located A U E c q m Δ := by
  classical
  obtain ⟨V, f, Z, N, C, hv, hz, hf, hfu, _, hsym, hc, hsum, hthree, hcov, hwit⟩ := g
  obtain ⟨W, I, K, J, h⟩ := hthree.pivots hsym
  let X := insert 0 (V.image f)
  let W' := insert 0 (W.image f)
  let K' := (K.image f).erase 0
  let I' := (I.image f).erase 0
  let J' := (J.image f).erase 0
  obtain ⟨S, hs, hp⟩ := h.sparse_cover hsym f
  have hs' := hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right V.card
    (by decide : 2 ≤ 3)))
  obtain ⟨Q, b, hpq, hQ, hb, hb', hp', hA, hi, hj, hwit'⟩ :=
    h.frame.realize f hf hc zE hP hr hr' hΔ hd hv hz habs hcov hwit hs' hp
  have hX : X ⊆ U := insert_subset zU (image_subset_iff.mpr hfu)
  refine ⟨Q, X, W', K', I', J', b, hQ, hr.trans hb, hb', hX, hp',
    h.counts hsym f hf hv hsum, hA, hi, hj, h.internal_witnesses hd f hf hc hwit',
    V, W, K, I, J, f, N, C, Z, P, r, rfl, rfl, rfl, rfl, rfl, hv, hf, h, hsym, hc, hsum,
    hwit', hthree, hz, hP, hr, hr', cost_increase zE hpq hb, hcov, hwit⟩
/-- A marked graph admits a location with positive degree parameter `Δ` satisfying `100 * Δ ≤ q
^ 824`. -/
theorem MarkedGraph.locate {A U E : Finset G} {s : ℝ}
    (g : MarkedGraph A U E c (q ^ 3) q (q ^ 3)) (zU : 0 ∈ U) (zE : 0 ∈ E)
    (hcd : U.card ≤ c * q ^ 3) (hq : 7 * 15 ^ 6 ≤ q) (hs : (q : ℝ) ^ 50000 ≤ s)
    (habs : Absorbs A E (Nat.floor s) (U.card + Nat.floor s) c q) :
    ∃ Δ : ℕ, 1 ≤ Δ ∧ 100 * Δ ≤ q ^ 824 ∧ Located A U E c q (Nat.floor s) Δ := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqs := (pow_le_pow_right₀ hq' (by decide : 2000 ≤ 50000)).trans hs
  obtain ⟨P, hp, g'⟩ := g.peel
  obtain ⟨hc, hr⟩ := graph_thresholds hcd hq hqs
  refine ⟨_, by omega, conflict_budget hq,
    g'.locate zU zE (hp.trans hc) (by omega) (Nat.le_floor ?_)
      ((conflict_budget hq).trans (Nat.pow_le_pow_right (by omega) (by decide : 824 ≤ 850)))
      (by omega) habs⟩
  linarith only [hr, le_trans (by positivity) hs]

end Centres

section Dense

variable {α : Type*} [DecidableEq α]

/-- The first side has more than `4 * r` vertices. Each vertex outside `T` on that side
has more than `4 * r` neighbours on the second side. -/
def ManyNeighbours (adj : α → α → Prop) [DecidableRel adj] (r : ℝ)
    (T H D : Finset α) : Prop :=
  4 * r < H.card ∧ ∀ x ∈ H \ T, 4 * r < (nbhdIn D adj x).card

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The four expansion patterns used with the two rectangle price inequalities. The real
parameters are upper bounds so that the scale may absorb rounding errors. -/
def SmallExpansion (V F : Finset G) (s : ℝ) : Prop :=
  (V.card : ℝ) ≤ 3.281 * s ∨
  (∃ B ⊆ V, (B.card : ℝ) ≤ 1.091 * s ∧ V ⊆ (4 : ℕ) • B + F) ∨
  (∃ X J : Finset G, Disjoint X J ∧ X ∪ J ⊆ V ∧ V ⊆ X ∪ J ∪ (X + X + F) ∧
    2 * (X.card : ℝ) + J.card ≤ 3.281 * s) ∨
  (∃ W B : Finset G, Disjoint W B ∧ W ∪ B ⊆ V ∧
    V ⊆ W ∪ B ∪ ((2 : ℕ) • W + (W ∪ B) + F) ∧
    ∃ w k i j : ℝ, 0 ≤ w ∧ 0 ≤ k ∧ 0 ≤ i ∧ 0 ≤ j ∧
      (W.card : ℝ) ≤ (1.0001 * w + 0.0001) * s ∧
      (B.card : ℝ) ≤ (1.0001 * (k + j) + 0.0001) * s ∧
      3.28 ≤ w + k + i + j ∧ 1.09 ≤ w + k ∧
      w ^ 2 + k ^ 2 + w * i + k * j ≤ 2 ∧ 2 * w * i + k * (k + j) ≤ 2 ∧
      w * i + max w k * j ≤ 1)

/-- Four parts with the prescribed output pattern and a common exceptional set for their
occupied degrees. -/
def Expandable (A U E : Finset G) (s r : ℝ) : Prop :=
  let adj (a b : G) := (A ∩ ({a + b} + E)).Nonempty
  SmallExpansion U E s ∧
    ∃ W K I J T : Finset G, U = (W ∪ K) ∪ (I ∪ J) ∧ 0 ∈ W ∧
      Disjoint W K ∧ Disjoint I J ∧ Disjoint (W ∪ K) (I ∪ J) ∧
      A ⊆ ((W + U) ∪ (K + (K ∪ J))) + E ∧ (T.card : ℝ) ≤ r ∧
      ManyNeighbours adj r T W I ∧ ManyNeighbours adj r T I W
        ∧ ManyNeighbours adj r T K J ∧ ManyNeighbours adj r T J K

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {A H X W K I J : Finset G} {d : ℕ} {r : ℝ}

/-- One exceptional set of size at most `2 * d` suffices for both degree bounds. -/
lemma NearFull.many_neighbours (h : NearFull A H W I d)
    (hd : 4 * (d : ℝ) ≤ r) (hw : 8 * r < W.card) (hi : 8 * r < I.card) :
    let adj (x y : G) := (A ∩ ({x + y} + H)).Nonempty
    ∃ T : Finset G, T.card ≤ 2 * d ∧ ManyNeighbours adj r T W I ∧
      ManyNeighbours adj r T I W := by
  intro adj
  let M (D : Finset G) (x : G) := (D.filter fun y => ¬adj x y).card
  let T := W.filter fun x => I.card ≤ 2 * M I x
  have heq (D : Finset G) (x : G) :
      ((nbhdIn D adj x).card : ℝ) + (M D x : ℝ) = D.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := D) (adj x)
  have hr : 0 ≤ r := le_trans (by positivity) hd
  have ht : T.card ≤ 2 * d := by
    have hsum : ∑ x ∈ T, M I x = ∑ y ∈ I, M T y := by
      unfold M adj
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      rw [add_comm x y]
    have upper : ∑ y ∈ I, M T y ≤ I.card * d := by
      rw [← sum_const_nat (s := I) (m := d) (f := fun _ => d) (by intros; rfl)]
      exact sum_le_sum fun y hy =>
        (card_le_card (filter_subset_filter _ (filter_subset _ W))).trans (h y hy)
    have doub : T.card * I.card ≤ 2 * (I.card * d) := calc
      _ = ∑ _x ∈ T, I.card := by simp
      _ ≤ ∑ x ∈ T, 2 * M I x := sum_le_sum fun _ hx => (mem_filter.mp hx).2
      _ = 2 * ∑ y ∈ I, M T y := by rw [← mul_sum, hsum]
      _ ≤ _ := Nat.mul_le_mul_left 2 upper
    have hi' : 0 < I.card := by exact_mod_cast (show (0 : ℝ) < I.card by linarith)
    rw [mul_comm I.card d, ← mul_assoc] at doub
    exact Nat.le_of_mul_le_mul_right doub hi'
  refine ⟨T, ht, ⟨by linarith, ?_⟩, by linarith, ?_⟩
  · intro x hx
    obtain ⟨hx, hnot⟩ := mem_sdiff.mp hx
    have hm : 2 * M I x < I.card :=
      lt_of_not_ge (fun he => hnot (mem_filter.mpr ⟨hx, he⟩))
    have hm' : 2 * (M I x : ℝ) < I.card := by exact_mod_cast hm
    linarith only [heq I x, hi, hm']
  · intro x hx
    have hm : (M W x : ℝ) ≤ d := Nat.cast_le.mpr (h x (mem_sdiff.mp hx).1)
    linarith only [heq W x, hw, hm, hr, hd]
lemma RectParts.expand {s : ℝ} (h : RectParts X W K I J)
    (hcov : A ⊆ ((W + X) ∪ (K + (K ∪ J))) + H)
    (hu : NearFull A H W I d) (hv : NearFull A H K J d)
    (hd : 4 * (d : ℝ) ≤ r)
    (hw : 8 * r < W.card) (hi : 8 * r < I.card) (hk : 8 * r < K.card) (hj : 8 * r < J.card)
    (he : SmallExpansion X H s) : Expandable A X H s r := by
  obtain ⟨S, hs, hw', hi'⟩ := hu.many_neighbours hd hw hi
  obtain ⟨T, ht, hk', hj'⟩ := hv.many_neighbours hd hk hj
  have hst : (S ∪ T).card ≤ 4 * d := by
    exact (card_union_le _ _).trans (by omega)
  have mono {B U Y Z : Finset G} {adj : G → G → Prop} [DecidableRel adj]
      (hm : ManyNeighbours adj r B Y Z) (hb : B ⊆ U) : ManyNeighbours adj r U Y Z :=
    ⟨hm.1, fun x hx => hm.2 x (sdiff_subset_sdiff Subset.rfl hb hx)⟩
  exact ⟨he, W, K, I, J, S ∪ T, h.cover, h.zero, h.wk, h.ij, h.cross, hcov,
    le_trans (by exact_mod_cast hst) hd, mono hw' subset_union_left, mono hi' subset_union_left,
    mono hk' subset_union_right, mono hj' subset_union_right⟩

/-- The remaining alternatives on the actual representatives. -/
def Residual (A U E : Finset G) (s ζ : ℝ) (c q : ℕ) : Prop :=
  ∃ (P X W K I J : Finset G) (b Δ : ℕ),
    let H := cost2Ball E P b
    let d := 24 * Δ + Δ + 1
    P.card ≤ 900 * q * c ∧ 1 ≤ b ∧ b ≤ (Nat.floor s) ^ 362 ∧
    1 ≤ Δ ∧ 100 * Δ ≤ q ^ 824 ∧ 4 * (d : ℝ) ≤ ζ * s ∧
    X ⊆ U ∧ RectParts X W K I J ∧ PivotCounts W K I J A.card U.card Δ ∧
    A ⊆ ((W + X) ∪ (K + (K ∪ J))) + H ∧ NearFull A H W I d ∧ NearFull A H K J d ∧
    NearFull A H (insert 0 K) K (J.card + d) ∧
    PivotSource A U E H X W K I J Δ c q (Nat.floor s) ∧
    ((W.card : ℝ) ≤ 8 * (ζ * s) ∨ (I.card : ℝ) ≤ 8 * (ζ * s) ∨
      (K.card : ℝ) ≤ 8 * (ζ * s) ∨ (J.card : ℝ) ≤ 8 * (ζ * s) ∨
        ¬SmallExpansion X H s)

/-- The exclusion of expansions gives a residual cover of the marked alphabet. -/
theorem MarkedGraph.residual {s ζ : ℝ} {U E : Finset G} {D : ℕ}
    (g : MarkedGraph A U E c (q ^ 3) q (q ^ 3)) (zU : 0 ∈ U) (zE : 0 ∈ E)
    (hcd : U.card ≤ c * q ^ 3) (hq : 7 * 15 ^ 6 ≤ q) (hs : (q : ℝ) ^ 50000 ≤ s)
    (habs : Absorbs A E (Nat.floor s) (U.card + Nat.floor s) c q)
    (hsym : -E = E) (hD : 363 ≤ D) (hζ : 0 < ζ) (hζ' : 1 / ζ ≤ q)
    (hbad : ∀ (X H P : Finset G) (r : ℕ), X ⊆ U → 0 ∈ H → -H = H →
      P.card ≤ 900 * q * c → 500 * r + 500 ≤ testRadius s D →
      H ⊆ cost2Ball E P r → ¬Expandable A X H s (ζ * s)) : Residual A U E s ζ c q := by
  obtain ⟨Δ, hΔ, hu, P, X, W, K, I, J, b, hp, hb, hb', hx, h, hcnt, hcov, hi, hj, inn, src⟩ :=
    g.locate zU zE hcd hq hs habs
  have ht := hu.trans (Nat.pow_le_pow_right (by omega) (by decide : 824 ≤ 850))
  have hq2 : 2 ≤ q := by omega
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hm : 2 ≤ Nat.floor s := Nat.le_floor (le_trans
    (by exact_mod_cast hq2) ((le_self_pow₀ hq' (by decide)).trans hs))
  have hd : 4 * ((24 * Δ + Δ + 1 : ℕ) : ℝ) ≤ ζ * s := calc
    _ ≤ 2 * (q : ℝ) ^ 850 := by
      exact_mod_cast (show 4 * (24 * Δ + Δ + 1) ≤ 2 * q ^ 850 by omega)
    _ ≤ (q : ℝ) ^ 851 := by
      rw [pow_succ' (q : ℝ) 850]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq2) (by positivity)
    _ ≤ ζ * ((q : ℝ) * (q : ℝ) ^ 851) := by
      rw [← mul_assoc, mul_comm ζ]
      exact le_mul_of_one_le_left (by positivity) ((div_le_iff₀ hζ).mp hζ')
    _ ≤ ζ * s := by
      rw [← pow_succ']
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq' (by decide)).trans hs) hζ.le
  refine ⟨P, X, W, K, I, J, b, Δ, hp, hb, hb', hΔ, hu, hd, hx, h, hcnt,
    hcov, hi, hj, inn, src, ?_⟩
  by_contra! hall
  obtain ⟨hw, hi', hk, hj', he⟩ := hall
  have hr : 500 * b + 500 ≤ testRadius s D :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 500 hb') _) (absorption_radius hD hm)
  have hsym' (x) (hx : x ∈ E) : -x ∈ E := by rw [← hsym]; exact neg_mem_neg hx
  apply hbad X _ P b hx (zero_mem_cost2Ball zE P b) (neg_cost2Ball hsym' b) hp hr Subset.rfl
  exact h.expand hcov hi hj hd hw hi' hk hj' he

end Dense

section Widths

variable {G : Type}
  {W K I J X U A : Finset G} {ζ s : ℝ} {Δ : ℕ}

/-- Normalizing by a slightly larger scale absorbs the error terms in all three degree
inequalities. -/
structure NormalizedDegrees (W K I J : Finset G) (s w k i j : ℝ) : Prop where
  nw : 0 ≤ w
  nk : 0 ≤ k
  ni : 0 ≤ i
  nj : 0 ≤ j
  highW : (W.card : ℝ) ≤ w * (1.0001 * s) + 1
  highK : (K.card : ℝ) ≤ k * (1.0001 * s)
  lowI : i * (1.0001 * s) ≤ I.card + 1
  highI : (I.card : ℝ) ≤ i * (1.0001 * s)
  highJ : (J.card : ℝ) ≤ j * (1.0001 * s)
  degree : w ^ 2 + k ^ 2 + w * i + k * j ≤ 2
  inner : 2 * w * i + k * (k + j) ≤ 2
  independent : w * i + max w k * j ≤ 1

lemma PivotCounts.normalized (h : PivotCounts W K I J A.card U.card Δ)
    (hs : 0 < s) (ha : (A.card : ℝ) = s ^ 2)
    (hΔ : 4 * ((24 * Δ + Δ + 1 : ℕ) : ℝ) ≤ ζ * s)
    (hU : ζ * U.card ≤ s / 1000000) :
    ∃ w k i j, NormalizedDegrees W K I J s w k i j := by
  obtain ⟨w, k, i, j, hu, _, hw, hk, _, hi, hi', hj, _, hg, he, hc⟩ := h
  let L := 1.0001 * s
  have hL : 0 < L := by unfold L; positivity
  have hcardΔ_le : (Δ : ℝ) * U.card ≤ s ^ 2 / 1000000 := by
    push_cast at hΔ
    have hΔ' : (Δ : ℝ) ≤ ζ * s := by linarith [Nat.cast_nonneg (α := ℝ) Δ]
    linarith only [mul_le_mul_of_nonneg_right hΔ' (Nat.cast_nonneg (α := ℝ) U.card),
      mul_le_mul_of_nonneg_right hU hs.le]
  have hcap : ((2 * A.card + Δ * U.card + 24 * Δ * (2 * i + j) : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
    have hiu : 2 * (i : ℝ) + j ≤ 2 * U.card := by
      exact_mod_cast (show 2 * i + j ≤ 2 * U.card by omega)
    push_cast
    unfold L
    linarith only [ha, hcardΔ_le, sq_nonneg s,
      mul_le_mul_of_nonneg_left hiu (Nat.cast_nonneg (α := ℝ) Δ)]
  have dg := le_trans (Nat.cast_le (α := ℝ) |>.mpr
    (hg.trans (Nat.le_add_right _ (24 * Δ * (2 * i + j))))) hcap
  have de := le_trans (Nat.cast_le (α := ℝ) |>.mpr
    (he.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (24 * Δ) (by omega : i ≤ 2 * i + j)) _)))
    hcap
  have dc := (Nat.cast_le.mpr hc).trans hcap
  push_cast at dg de dc
  refine ⟨w / L, k / L, i / L, j / L, by positivity, by positivity, by positivity,
    by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hL.ne']
    exact_mod_cast hw
  · rw [div_mul_cancel₀ _ hL.ne']
    exact_mod_cast hk
  · rw [div_mul_cancel₀ _ hL.ne']
    exact_mod_cast hi'
  · rw [div_mul_cancel₀ _ hL.ne']
    exact_mod_cast hi
  · rw [div_mul_cancel₀ _ hL.ne']
    exact_mod_cast hj
  · field_simp
    linarith only [dg]
  · field_simp
    linarith only [de]
  · rw [max_div_div_right hL.le]
    field_simp
    linarith only [dc]

variable [AddCommGroup G] [DecidableEq G] {F Y Z : Finset G} {w k i j r : ℝ}

/-- If the other wing Z is mostly covered by two core letters, put the exceptions into the base
before testing the wing Y. -/
def WingFailure (B Y Z F : Finset G) (r : ℝ) : Prop :=
  let T := Z \ (B + B + F)
  (T.card : ℝ) ≤ 8 * r ∧ 8 * r < (Y \ ((4 : ℕ) • (B ∪ T) + F)).card

lemma small_wing {B : Finset G} (he : X = B ∪ (Y ∪ Z))
    (hz : 0 ∈ B) (zf : 0 ∈ F) (hc : (B.card : ℝ) ≤ 1.0905 * s)
    (hr : r ≤ s / 1000000) (no : ¬SmallExpansion X F s)
    (hZ : ((Z \ (B + B + F)).card : ℝ) ≤ 8 * r) :
    WingFailure B Y Z F r := by
  let T := Z \ (B + B + F)
  let L := B ∪ T
  let D := Y \ ((4 : ℕ) • L + F)
  let M := L ∪ D
  have hl : L ⊆ X := by
    rw [he]
    exact union_subset subset_union_left (sdiff_subset.trans
      (subset_union_right.trans subset_union_right))
  have hm : M ⊆ X := by
    refine union_subset hl (sdiff_subset.trans ?_)
    rw [he]
    exact subset_union_left.trans subset_union_right
  have z : 0 ∈ M := mem_union_left _ (mem_union_left _ hz)
  have short : M ⊆ (4 : ℕ) • M + F := by
    intro x hx
    have h : x ∈ (4 : ℕ) • M :=
      nsmul_subset_nsmul Subset.rfl z (by decide : 1 ≤ 4) (by simpa)
    simpa using add_mem_add h zf
  refine ⟨hZ, ?_⟩
  apply lt_of_not_ge
  intro hD
  change (D.card : ℝ) ≤ _ at hD
  change (T.card : ℝ) ≤ _ at hZ
  have hcount : (M.card : ℝ) ≤ B.card + (T.card : ℝ) + D.card := by
    exact_mod_cast (card_union_le L D).trans (Nat.add_le_add_right (card_union_le B T) _)
  apply no
  refine Or.inr (Or.inl ⟨M, hm, by linarith only [hcount, hZ, hD, hr, hc], ?_⟩)
  intro x hx
  rw [he] at hx
  rcases mem_union.mp hx with hb | hy
  · exact short (mem_union_left _ (mem_union_left _ hb))
  rcases mem_union.mp hy with hy | hx
  · by_cases h : x ∈ (4 : ℕ) • L + F
    · exact add_subset_add (nsmul_subset_nsmul subset_union_left z le_rfl) Subset.rfl h
    exact short (mem_union_right _ (mem_sdiff.mpr ⟨hy, h⟩))
  by_cases h : x ∈ B + B + F
  · rw [← two_smul ℕ B] at h
    exact add_subset_add (nsmul_subset_nsmul (subset_union_left.trans subset_union_left) z
      (by decide : 2 ≤ 4)) Subset.rfl h
  exact short (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩)))

/-- The two possible width ranges when one wing has few letters outside the doubled core. -/
lemma NormalizedDegrees.width_alternative (h : NormalizedDegrees W K I J s w k i j)
    (hp : RectParts X W K I J) (zf : 0 ∈ F)
    (hs : 0 < s) (hr : r ≤ s / 1000000) (hr_one : 1 ≤ r)
    (no : ¬SmallExpansion X F s)
    (ha : ((I \ ((W ∪ K) + (W ∪ K) + F)).card : ℝ) ≤ 8 * r ∨
      ((J \ ((W ∪ K) + (W ∪ K) + F)).card : ℝ) ≤ 8 * r)
    (price : 3.28 ≤ w + k + i + j → 1.09 ≤ w + k →
      w < 0.323 ∧ 0.98 ≤ i ∧ k + j ≤ 2.30 - 2.13 * w ∧
        4 * w + 3 * j < 3.28 ∧ 2 * (w + k) + j < 3.28) :
    let B := W ∪ K
    (((B.card : ℝ) ≤ 1.0905 * s ∧
      (WingFailure B I J F r ∨ WingFailure B J I F r)) ∨
     (1.0905 * s < B.card ∧ (W.card : ℝ) < 0.324 * s ∧ 0.98 * s ≤ I.card ∧
      (K.card : ℝ) + J.card + 2.13 * W.card ≤ 2.301 * s ∧
      4 * (W.card : ℝ) + 3 * J.card ≤ 3.281 * s ∧
      8 * r < (I \ (B + B + F)).card ∧
      8 * r < (I \ ((2 : ℕ) • W + (W ∪ (K ∪ J)) + F)).card ∧
      ((J \ (B + B + F)).card : ℝ) ≤ 8 * r)) := by
  intro B
  have hB : B ⊆ X := by rw [hp.cover]; exact subset_union_left
  have zB : (0 : G) ∈ B := mem_union_left _ hp.zero
  have hi : I ⊆ X := by rw [hp.cover]; exact subset_union_left.trans subset_union_right
  have hj : J ⊆ X := by rw [hp.cover]; exact subset_union_right.trans subset_union_right
  by_cases hc : (B.card : ℝ) ≤ 1.0905 * s
  · refine Or.inl ⟨hc, ?_⟩
    rcases ha with ha | ha
    · exact Or.inr (small_wing (show X = B ∪ (J ∪ I) by rw [union_comm J, hp.cover])
        zB zf hc hr no ha)
    exact Or.inl (small_wing hp.cover zB zf hc hr no ha)
  have wide := lt_of_not_ge hc
  have bc : (B.card : ℝ) ≤ W.card + (K.card : ℝ) := by exact_mod_cast card_union_le W K
  have xc : (X.card : ℝ) ≤ B.card + ((I.card : ℝ) + J.card) := by
    rw [hp.cover]
    exact_mod_cast (card_union_le B (I ∪ J)).trans (Nat.add_le_add_left (card_union_le I J) _)
  have hx : 3.281 * s < X.card := lt_of_not_ge fun h => no (Or.inl h)
  have hn : 3.28 ≤ w + k + i + j := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [xc, bc, hx, h.highW, h.highK, h.highI, h.highJ, hr_one, hr, hs]
  have hcore : 1.09 ≤ w + k := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [wide, bc, h.highW, h.highK, hr_one, hr, hs]
  obtain ⟨hw, hi', hkj, hwj, hpair⟩ := price hn hcore
  have hw' : (W.card : ℝ) < 0.324 * s := by
    linarith only [h.highW, mul_lt_mul_of_pos_right hw hs, hr_one, hr, hs]
  have hi'' : 0.98 * s ≤ I.card := by
    linarith only [h.lowI, mul_le_mul_of_nonneg_right hi' hs.le, hr_one, hr, hs]
  have hkj' : (K.card : ℝ) + J.card + 2.13 * W.card ≤ 2.301 * s := by
    linarith only [h.highK, h.highJ, h.highW, mul_le_mul_of_nonneg_right hkj hs.le, hr_one, hr, hs]
  have hwj' : 4 * (W.card : ℝ) + 3 * J.card ≤ 3.281 * s := by
    linarith only [h.highW, h.highJ, mul_lt_mul_of_pos_right hwj hs, hr_one, hr, hs]
  have hard : 8 * r < (I \ (B + B + F)).card := by
    let T := I \ (B + B + F)
    apply lt_of_not_ge
    intro ht
    have hsub : J ∪ T ⊆ I ∪ J :=
      union_subset subset_union_right (sdiff_subset.trans subset_union_left)
    have hjt : ((J ∪ T).card : ℝ) ≤ J.card + (T.card :
      ℝ) := by exact_mod_cast card_union_le J T
    change (T.card : ℝ) ≤ _ at ht
    apply no
    refine Or.inr (Or.inr (Or.inl ⟨B, J ∪ T, hp.cross.mono_right hsub,
      union_subset hB (union_subset hj (sdiff_subset.trans hi)), ?_, ?_⟩))
    · intro x hx
      rw [hp.cover] at hx
      by_cases e : x ∈ B + B + F
      · exact mem_union_right _ e
      apply mem_union_left
      rcases mem_union.mp hx with h | h
      · exact mem_union_left _ h
      apply mem_union_right
      rcases mem_union.mp h with h | h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h, e⟩)
      exact mem_union_left _ h
    linarith only [bc, hjt, ht, h.highW, h.highK, h.highJ,
      mul_lt_mul_of_pos_right hpair hs, hr_one, hr, hs]
  refine Or.inr ⟨wide, hw', hi'', hkj', hwj', hard, ?_, ha.resolve_left hard.not_ge⟩
  let T := I \ ((2 : ℕ) • W + (W ∪ (K ∪ J)) + F)
  let L := (K ∪ J) ∪ T
  apply lt_of_not_ge
  intro ht
  change (T.card : ℝ) ≤ _ at ht
  have hl : (L.card : ℝ) ≤ K.card + (J.card : ℝ) + T.card := by
    exact_mod_cast (card_union_le (K ∪ J) T).trans (Nat.add_le_add_right (card_union_le K J) _)
  have wd := hp.cross.mono_left (subset_union_left (s₂ := K))
  have hd : Disjoint W L :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨hp.wk, wd.mono_right subset_union_right⟩,
      wd.mono_right (sdiff_subset.trans subset_union_left)⟩
  have hb : W ∪ L ⊆ X := union_subset (subset_union_left.trans hB)
    (union_subset (union_subset (subset_union_right.trans hB) hj) (sdiff_subset.trans hi))
  apply no
  refine Or.inr (Or.inr (Or.inr ⟨W, L, hd, hb, ?_, w, k, i, j, h.nw, h.nk, h.ni, h.nj,
    ?_, ?_, hn, hcore, h.degree, h.inner, h.independent⟩))
  · intro x hx
    rw [hp.cover] at hx
    by_cases e : x ∈ (2 : ℕ) • W + (W ∪ (K ∪ J)) + F
    · exact mem_union_right _ (add_subset_add
        (add_subset_add Subset.rfl (union_subset_union Subset.rfl subset_union_left)) Subset.rfl e)
    apply mem_union_left
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with h | h
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_union_left _ (mem_union_left _ h))
    rcases mem_union.mp h with h | h
    · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h, e⟩))
    exact mem_union_right _ (mem_union_left _ (mem_union_right _ h))
  · linarith only [h.highW, hr_one, hr, hs]
  linarith only [hl, h.highK, h.highJ, ht, hr, hs]

end Widths

end TripleSums
