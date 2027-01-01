/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.RectangleMatching
public import TripleSums.RelativeCompression
import all TripleSums.Paths
import all TripleSums.RectangleMatching

/-!
Section 6 counts letters that survive a change of alphabet. We control the cost of projecting a
rectangle and combine the bounds on its two degrees.
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]
  {A W R V S D₀ D₁ P Q E F : Finset G} {n m r₀ r₁ : ℕ} {δ a : ℝ}
  {rule step : G → Multiset G}

/-- Weight of an individual generator of one of the original error pools. -/
noncomputable def basePrice (a δ : ℝ) (r : ℕ) := a * δ / (2 * ((r : ℝ) + 1))

lemma basePrice_bounds (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (r : ℕ) :
    0 < basePrice a δ r ∧ basePrice a δ r ≤ 1 ∧
      (r : ℝ) * basePrice a δ r ≤ a * δ / 2 := by
  have ht := mul_le_of_le_one_right ha.le hδ'
  have hr := Nat.cast_nonneg (α := ℝ) r
  unfold basePrice
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_pos ha hδ]

omit [DecidableEq G] [Finite G] in
lemma Liftable.weaken {ι : Type*} [Fintype ι] {p : ι → ℝ} {m k : ι → Prop}
    {v : (ι → ℤ) →ₗ[ℤ] G} (h : Liftable v p m δ E) (hsub : ∀ i, k i → m i)
    (hle : δ ≤ a) : Liftable v p k a E := by
  intro x hx
  obtain ⟨e, he, hfst, hsnd⟩ := h x hx
  exact ⟨e, he, fun i hi => hfst i (hsub i hi), fun l z hl hl' hz =>
    (hsnd l z hl hl' hz).trans hle⟩

/-- Price a closed box after two stages of substitution. P consists of the new marks at the
first stage, Q of the marks at the second. -/
theorem projection_box {U : Fin 3 → Finset G}
    (hne : ∀ j, (U j).Nonempty) (hu : ClosedBox U)
    (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hn : 3 * (n : ℝ) * a ≤ δ) (x : Fin 3 → G) :
    let E := signedBall r₀ D₀ + signedBall r₁ D₁
    let H := cost2Ball (signedBall 1 W + E) P n
    let c : ℝ := 6 * (3 * ((m : ℝ) + 1))
    MixedRules W R E rule → ProjectedRules V S H step →
    (∀ i, U i ⊆ {x i} + cost2Ball (signedBall 1 V + H) Q m) →
    ((Nat.card G).minFac : ℝ) * (basePrice a δ r₀ ^ D₀.card *
      (basePrice a δ r₁ ^ D₁.card * a ^ P.card)) ≤
      (∏ y ∈ W, letterCost R rule (c / a) δ y) *
      (∏ z ∈ V, letterCost S step c δ z) * c ^ (D₀.card + (D₁.card +
        (P.card + Q.card))) := by
  intro E H c old new cover
  let κ := ↥D₀ ⊕ ↥D₁ ⊕ ↥P ⊕ ↥Q
  let _ : DecidableEq κ := inferInstanceAs (DecidableEq (↥D₀ ⊕ ↥D₁ ⊕ ↥P ⊕ ↥Q))
  let τ := ↥W ⊕ ↥V ⊕ κ
  let g : τ → G := Sum.elim Subtype.val (Sum.elim Subtype.val
    (Sum.elim Subtype.val (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val))))
  let v : (τ → ℤ) →ₗ[ℤ] G :=
    { toFun := fun u => ∑ i, u i • g i
      map_add' := fun a b => by simp only [Pi.add_apply, add_zsmul, sum_add_distrib]
      map_smul' := fun a b => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_zsmul, Finset.smul_sum, RingHom.id_apply] }
  have hv (i : τ) : v (Pi.single i 1) = g i := by simp [v, Pi.single_apply, ite_smul]
  let p : κ → ℝ := Sum.elim (fun _ => basePrice a δ r₀)
    (Sum.elim (fun _ => basePrice a δ r₁) (Sum.elim (fun _ => a) (fun _ => 1)))
  let q : τ → ℝ := Sum.elim (fun _ => a) (Sum.elim (fun _ => 1) p)
  let both : τ → Prop := Sum.elim (fun _ => True)
    (Sum.elim (fun _ => True) (fun _ => False))
  let second : τ → Prop := Sum.elim (fun _ => False)
    (Sum.elim (fun _ => True) (fun _ => False))
  obtain ⟨hp₀, hu₀, ht₀⟩ := basePrice_bounds ha ha' hδ hδ' r₀
  obtain ⟨hp₁, hu₁, ht₁⟩ := basePrice_bounds ha ha' hδ hδ' r₁
  have hp (i) : 0 < p i ∧ p i ≤ 1 := by
    rcases i with i | i | i | i
    · exact ⟨hp₀, hu₀⟩
    · exact ⟨hp₁, hu₁⟩
    · exact ⟨ha, ha'⟩
    exact ⟨one_pos, le_rfl⟩
  have hbase : Liftable v q both (a * δ / 2) (signedBall r₀ D₀) :=
    liftable_ball _ _ (by positivity) fun y hy =>
      ⟨.inr (.inr (.inl ⟨y, hy⟩)), hv _, id, hp₀, ht₀⟩
  have hfst : Liftable v q both (a * δ / 2) (signedBall r₁ D₁) :=
    liftable_ball _ _ (by positivity) fun y hy =>
      ⟨.inr (.inr (.inr (.inl ⟨y, hy⟩))), hv _, id, hp₁, ht₁⟩
  have he : Liftable v q both (a * δ) E := by simpa [E] using hbase.add hfst
  have hW : Liftable v q second a (signedBall 1 W) :=
    liftable_ball _ _ ha.le fun y hy =>
      ⟨.inl ⟨y, hy⟩, hv _, id, ha, by change (↑(1 : ℕ) : ℝ) * a ≤ a; simp⟩
  have hP : Liftable v q second (n * a) (signedBall n P) :=
    liftable_ball _ _ (by positivity) fun y hy =>
      ⟨.inr (.inr (.inr (.inr (.inl ⟨y, hy⟩)))), hv _, id, ha, le_rfl⟩
  have he' : Liftable v q second a E := by
    refine he.weaken ?_ (mul_le_of_le_one_right ha.le hδ')
    rintro (i | i | i) <;> simp [both, second]
  have hH : Liftable v q second δ H :=
    (((hW.add he').smul n).add hP).weaken (fun _ => id) (by linarith only [hn])
  have hV : Liftable v q (fun _ => False) 1 (signedBall 1 V) :=
    liftable_ball _ _ zero_le_one fun y hy =>
      ⟨.inr (.inl ⟨y, hy⟩), hv _, id, one_pos, by
        change (↑(1 : ℕ) : ℝ) * 1 ≤ 1
        simp⟩
  have hQ : Liftable v q (fun _ => False) m (signedBall m Q) :=
    liftable_ball _ _ (by positivity) fun y hy =>
      ⟨.inr (.inr (.inr (.inr (.inr ⟨y, hy⟩)))), hv _, id, one_pos, (mul_one _).le⟩
  have hH' : Liftable v q (fun _ => False) 1 H :=
    hH.weaken (fun _ h => h.elim) hδ'
  have h := mixed_box_price hne hu v (fun i => hv (.inl i)) (fun i => hv (.inr (.inl i)))
    p hp (show 2 ≤ 3 * ((m : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) m])
    ha ha' hδ hδ' old new x cover
  have e := h (fun y hy => by
    obtain ⟨e, he, hfst, hsnd⟩ := he _ hy
    exact ⟨e, he, fun i => hfst (.inl i) trivial, fun i => hfst (.inr (.inl i)) trivial, hsnd⟩)
    (fun y hy => by
      obtain ⟨e, he, hfst, hsnd⟩ := hH _ hy
      exact ⟨e, he, fun i => hfst (.inr (.inl i)) trivial, hsnd⟩)
    ((((hV.add hH').smul m).add hQ).weaken (fun _ => id) (by linarith))
  simpa only [κ, p, c, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ,
    Fintype.card_sum, Fintype.card_coe, one_pow, mul_one] using e

/-- Price of the non-root letters, allowing different rule lengths. -/
noncomputable def ruleCost (W R : Finset G) (rule : G → Multiset G) (δ : ℝ) :=
  ∑ x ∈ W \ R, Real.log ((rule x).card + δ)

omit [Finite G] [AddCommGroup G] in
lemma letterCost_product {c : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) :
    0 < ∏ y ∈ W, letterCost R rule c δ y ∧
    Real.log (∏ y ∈ W, letterCost R rule c δ y) ≤ ruleCost W R rule δ +
      R.card * Real.log c := by
  have hc' := zero_lt_one.trans_le hc
  have pos (y) : 0 < letterCost R rule c δ y := by unfold letterCost; split <;> positivity
  refine ⟨prod_pos (fun y _ => pos y), ?_⟩
  rw [Real.log_prod (fun y _ => (pos y).ne'), ← sum_inter_add_sum_sdiff W R, add_comm]
  refine add_le_add (le_of_eq (sum_congr rfl ?_)) ?_
  · intro x hx
    simp [letterCost, (mem_sdiff.mp hx).2]
  have he : ∑ y ∈ W ∩ R, Real.log (letterCost R rule c δ y) =
      (W ∩ R).card * Real.log c := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ hy => by simp [letterCost, (mem_inter.mp hy).2]
  rw [he]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right))
    (Real.log_nonneg hc)

/-- The projection bounds the logarithm of the least prime factor with separate costs for the
two error sets. -/
theorem projection_log {U : Fin 3 → Finset G}
    (hne : ∀ j, (U j).Nonempty) (hu : ClosedBox U)
    (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hn : 3 * (n : ℝ) * a ≤ δ) (x : Fin 3 → G) :
    let E := signedBall r₀ D₀ + signedBall r₁ D₁
    let H := cost2Ball (signedBall 1 W + E) P n
    let c : ℝ := 6 * (3 * ((m : ℝ) + 1))
    MixedRules W R E rule → ProjectedRules V S H step →
    (∀ i, U i ⊆ {x i} + cost2Ball (signedBall 1 V + H) Q m) →
    Real.log ((Nat.card G).minFac : ℝ) ≤ ruleCost W R rule δ + ruleCost V S step δ +
      (R.card + ((D₀.card : ℝ) + (D₁.card + (P.card : ℝ)))) *
        (Real.log c - Real.log a + Real.log 2 - Real.log δ) +
      (S.card + (Q.card : ℝ)) * Real.log c +
      D₀.card * Real.log (1 + (r₀ : ℝ)) + D₁.card * Real.log (1 + (r₁ : ℝ)) := by
  intro E H c old new cover
  have hprice := projection_box hne hu ha ha' hδ hδ' hn x old new cover
  have hP : (0 : ℝ) < (Nat.card G).minFac := by exact_mod_cast Nat.minFac_pos _
  have hc : 1 ≤ c := by unfold c; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc' := zero_lt_one.trans_le hc
  have he := (one_le_div ha).mpr (ha'.trans hc)
  obtain ⟨ho, ho'⟩ := letterCost_product (W := W) (R := R) (rule := rule) he hδ
  obtain ⟨hv, hv'⟩ := letterCost_product (W := V) (R := S) (rule := step) hc hδ
  have hp₀ := (basePrice_bounds ha ha' hδ hδ' r₀).1
  have hp₁ := (basePrice_bounds ha ha' hδ hδ' r₁).1
  have le := Real.log_le_log (by positivity) hprice
  have logp (r : ℕ) : Real.log (basePrice a δ r) =
      Real.log a + Real.log δ - (Real.log 2 + Real.log (1 + (r : ℝ))) := by
    unfold basePrice
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul ha.ne' hδ.ne',
      Real.log_mul (by norm_num) (by positivity), add_comm (r : ℝ)]
  change Real.log _ ≤ Real.log ((_ * _) * c ^ _) at le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (mul_pos ho hv).ne' (by positivity),
    Real.log_mul ho.ne' hv.ne', Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    logp, logp] at le
  rw [Real.log_div hc'.ne' ha.ne'] at ho'
  push_cast at le
  have hloglog_nn : 0 ≤ Real.log 2 - Real.log δ :=
    sub_nonneg.mpr (Real.log_le_log hδ (by linarith))
  linarith only [le, ho', hv', mul_nonneg (Nat.cast_nonneg (α := ℝ) R.card) hloglog_nn,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) P.card) hloglog_nn]

/-- A first alphabet W and a second alphabet V with a cover by V plus a list of singles. The
logarithmic cost uses the actual rule lengths. -/
theorem projection_compression {c d q f L : ℕ} {Y : Finset G}
    (hne : A.Nonempty) (hu : Uniform A 3 2)
    (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hn : 3 * (n : ℝ) * a ≤ δ)
    (hc : 0 < c) (hd : 0 < d)
    (hy : Y.card + 1 ≤ c * d) (hq : (Y.card + 1) ^ 11 * d ^ 7 < 4 ^ q)
    (hl : 4 * (7 * (2 * (7 * d ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d ^ 6) + 1) ^ 5 + 1) ≤ L)
    (hf : 7 ^ f * Y.card ≤ 8 ^ f * L) :
    let E := signedBall r₀ D₀ + signedBall r₁ D₁
    let H := cost2Ball (signedBall 1 W + E) P n
    let K : ℝ := 6 * (3 * ((1000 : ℝ) ^ f + 2))
    MixedRules W R E rule → ProjectedRules V S H step → (A ⊆ V + Y + H ∨
      ∃ (U : Fin 3 → Finset G) (x : Fin 3 → G), (∀ i, (U i).Nonempty) ∧
        (∀ i, U i ⊆ {x i} + H) ∧ ClosedBox U) →
    Real.log ((Nat.card G).minFac : ℝ) ≤ ruleCost W R rule δ + ruleCost V S step δ +
      (R.card + ((D₀.card : ℝ) + (D₁.card + (P.card : ℝ)))) *
        (Real.log K - Real.log a + Real.log 2 - Real.log δ) +
      (S.card + ((f * (26 * q * c) + L : ℕ) : ℝ)) * Real.log K +
      D₀.card * Real.log (1 + (r₀ : ℝ)) + D₁.card * Real.log (1 + (r₁ : ℝ)) := by
  intro E H K old new cover
  have ze : 0 ∈ signedBall 1 W + E := by
    unfold E
    simpa using add_mem_add (zero_mem_radius_ball 1 W)
      (add_mem_add (zero_mem_radius_ball r₀ D₀) (zero_mem_radius_ball r₁ D₁))
  have sym (x) (hx : x ∈ signedBall 1 W + E) : -x ∈ signedBall 1 W + E := by
    obtain ⟨w, hw, y, hy, rfl⟩ := mem_add.mp hx
    obtain ⟨u, hfst, v, hsnd, rfl⟩ := mem_add.mp hy
    rw [neg_add, neg_add]
    exact add_mem_add (neg_mem_radius_ball hw)
      (add_mem_add (neg_mem_radius_ball hfst) (neg_mem_radius_ball hsnd))
  have zh : 0 ∈ signedBall 1 V + H := by
    simpa using add_mem_add (zero_mem_radius_ball 1 V) (zero_mem_cost2Ball ze P n)
  have neg (x) (hx : x ∈ signedBall 1 V + H) : -x ∈ signedBall 1 V + H := by
    obtain ⟨w, hw, y, hy, rfl⟩ := mem_add.mp hx
    rw [neg_add]
    have hh : -H = H := neg_cost2Ball sym _
    exact add_mem_add (neg_mem_radius_ball hw) (hh ▸ neg_mem_neg hy : -y ∈ H)
  have data : ∃ (Q : Finset G) (m : ℕ) (U : Fin 3 → Finset G) (x : Fin 3 → G),
      Q.card ≤ f * (26 * q * c) + L ∧ m ≤ 1000 ^ f + 1 ∧
      (∀ i, (U i).Nonempty) ∧
      (∀ i, U i ⊆ {x i} + cost2Ball (signedBall 1 V + H) Q m) ∧ ClosedBox U := by
    rcases cover with cover | ⟨U, x, h, hsub, hbox⟩
    · have hcov : A ⊆ Y + (signedBall 1 V + H) := by
        rw [add_comm V, add_assoc] at cover
        exact cover.trans (add_subset_add_left (add_subset_add
          (fun _ hv => mem_radius_ball_one hv) Subset.rfl))
      exact singles_box hne hu zh neg hcov hc hd hy hq hl hf
    refine ⟨∅, 1, U, x, by simp, Nat.le_add_left _ _, h, ?_, hbox⟩
    intro i
    apply (hsub i).trans
    apply add_subset_add_left
    intro y hy
    have h' : y ∈ signedBall 1 V + H := by simpa using add_mem_add (zero_mem_radius_ball 1 V) hy
    exact mem_add.mpr ⟨y, by simpa using h', 0, zero_mem_signedBall _ _, add_zero _⟩
  obtain ⟨Q, m, U, x, hQ, hm, h, hsub, hbox⟩ := data
  have hle := projection_log h hbox ha ha' hδ hδ' hn x old new hsub
  let C := 6 * (3 * ((m : ℝ) + 1))
  have hm' : (m : ℝ) ≤ 1000 ^ f + 1 := by exact_mod_cast hm
  have he : Real.log C ≤ Real.log K := Real.log_le_log (by unfold C; positivity)
    (by unfold C K; linarith)
  refine hle.trans (add_le_add_left (add_le_add_left (add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _) ?_) _) _)
  · dsimp only [C] at he
    linarith only [he]
  exact mul_le_mul (add_le_add_right (Nat.cast_le.mpr hQ) _) he
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])) (by positivity)

variable {K J : Finset G}

omit [Finite G] in
private lemma one_core (hz : 0 ∈ K) (J : Finset G) :
    let g := fun a b : G => a ∈ K ∨ b ∈ K
    CorePairProp (K ∪ J) g ∧ coreSumset (K ∪ J) g = K + (K ∪ J) := by
  intro g
  constructor
  · simpa [g] using corePairProp_three_parts ∅ K J hz
  apply Subset.antisymm
  · intro x hx
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := mem_image.mp hx
    obtain ⟨hp, hg⟩ := mem_filter.mp hm
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    rcases hg with h | h
    · exact add_mem_add h hb
    exact mem_add.mpr ⟨_, h, _, ha, add_comm _ _⟩
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
  exact add_mem_coreSumset (mem_union_left _ ha) hb (Or.inl ha)

omit [Finite G] in
/-- Absorbing the first rectangle leaves a cover in which no pair has both ends on the
independent side. The other possibility is a closed box made entirely out of the enlarged
errors. -/
theorem project_singles {c d q f L : ℕ} (hu : Uniform A 3 2) (zK : 0 ∈ K)
    (zE : 0 ∈ E) (sym : ∀ x ∈ E, -x ∈ E)
    (hcov : A ⊆ ((W + V) ∪ (K + (K ∪ J))) + E)
    (hc : 0 < c) (hd : 0 < d)
    (hy : (K ∪ J ∪ V).card ≤ c * d)
    (hq : (K ∪ J ∪ V).card ^ 11 * d ^ 7 < 4 ^ q)
    (hl : 4 * (7 * (2 * (7 * d ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d ^ 6) + 1) ^ 5 + 1) ≤ L)
    (hf : 7 ^ f * V.card ≤ 8 ^ f * L) :
    ∃ P : Finset G, P.card ≤ f * (26 * q * c) + L ∧
      let H := cost2Ball (signedBall 1 W + E) P (1000 ^ f + 1)
      (A ⊆ K + (K ∪ J) + H ∨
        ∃ (U : Fin 3 → Finset G) (x : Fin 3 → G), (∀ i, (U i).Nonempty) ∧
          (∀ i, U i ⊆ {x i} + H) ∧ ClosedBox U) := by
  let B := signedBall 1 W + E
  have zb : 0 ∈ B := by simpa using add_mem_add (zero_mem_radius_ball 1 W) zE
  have neg (x) (hx : x ∈ B) : -x ∈ B := by
    obtain ⟨w, hw, y, hy, rfl⟩ := mem_add.mp hx
    rw [neg_add]
    exact add_mem_add (neg_mem_radius_ball hw) (sym y hy)
  obtain ⟨core, hcore⟩ := one_core zK J
  have cov : A ⊆ (coreSumset (K ∪ J) (fun a b => a ∈ K ∨
    b ∈ K) ∪ V) + cost2Ball B ∅ 1 := by
    rw [hcore]
    intro x hx
    have base : B ⊆ cost2Ball B ∅ 1 := by
      intro y hy
      exact mem_add.mpr ⟨y, by simpa using hy, 0, zero_mem_signedBall _ _, add_zero _⟩
    obtain ⟨y, hy, e, he, rfl⟩ := mem_add.mp (hcov hx)
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨w, hw, v, hv, rfl⟩ := mem_add.mp hy
      exact mem_add.mpr ⟨v, mem_union_right _ hv, w + e, base
        (add_mem_add (mem_radius_ball_one hw) he), by abel⟩
    exact add_mem_add (mem_union_left _ hy)
      (base (by simpa using add_mem_add (zero_mem_radius_ball 1 W) he))
  by_contra no
  have hbox : ∀ (P : Finset G) (r : ℕ), ∅ ⊆ P →
    P.card ≤ (∅ : Finset G).card + f * (26 * q * c) →
      r ≤ 1000 ^ f * 1 → ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G),
      (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + cost2Ball B P r) →
      ¬ ClosedBox U := by
    intro P r _ hp hr U x h hsub hcl
    simp only [card_empty, zero_add] at hp
    rw [mul_one] at hr
    exact no ⟨P, by omega, Or.inr ⟨U, x, h, fun i => (hsub i).trans
      (add_subset_add_left (cost_increase zb Subset.rfl (by omega))), hcl⟩⟩
  obtain ⟨T, P, r, _, _, _, hp, hr, hc', ht⟩ :=
    twoPool_split_core_single_letter_absorb core hu zb neg hc hd hl V ∅ 1
      le_rfl hy hq cov hbox
  have ht' : T.card ≤ L :=
    ht.elim id fun h => Nat.le_of_mul_le_mul_left (h.trans hf) (by positivity)
  simp only [card_empty, zero_add] at hp
  rw [mul_one] at hr
  apply no
  refine ⟨P ∪ T, (card_union_le _ _).trans (Nat.add_le_add hp ht'), Or.inl ?_⟩
  rw [← hcore]
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp (hc' hx)
  rcases mem_union.mp hy with hy | hy
  · exact add_mem_add hy (cost_increase zb subset_union_left (by omega) hz)
  have hy' : Cost2 B (P ∪ T) 1 y :=
    Cost2.unit zb (mem_union_right _ hy)
  have hz' : Cost2 B (P ∪ T) (1000 ^ f) z :=
    (mem_cost2Ball_iff.mp hz).up zb subset_union_left hr
  exact mem_add.mpr ⟨0, zero_mem_coreSumset core, z + y,
    mem_cost2Ball_iff.mpr (hz'.plus hy'), by rw [zero_add, add_comm]⟩

open Filter

lemma projection_fuel {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (K : ℝ) (M : ℕ) (hM : 0 < M) :
    ∃ (f : ℕ) (θ a : ℝ), 0 < θ ∧ C * (7 / 8) ^ f ≤ θ ∧
      0 < a ∧ a ≤ 1 ∧ 3 * ((M * (1000 ^ f + 1) : ℕ) : ℝ) * a ≤ δ ∧
      5 * θ * (K - Real.log a + Real.log 2 - Real.log δ) ≤ ε := by
  let L := K + Real.log (3 * (M : ℝ)) + Real.log 2 - 2 * Real.log δ
  have h (k) := tendsto_pow_const_mul_const_pow_of_lt_one k
    (show (0 : ℝ) ≤ 7 / 8 by norm_num) (by norm_num)
  have ht := (((h 0).mul_const L).add
    (((h 1).add (h 0)).mul_const (Real.log 1000))).const_mul (5 * C)
  simp only [pow_one, pow_zero, one_mul, zero_add, mul_zero, zero_mul] at ht
  obtain ⟨f, hf⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let D : ℝ := 3 * M * 1000 ^ (f + 1)
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (by linarith) (one_le_pow₀ (by norm_num))
  have hpos := zero_lt_one.trans_le hD
  refine ⟨f, C * (7 / 8) ^ f, δ / D, by positivity, le_rfl, by positivity,
    (div_le_one hpos).mpr (hδ'.trans hD), ?_, ?_⟩
  · have hex : (1000 : ℝ) ^ f + 1 ≤ 1000 ^ (f + 1) := by
      rw [pow_succ]
      linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1000) (n := f)]
    push_cast
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hpos, mul_comm δ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex (by positivity)) hδ.le
  rw [Real.log_div hδ.ne' hpos.ne']
  unfold D
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  unfold L at hf
  linarith only [hf]

/-- A new letter without a rule costs six, up to the tolerance δ. -/
theorem rough_projection {b : ℕ} (hA : A.Nonempty) (hu : Uniform A 3 2)
    (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hn : 3 * (n : ℝ) * a ≤ δ) (hb : 2 ≤ b) (hb' : b ≤ 6)
    (len : ∀ x ∈ W \ R, (rule x).card = b) :
    let E := signedBall r₀ D₀ + signedBall r₁ D₁
    let H := cost2Ball (signedBall 1 W + E) P n
    let c := 6 * (1 + δ)
    MixedRules W R E rule → A ⊆ Q + Q + H →
    ((Nat.card G).minFac : ℝ) * (basePrice a δ r₀ ^ D₀.card *
      (basePrice a δ r₁ ^ D₁.card * a ^ P.card)) ≤
      (b + δ) ^ W.card * c ^ (D₀.card + (D₁.card + (P.card + Q.card))) *
        (c / (a * (b + δ))) ^ R.card := by
  intro E H c old cover
  let κ := ↥D₀ ⊕ ↥D₁ ⊕ ↥P ⊕ ↥Q
  let _ : DecidableEq κ := inferInstanceAs (DecidableEq (↥D₀ ⊕ ↥D₁ ⊕ ↥P ⊕ ↥Q))
  let τ := ↥W ⊕ κ
  let g : τ → G := Sum.elim Subtype.val
    (Sum.elim Subtype.val (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)))
  let v : (τ → ℤ) →ₗ[ℤ] G :=
    { toFun := fun u => ∑ i, u i • g i
      map_add' := fun a b => by simp only [Pi.add_apply, add_zsmul, sum_add_distrib]
      map_smul' := fun a b => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_zsmul, Finset.smul_sum, RingHom.id_apply] }
  have hv (i : τ) : v (Pi.single i 1) = g i := by simp [v, Pi.single_apply, ite_smul]
  let p : κ → ℝ := Sum.elim (fun _ => basePrice a δ r₀)
    (Sum.elim (fun _ => basePrice a δ r₁) (Sum.elim (fun _ => a) (fun _ => 1)))
  let q : τ → ℝ := Sum.elim (fun _ => a) p
  let both : τ → Prop := Sum.elim (fun _ => True) (fun _ => False)
  let second : τ → Prop := fun _ => False
  obtain ⟨hp₀, hu₀, ht₀⟩ := basePrice_bounds ha ha' hδ hδ' r₀
  obtain ⟨hp₁, hu₁, ht₁⟩ := basePrice_bounds ha ha' hδ hδ' r₁
  have hp (i) : 0 < p i ∧ p i ≤ 1 := by
    rcases i with i | i | i | i
    · exact ⟨hp₀, hu₀⟩
    · exact ⟨hp₁, hu₁⟩
    · exact ⟨ha, ha'⟩
    exact ⟨one_pos, le_rfl⟩
  have hbase : Liftable v q both (a * δ / 2) (signedBall r₀ D₀) :=
    liftable_ball _ _ (by positivity) fun y hy =>
      ⟨.inr (.inl ⟨y, hy⟩), hv _, id, hp₀, ht₀⟩
  have hfst : Liftable v q both (a * δ / 2) (signedBall r₁ D₁) :=
    liftable_ball _ _ (by positivity) fun y hy =>
      ⟨.inr (.inr (.inl ⟨y, hy⟩)), hv _, id, hp₁, ht₁⟩
  have he : Liftable v q both (a * δ) E := by simpa [E] using hbase.add hfst
  have hW : Liftable v q second a (signedBall 1 W) :=
    liftable_ball _ _ ha.le fun y hy =>
      ⟨.inl ⟨y, hy⟩, hv _, id, ha, by change (↑(1 : ℕ) : ℝ) * a ≤ a; simp⟩
  have hP : Liftable v q second (n * a) (signedBall n P) :=
    liftable_ball _ _ (by positivity) fun y hy =>
      ⟨.inr (.inr (.inr (.inl ⟨y, hy⟩))), hv _, id, ha, le_rfl⟩
  have he' : Liftable v q second a E := by
    refine he.weaken ?_ (mul_le_of_le_one_right ha.le hδ')
    exact fun _ h => h.elim
  have hH : Liftable v q second δ H :=
    (((hW.add he').smul n).add hP).weaken (fun _ => id) (by linarith only [hn])
  have h := projection_price hA hu v (fun i => hv (.inl i)) p hp ha ha' hδ.le
    hb hb' len old.out old.path cover
    (fun y hy => ⟨.inr (.inr (.inr (.inr ⟨y, hy⟩))), hv _⟩)
  have test := h (fun y hy => by
    have herr := old.err y hy
    rw [len y hy] at herr
    obtain ⟨e, he, hs, hfst⟩ := he _ herr
    exact ⟨e, he, fun i => hs (.inl i) trivial, hfst⟩)
    (fun y hy => by
      obtain ⟨e, he, _, hfst⟩ := hH _ hy
      exact ⟨e, he, hfst⟩)
  simpa only [κ, p, c, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ,
    Fintype.card_sum, Fintype.card_coe, one_pow, mul_one] using test

/-- A logarithmic estimate for the projection with the contribution of the extra roots counted
in `Q`. -/
theorem rough_projection_log {b : ℕ} (hA : A.Nonempty) (hu : Uniform A 3 2)
    (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hn : 3 * (n : ℝ) * a ≤ δ) (hb : 2 ≤ b) (hb' : b ≤ 6)
    (len : ∀ x ∈ W \ R, (rule x).card = b) :
    let E := signedBall r₀ D₀ + signedBall r₁ D₁
    let H := cost2Ball (signedBall 1 W + E) P n
    let c := 6 * (1 + δ)
    MixedRules W R E rule → A ⊆ Q + Q + H →
    Real.log ((Nat.card G).minFac : ℝ) ≤ ruleCost W R rule δ +
      (R.card + ((D₀.card : ℝ) + (D₁.card + (P.card : ℝ)))) *
        (Real.log c - Real.log a + Real.log 2 - Real.log δ) +
      Q.card * Real.log c +
      D₀.card * Real.log (1 + (r₀ : ℝ)) + D₁.card * Real.log (1 + (r₁ : ℝ)) := by
  intro E H c old cover
  have hprice := rough_projection hA hu ha ha' hδ hδ' hn hb hb' len old cover
  have hP : (0 : ℝ) < (Nat.card G).minFac := by exact_mod_cast Nat.minFac_pos _
  have hc : 0 < c := by unfold c; positivity
  have hp₀ := (basePrice_bounds ha ha' hδ hδ' r₀).1
  have hp₁ := (basePrice_bounds ha ha' hδ hδ' r₁).1
  have le := Real.log_le_log (by positivity) hprice
  have logp (r : ℕ) : Real.log (basePrice a δ r) =
      Real.log a + Real.log δ - (Real.log 2 + Real.log (1 + (r : ℝ))) := by
    unfold basePrice
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul ha.ne' hδ.ne',
      Real.log_mul (by norm_num) (by positivity), add_comm (r : ℝ)]
  change Real.log _ ≤ Real.log ((_ * c ^ _) * (c / (a * (b + δ))) ^ _) at le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_pow, logp, logp, Real.log_div hc.ne' (by positivity),
    Real.log_mul ha.ne' (by positivity)] at le
  push_cast at le
  have hcost : ruleCost W R rule δ = ((W \ R).card : ℝ) * Real.log (b + δ) := by
    unfold ruleCost
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => by rw [len y hy]
  have cap : (W.card : ℝ) ≤ (W \ R).card + (R.card : ℝ) := by
    exact_mod_cast (show W.card ≤ (W \ R).card + R.card by
      rw [← card_sdiff_add_card_inter W R]
      exact Nat.add_le_add_left (card_le_card inter_subset_right) _)
  have logb : 0 ≤ Real.log (b + δ) := Real.log_nonneg
    (by linarith [show (2 : ℝ) ≤ b by exact_mod_cast hb])
  have hloglog_nn : 0 ≤ Real.log 2 - Real.log δ :=
    sub_nonneg.mpr (Real.log_le_log hδ (by linarith))
  rw [hcost]
  linarith only [le, mul_le_mul_of_nonneg_right cap logb,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) R.card) hloglog_nn,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) P.card) hloglog_nn]

/-- The second root budget is chosen before the multiplier M, which bounds all enlargements of
the first error after absorption. -/
theorem eventual_projection {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ M : ℕ, 0 < M →
      ∃ (f : ℕ) (θ : ℝ), 0 < θ ∧ C * (7 / 8) ^ f ≤ θ ∧ ∀ᶠ s : ℝ in atTop,
      ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      ∀ (A W R D₀ D₁ P : Finset G) (r₀ r₁ n : ℕ) (rule : G → Multiset G),
        let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
        let E := signedBall r₀ D₀ + signedBall r₁ D₁
        let H := cost2Ball (signedBall 1 W + E) P n
        A.Nonempty → Uniform A 3 2 → (R.card : ℝ) ≤ θ * s →
        (P.card : ℝ) ≤ 4 * θ * s → n ≤ M * (1000 ^ f + 1) →
        (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
        Real.log (2 + (r₀ : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
        (D₁.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
        Real.log (2 + (r₁ : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
        MixedRules W R E rule →
        (∀ (V S Y : Finset G) (step : G → Multiset G), (A ⊆ V + Y + H ∨
          ∃ (U : Fin 3 → Finset G) (x : Fin 3 → G), (∀ i, (U i).Nonempty) ∧
            (∀ i, U i ⊆ {x i} + H) ∧ ClosedBox U) →
          (Y.card : ℝ) ≤ C * s → (S.card : ℝ) ≤ ζ * s → ProjectedRules V S H step →
          Real.log ((Nat.card G).minFac : ℝ) ≤ ruleCost W R rule δ +
            ruleCost V S step δ + ε * s) ∧
        (∀ (Q : Finset G) (b : ℕ), 2 ≤ b → b ≤ 6 → (∀ x ∈ W \ R,
          (rule x).card = b) →
          A ⊆ Q + Q + H → Real.log ((Nat.card G).minFac : ℝ) ≤
            ruleCost W R rule δ + Q.card * Real.log (6 * (1 + δ)) + ε * s) := by
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨g, ζ, hζ, hg, hsmall⟩ := choose_fuel hC hε'
  let K := Real.log (6 * (3 * ((1000 : ℝ) ^ g + 2)))
  have hk : 0 ≤ K := Real.log_nonneg (by
    linarith [pow_nonneg (show (0 : ℝ) ≤ 1000 by norm_num) g])
  have hbase := one_pool_charge (a := 3/5) (b := 4) (c := 9)
    (by norm_num) (by norm_num) (by norm_num) hε'
  have hfst := one_pool_charge (a := 1/4) (b := 1/8) (c := 1/4)
    (by norm_num) (by norm_num) (by norm_num) hε'
  refine ⟨ζ, hζ, ?_⟩
  intro M hM
  obtain ⟨f, θ, a, hθ, hf, ha, ha', hn, hfirst⟩ := projection_fuel hC hε' hδ hδ' K M hM
  let J := K - Real.log a + Real.log 2 - Real.log δ
  have hj : 0 ≤ J := by
    unfold J
    linarith only [hk, Real.log_nonpos ha.le ha', Real.log_nonpos hδ.le hδ',
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  refine ⟨f, θ, hθ, hf, ?_⟩
  filter_upwards [hbase, hfst, singles_parameters C ζ g hζ hg, eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop J)]
    with s hbase hfst parms hs hs'
  intro G _ _ _ A W R D₀ D₁ P r₀ r₁ n rule s₀ u₀ E H hA hu hr hp
    hn' hd₀ hr₀ hd₁ hr₁ old
  have hm : 3 * (n : ℝ) * a ≤ δ := by
    apply le_trans _ hn
    gcongr
  have hleft := hbase D₀.card r₀ hd₀ hr₀
  have hright := hfst D₁.card r₁
    (by rw [show -(1 / 4) * u₀ = -u₀ / 4 by ring]; exact hd₁)
    (by rw [show 1 / 8 * u₀ = u₀ / 8 by ring]; exact hr₁)
  have hs₀ : 0 ≤ s := by linarith
  have he : J ≤ 3 * Real.log s := by linarith only [hs', Real.log_nonneg hs]
  have hold := mul_le_mul_of_nonneg_right (add_le_add hr hp) hj
  constructor
  · intro V S Y step hcov hy hs₂ new
    obtain ⟨c, d, q, L, hc, hd, hy', hq, hl, hg', hp'⟩ := parms Y.card hy
    have haux := mul_le_mul_of_nonneg_right (add_le_add hs₂ hp') hk
    apply (projection_compression hA hu ha ha' hδ hδ' hm hc hd hy' hq hl hg' old new hcov).trans
    unfold J K at he hold
    unfold K at haux hfirst
    linarith only [mul_le_mul_of_nonneg_right hsmall hs₀, haux,
      mul_le_mul_of_nonneg_right hfirst hs₀, hold,
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) D₀.card),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) D₁.card), hleft, hright]
  intro Q b hb hb' len cover
  apply (rough_projection_log hA hu ha ha' hδ hδ' hm hb hb' len old cover).trans
  have hlo : Real.log (6 * (1 + δ)) - Real.log a + Real.log 2 - Real.log δ ≤ J := by
    have h : Real.log (6 * (1 + δ)) ≤ K := Real.log_le_log (by positivity)
      (by linarith only [hδ', pow_nonneg (by norm_num : (0 : ℝ) ≤ 1000) g])
    unfold J
    linarith only [h]
  have hle := mul_le_mul_of_nonneg_left hlo
    (show 0 ≤ R.card + ((D₀.card : ℝ) + (D₁.card + (P.card : ℝ))) by positivity)
  linarith only [hle, mul_le_mul_of_nonneg_right hfirst hs₀, hold,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) D₀.card),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) D₁.card), hleft, hright,
    mul_nonneg hε.le hs₀]

omit [Finite G] in
/-- Dividing all coordinates by the same unit leaves the prices unchanged. -/
lemma MixedRules.transport (h : MixedRules W R E rule) (e : G ≃+ G) (δ : ℝ) :
    ∃ f : G → Multiset G, MixedRules (W.image e) (R.image e) (E.image e) f ∧
      ruleCost (W.image e) (R.image e) f δ = ruleCost W R rule δ ∧
      ∀ x, (f (e x)).card = (rule x).card := by
  let f (x : G) := (rule (e.symm x)).map e
  have hf (x : G) : f (e x) = (rule x).map e := by simp [f]
  refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, ?_, fun x => by rw [hf, Multiset.card_map]⟩
  · rw [← image_sdiff _ _ e.injective]
    intro x hx
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
    simpa [hf] using h.size x hx'
  · rw [← image_sdiff _ _ e.injective]
    intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
    rw [hf] at hy
    obtain ⟨y, hy', rfl⟩ := Multiset.mem_map.mp hy
    exact mem_image_of_mem e (h.out _ hx' _ hy')
  · intro T ht hn
    have eq : (T.image e.symm).image e = T := by simp [image_image, Function.comp_def]
    rw [← image_sdiff _ _ e.injective, ← eq, image_subset_image_iff e.injective] at ht
    obtain ⟨x, hx, y, hy, hne⟩ := h.path _ ht (hn.image _)
    refine ⟨e x, eq ▸ mem_image_of_mem e hx, e y,
      by rw [hf]; exact Multiset.mem_map_of_mem _ hy, ?_⟩
    intro hm
    exact hne (by simpa using mem_image_of_mem e.symm hm)
  · rw [← image_sdiff _ _ e.injective]
    intro x hx
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
    rw [hf, Multiset.card_map, ← map_multiset_sum, ← map_nsmul, ← map_sub]
    exact mem_image_of_mem _ (h.err _ hx')
  unfold ruleCost
  rw [← image_sdiff _ _ e.injective, sum_image e.injective.injOn]
  simp only [hf, Multiset.card_map]

omit [Finite G] [AddCommGroup G] in
lemma ruleCost_le {b : ℕ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (h : ∀ x ∈ W \ R, (rule x).card = b) :
    ruleCost W R rule δ ≤ (W.card : ℝ) * Real.log (b + δ) := by
  unfold ruleCost
  have h' : 1 ≤ (b : ℝ) + δ := by
    exact le_add_of_le_of_nonneg (by exact_mod_cast hb) hδ
  calc
    _ = ∑ _x ∈ W \ R, Real.log (b + δ) := sum_congr rfl fun x hx => by rw [h _ hx]
    _ = ((W \ R).card : ℝ) * Real.log (b + δ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset)
      (Real.log_nonneg h')

omit [Finite G] in
lemma mixed_paths {b t : ℕ} (hb : 0 < b) (hb' : b ≤ 6)
    (hE_mem : 0 ∈ E) (hs : ∀ x ∈ E, -x ∈ E) (zV : 0 ∈ V)
    (zR : 0 ∈ R) (ht : 0 < t) (hm : ∀ x ∈ V \ R,
      ∃ a ∈ V, a ≠ x ∧ ∃ z ∈ (b - 1) • V, b • x - (a + z) ∈ E)
    (hap : Apart V R E t) (hδ : 0 < δ) :
    ∃ (S : Finset G) (step : G → Multiset G),
      t * S.card ≤ 2 * V.card + t * (R.card + 2) ∧ MixedRules V S E step ∧
      ruleCost V S step δ ≤ V.card * Real.log (b + δ) := by
  obtain ⟨S, step, _, hc, len, supp, path, err⟩ := radix_paths hb hb' hE_mem hs zV zR ht hm hap
  refine ⟨S, step, hc, ⟨?_, supp, path, ?_⟩, ruleCost_le hb hδ.le len⟩
  · intro x hx
    rw [len x hx]
    omega
  intro x hx
  rw [len x hx]
  exact err x hx

omit [Finite G] in
private lemma triple_words {X B : Finset G} (z : 0 ∈ F)
    (hcov : X ⊆ B ∪ ((3 : ℕ) • B + F)) :
    ∃ w : G → Multiset G, (∀ x ∈ B, w x = {x}) ∧ (∀ x ∈ X, (w x).card ≤ 3) ∧
      (∀ x ∈ X, ∀ y ∈ w x, y ∈ B) ∧ ∀ x ∈ X, x - (w x).sum ∈ F := by
  have h (x) (hx : x ∈ X \ B) : ∃ s : Multiset G,
      s.card = 3 ∧ (∀ y ∈ s, y ∈ B) ∧ x - s.sum ∈ F := by
    obtain ⟨hx', hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨a, ha, b, hb, he⟩ := mem_add.mp ((mem_union.mp (hcov hx')).resolve_left hn)
    obtain ⟨s, hs, ho, hsum⟩ := power_word ha
    exact ⟨s, hs, ho, by rwa [hsum, ← he, add_sub_cancel_left]⟩
  choose! u len out err using h
  refine ⟨fun x => if x ∈ B then {x} else u x, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro x hx
    dsimp only
    split
    · simp
    next hn => exact (len x (Finset.mem_sdiff.mpr ⟨hx, hn⟩)).le
  · intro x hx
    dsimp only
    split
    next hb => simpa using hb
    next hn => exact out _ (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
  intro x hx
  dsimp only
  split
  · simpa using z
  next hn => exact err _ (Finset.mem_sdiff.mpr ⟨hx, hn⟩)

omit [Finite G] in
/-- Substitution of triples gives rules of total cost at most `B.card * Real.log (9 + δ)`. -/
theorem triple_substitute {X B : Finset G} (z : 0 ∈ F) (hs : ∀ x ∈ F, -x ∈ F)
    (hb : B ⊆ X) (hr : X ∩ R ⊆ B) (hcov : X ⊆ B ∪ ((3 : ℕ) • B + F))
    (h : MixedRules X R F rule) (len : ∀ x ∈ X \ R, (rule x).card = 3)
    (he : (7 : ℕ) • F ⊆ E) (hδ : 0 < δ) :
    ∃ prices, ProjectedRules B R E prices ∧
      ruleCost B R prices δ ≤ (B.card : ℝ) * Real.log (9 + δ) := by
  obtain ⟨w, hf, hl, ho, herr⟩ := triple_words z hcov
  let prices (x : G) := (3 : ℕ) • rule x
  have nine (x) (hx : x ∈ B \ R) : (prices x).card = 9 := by
    rw [show prices x = (3 : ℕ) • rule x by rfl, Multiset.card_nsmul,
      len _ (sdiff_subset_sdiff hb Subset.rfl hx)]
  refine ⟨prices, Or.inr ⟨X, rule, w, ⟨hb, hr, hf, hl, ho, len, h.out, h.path, ?_⟩, nine⟩,
    by simpa using ruleCost_le (by decide : 0 < 9) hδ.le nine⟩
  intro x hx
  let u (y : G) := (w y).sum
  have ht : ∀ z ∈ (rule x).map (fun y => y - u y), z ∈ F := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
    exact herr y (h.out x hx y hy)
  have hm := sum_in_power ht
  rw [Multiset.card_map, len x hx,
    Multiset.sum_map_sub (f := fun x : G => x) (g := u)] at hm
  change ((rule x).map id).sum - _ ∈ _ at hm
  rw [Multiset.map_id] at hm
  have hn := nsmul_mem_nsmul (n := 3) (hs _ (herr x (Finset.mem_sdiff.mp hx).1))
  have hfst := h.err x hx
  rw [len x hx] at hfst
  apply he
  rw [show 7 = (1 + 3 + 3 : ℕ) by decide, add_smul, add_smul, one_smul]
  refine mem_add.mpr ⟨_, add_mem_add hfst hn, _, hm, ?_⟩
  unfold u
  abel

section Dense

variable {α : Type*} [DecidableEq α]

lemma enough_after_deletion {r : ℝ} {m : ℕ} {R T H D : Finset α}
    {adj : α → α → Prop} [DecidableRel adj] (h : ManyNeighbours adj r T H D)
    (hR : (R.card : ℝ) ≤ r) (hT : (T.card : ℝ) ≤ r) (hm : (m : ℝ) ≤ r) :
    (∀ x ∈ H \ (R ∪ T), m < (nbhdIn (D \ (R ∪ T)) adj x).card) ∧
      m < ((H \ (R ∪ T)).filter fun x => m < (nbhdIn (D \ (R ∪ T)) adj x).card).card := by
  have left (X : Finset α) (hx : 4 * r < X.card) : m < (X \ (R ∪ T)).card := by
    have hle : (X.card : ℝ) ≤ (X \ (R ∪ T)).card + ((R.card : ℝ) + T.card) := by
      have sub : X ⊆ (X \ (R ∪ T)) ∪ (R ∪ T) := by
        intro x hx
        by_cases h : x ∈ R ∪ T
        · exact mem_union_right _ h
        exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
      exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le R T) _))
    have hcast := Nat.cast_nonneg (α := ℝ) m
    exact Nat.cast_lt.mp (show (m : ℝ) < (X \ (R ∪ T)).card by linarith)
  have hdeg (x) (hx : x ∈ H \ (R ∪ T)) : m < (nbhdIn (D \ (R ∪ T)) adj x).card := by
    have eq : nbhdIn (D \ (R ∪ T)) adj x = nbhdIn D adj x \ (R ∪ T) := by
      ext a
      simp only [nbhdIn, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [eq]
    exact left _ (h.2 x (sdiff_subset_sdiff Subset.rfl subset_union_right hx))
  exact ⟨hdeg, by rw [filter_true_of_mem hdeg]; exact left _ h.1⟩

end Dense
lemma subset_cost_of_pos {G : Type*} [AddCommGroup G] [DecidableEq G]
    {E : Finset G} (P : Finset G) (z : 0 ∈ E) {m : ℕ} (hm : 0 < m) :
    E ⊆ cost2Ball E P m := by
  intro x hx
  have h : x ∈ m • E := nsmul_subset_nsmul Subset.rfl z (show 1 ≤ m from hm) (by simpa)
  unfold cost2Ball
  exact mem_add.mpr ⟨x, h, 0, zero_mem_signedBall m P, add_zero _⟩

/-! ## A full rectangle after projection -/

/-- The price still needed after the cost of the first alphabet has been removed. M bounds the
number of singles and μ the number of roots. -/
structure ProjectionBound (A E : Finset G) (M μ δ x : ℝ) : Prop where
  box : ∀ (U : Fin 3 → Finset G) (v : Fin 3 → G), (∀ i, (U i).Nonempty) →
    (∀ i, U i ⊆ {v i} + E) → ClosedBox U → x ≤ 0
  price : ∀ V S Y step, A ⊆ V + Y + E → (Y.card : ℝ) ≤ M → (S.card : ℝ) ≤ μ →
    ProjectedRules V S E step → x ≤ ruleCost V S step δ
  rough : ∀ Q : Finset G, A ⊆ Q + Q + E → x ≤ Q.card * Real.log (6 * (1 + δ))

variable {M μ x r : ℝ} {H U T : Finset G} {c d q t Δ : ℕ}

omit [Finite G] in
lemma ProjectionBound.core (h : ProjectionBound A E M μ δ x) (hcov : A ⊆ U + V + E)
    (hv : (V.card : ℝ) ≤ M) (hu : (U.card : ℝ) ≤ μ) : x ≤ 0 := by
  have h' : MixedRules U U E (fun _ => 0) := by
    constructor <;> simp
  simpa [ruleCost] using h.price U U V _ hcov hv hu (Or.inl h')

omit [Finite G] in
private lemma projected_moves {X : Finset G} (p : ProjectionBound A H M μ δ x)
    (he : (7 : ℕ) • F ⊆ H) (zf : 0 ∈ F) (sf : ∀ y ∈ F, -y ∈ F)
    (hδ : 0 < δ) (zX : 0 ∈ X) (hcov : A ⊆ X + V + H) (hv : (V.card : ℝ) ≤ M)
    (zr : 0 ∈ R) (ht : 0 < t) (hap : Apart X R F t) (moves : TernaryMoves X R F)
    (hb : 2 * (X.card : ℝ) + t * ((R.card : ℝ) + 2) ≤ t * μ) :
    x ≤ X.card * Real.log (3 + δ) ∧
      ∀ B ⊆ X, A ⊆ B + V + H → X ⊆ B ∪ ((3 : ℕ) • B + F) →
        x ≤ ((B.card : ℝ) + μ) * Real.log (9 + δ) := by
  have inc : F ⊆ H := by
    simpa using (nsmul_subset_nsmul_of_zero zf
      (show 1 ≤ 7 by decide)).trans he
  obtain ⟨S, step, hs, hc, len, out, path, err⟩ :=
    radix_paths (by decide : 0 < 3) (by decide) zf sf zX zr ht moves hap
  have small : (S.card : ℝ) ≤ μ := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < t by exact_mod_cast ht)
    exact le_trans (by exact_mod_cast hc) hb
  have mix : MixedRules X S F step := by
    refine ⟨?_, out, path, ?_⟩
    · intro y hy
      rw [len y hy]
      decide
    intro y hy
    rw [len y hy]
    exact err y hy
  constructor
  · have h : MixedRules X S H step := { mix with err := fun y hy => inc (mix.err _ hy) }
    have hp := p.price X S V step hcov hv small (Or.inl h)
    exact hp.trans (by simpa using ruleCost_le (by decide : 0 < 3) hδ.le len)
  intro B hb hc' hx
  have hsub : B ∪ S ⊆ X := union_subset hb hs
  have cov : X ⊆ (B ∪ S) ∪ ((3 : ℕ) • (B ∪ S) + F) := by
    refine hx.trans (union_subset_union subset_union_left (add_subset_add_right ?_))
    exact nsmul_subset_nsmul_left subset_union_left
  obtain ⟨prices, second, bound⟩ := triple_substitute zf sf hsub
    (inter_subset_right.trans subset_union_right) cov mix len he hδ
  have card : ((B ∪ S).card : ℝ) ≤ B.card + μ :=
    le_trans (by exact_mod_cast card_union_le B S) (add_le_add le_rfl small)
  apply (p.price (B ∪ S) S V prices (hc'.trans (add_subset_add_right
    (add_subset_add_right subset_union_left))) hv small second).trans
  exact bound.trans (mul_le_mul_of_nonneg_right card (Real.log_nonneg (by linarith)))

omit [Finite G] in
/-- The two prices for a surviving rectangle. One counts every letter at radix three. The other
first substitutes the short wing letters. -/
theorem projected_ternary (hu : Uniform A 3 2) (zE : 0 ∈ E) (hsym : -E = E)
    (hv : V = W ∪ T) (zw : 0 ∈ W) (hwt : Disjoint W T) (hcov : A ⊆ W + V + E)
    (hfull : NearFull A E W T Δ) (hd' : 4 * (Δ : ℝ) ≤ r)
    (hw : 8 * r < W.card) (hi : 8 * r < T.card)
    (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q)
    (hm : ((7 * (2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ r)
    (hδ : 0 < δ) (hx : 0 < x) (hM : (V.card : ℝ) ≤ M) :
    ∃ P : Finset G, P.card ≤ 56 * q * c ∧
      ∀ (R F H : Finset G) (t : ℕ), 0 ∈ R → (R.card : ℝ) ≤ r → 0 ∈ F →
        (∀ x ∈ F, -x ∈ F) → cost2Ball E P 500 ⊆ F → (7 : ℕ) • F ⊆ H →
        0 < t → Apart V R F t →
        2 * (V.card : ℝ) + t * (2 * r + 2) ≤ t * μ → ProjectionBound A H M μ δ x →
        x ≤ V.card * Real.log (3 + δ) ∧
        x ≤ ((W.card : ℝ) + 8 * r + μ) * Real.log (9 + δ) := by
  have inc (P F H : Finset G) (zf : 0 ∈ F) (hF : cost2Ball E P 500 ⊆ F)
      (hH : (7 : ℕ) • F ⊆ H) : E ⊆ H := by
    have h : F ⊆ H := by
      simpa using (nsmul_subset_nsmul_of_zero zf
        (show 1 ≤ 7 by decide)).trans hH
    exact (subset_cost_of_pos P zE (by decide : 0 < 500)).trans (hF.trans h)
  by_cases box : ∃ (U : Fin 3 → Finset G) (v : Fin 3 → G), (∀ i, (U i).Nonempty) ∧
      (∀ i, U i ⊆ {v i} + E) ∧ ClosedBox U
  · obtain ⟨U, v, hn, hs, hbox⟩ := box
    refine ⟨∅, by simp, ?_⟩
    intro R F H t _ _ zf _ hF hH _ _ _ p
    exact (hx.not_ge (p.box U v hn
      (fun i => (hs i).trans (add_subset_add_left (inc _ _ _ zf hF hH))) hbox)).elim
  obtain ⟨P, hp, move⟩ := single_rules_of_no_box hu zE hsym hv zw hwt hcov
    (fun U v hn hs h => box ⟨U, v, hn, hs, h⟩) hc hd hcd hq
  refine ⟨P, hp, ?_⟩
  intro R F H t zr hr zf sf hF hH ht hap budget p
  have hwv : W ⊆ V := by rw [hv]; exact subset_union_left
  have hiv : T ⊆ V := by rw [hv]; exact subset_union_right
  have hcov' := hcov.trans (add_subset_add_left (inc _ _ _ zf hF hH))
  have small (S : Finset G) (hs : S.card ≤ 2 * Δ) : (S.card : ℝ) ≤ r :=
    le_trans (by exact_mod_cast (show S.card ≤ 4 * Δ by omega)) hd'
  have charge {X S : Finset G} (hX : X ⊆ V) (hS : (S.card : ℝ) ≤ r) :
      2 * (X.card : ℝ) + t * (((R ∪ S).card : ℝ) + 2) ≤ t * μ := by
    have h : ((R ∪ S).card : ℝ) ≤ 2 * r := by
      rw [two_mul]
      exact le_trans (by exact_mod_cast card_union_le _ _) (add_le_add hr hS)
    apply le_trans _ budget
    gcongr
  obtain ⟨S, hs, sw, si⟩ := hfull.many_neighbours hd' hw hi
  have hz := small S hs
  have mv := (move (R ∪ S) F t zf (mem_union_left _ zr) hF
    (hap.restrict Subset.rfl subset_union_left)).1
    (enough_after_deletion sw hr hz hm).1 (enough_after_deletion si hr hz hm).1
  obtain ⟨all, short⟩ := projected_moves p hH zf sf hδ (hwv zw)
    (hcov'.trans (add_subset_add_right (add_subset_add_right hwv))) hM (mem_union_left _ zr)
    ht (hap.restrict Subset.rfl subset_union_left) mv (charge Subset.rfl hz)
  refine ⟨all, ?_⟩
  let Y := T \ ((3 : ℕ) • W + F)
  by_cases hy : 8 * r < Y.card
  · have hny : NearFull A E W Y Δ := fun _ h => hfull _ (Finset.mem_sdiff.mp h).1
    obtain ⟨D, hd, dw, _⟩ := hny.many_neighbours hd' hw hy
    have hd' := small D hd
    have cw := (move (R ∪ D) F t zf (mem_union_left _ zr) hF
      (hap.restrict Subset.rfl subset_union_left)).2 Y sdiff_subset
      (disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2)
      (enough_after_deletion dw hr hd' hm).1
    have b := (projected_moves p hH zf sf hδ zw hcov' hM (mem_union_left _ zr)
      ht (hap.restrict hwv subset_union_left) cw (charge hwv hd')).2 W Subset.rfl hcov'
      subset_union_left
    exact b.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) Δ])
      (Real.log_nonneg (by linarith)))
  have hb : W ∪ Y ⊆ V := union_subset hwv (sdiff_subset.trans hiv)
  have hsub : V ⊆ (W ∪ Y) ∪ ((3 : ℕ) • (W ∪ Y) + F) := by
    intro y hy
    rw [hv] at hy
    rcases mem_union.mp hy with e | e
    · exact mem_union_left _ (mem_union_left _ e)
    by_cases hn : y ∈ (3 : ℕ) • W + F
    · exact mem_union_right _ (add_subset_add_right
        (nsmul_subset_nsmul_left subset_union_left) hn)
    exact mem_union_left _ (mem_union_right _ (Finset.mem_sdiff.mpr ⟨e, hn⟩))
  have hsize : ((W ∪ Y).card : ℝ) ≤ W.card + 8 * r :=
    le_trans (by exact_mod_cast card_union_le _ _) (add_le_add le_rfl (le_of_not_gt hy))
  exact (short _ hb (hcov'.trans (add_subset_add_right
    (add_subset_add_right subset_union_left))) hsub).trans
    (mul_le_mul_of_nonneg_right (add_le_add hsize le_rfl) (Real.log_nonneg (by linarith)))

/-- The tests allowed after packing. Each new choice of marks gives its own isolated letters
and price bound. -/
def PackedCover (A V H : Finset G) (t m : ℕ) (r M μ δ x : ℝ) : Prop :=
  ∀ X : Finset G, X.card ≤ m → ∃ R F B : Finset G, 0 ∈ R ∧ (R.card : ℝ) ≤ r ∧
    0 ∈ F ∧ (∀ x ∈ F, -x ∈ F) ∧ cost2Ball H X 500 ⊆ F ∧ (7 : ℕ) • F ⊆ B ∧
    Apart V R F t ∧ ProjectionBound A B M μ δ x

/-- The first alphabet pays for any common division of its letters, with simultaneous division
of its old error pools. -/
def ProjectionControl (A E : Finset G) (n : ℕ) (τ M μ δ x : ℝ) : Prop :=
  ∀ (e : G ≃+ G) (Q : Finset G) (b : ℕ), (Q.card : ℝ) ≤ τ → b ≤ n →
    ProjectionBound A (cost2Ball (E.image e) Q b) M μ δ x

variable {τ : ℝ} {N k : ℕ}

omit [Finite G] in
/-- The packed cover gives a lower bound on the size of `U` and two price bounds when `8 * r <
T.card`. -/
theorem PackedCover.prices (h : PackedCover A (U ∪ T) H t (56 * q * c) r M μ δ x)
    (p : ProjectionBound A H M μ δ x)
    (hu : Uniform A 3 2) (zh : 0 ∈ H) (sh : -H = H) (zu : 0 ∈ U)
    (hut : Disjoint U T) (hcov : A ⊆ U + (U ∪ T) + H) (hfull : NearFull A H U T Δ)
    (hd' : 4 * (Δ : ℝ) ≤ r) (hμ : 8 * r ≤ μ)
    (hc : 0 < c) (hd : 0 < d) (hcd : (U ∪ T).card ≤ c * d)
    (hq : (U ∪ T).card ^ 12 * d ^ 7 < 4 ^ q)
    (hm : ((7 * (2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ r)
    (hδ : 0 < δ) (hx : 0 < x) (hM : ((U ∪ T).card : ℝ) ≤ M)
    (ht : 0 < t) (hb : 2 * M + t * (2 * r + 2) ≤ t * μ) :
    μ < U.card ∧ (8 * r < T.card →
      x ≤ (U ∪ T).card * Real.log (3 + δ) ∧
      x ≤ ((U.card : ℝ) + 8 * r + μ) * Real.log (9 + δ)) := by
  have large : μ < U.card :=
    lt_of_not_ge fun h' => hx.not_ge (p.core hcov hM h')
  refine ⟨large, ?_⟩
  intro ht'
  obtain ⟨X, hX, next⟩ := projected_ternary hu zh sh rfl zu hut hcov hfull hd'
    (hμ.trans_lt large) ht' hc hd hcd hq hm hδ hx hM
  obtain ⟨R, F, B, zr, hr, zf, sf, hF, hB, hap, pay⟩ := h X hX
  exact next R F B t zr hr zf sf hF hB ht hap (le_trans (by gcongr) hb) pay

/-- The representatives `U` and `T` satisfy the projection bound and admit
isolated letters for every allowed set of marks. -/
theorem exists_packed_cover (zE : 0 ∈ E) (hs : ∀ y ∈ E, -y ∈ E)
    (zK : 0 ∈ K) (hP : 6 ^ t < (Nat.card G).minFac)
    (hn : 0 < n) (hcov : A ⊆ K + (K ∪ J) + cost2Ball E P n)
    (hi : ∀ i : ℕ, i * k ≤ 2 * (K ∪ J).card → i ≤ N)
    (hm : ((P.card + (N + 1) * m : ℕ) : ℝ) ≤ τ) (hr : (k : ℝ) + 1 ≤ r)
    (pay : ProjectionControl A E (14000 * (packingFactor t 2000 ^ N * n)) τ M μ δ x) :
    ∃ U ⊆ K, ∃ T ⊆ J, ∃ H : Finset G, 0 ∈ U ∧ 0 ∈ H ∧ -H = H ∧
      cost2Ball E P n ⊆ H ∧ K ⊆ U + H ∧ K ∪ J ⊆ (U ∪ T) + H ∧
        A ⊆ U + (U ∪ T) + H ∧
      ProjectionBound A H M μ δ x ∧ PackedCover A (U ∪ T) H t m r M μ δ x := by
  let L := packingFactor t 2000
  have hL : 0 < L := by
    unfold L packingFactor
    have := lcmUpTo_pos (6 ^ t)
    positivity
  obtain ⟨i, U, T, Q, e, hc, hu, ht, zu, hq, hbase, hk, hj, test⟩ :=
    stable_projection (by decide : 0 < 2000) hP zE hs zK J P n m k
  have hi' := hi i (by omega)
  let b := L ^ i * n
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ L ^ N * n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hL hi')
  have hmarks : ((Q.card + m : ℕ) : ℝ) ≤ τ := by
    have h : Q.card + m ≤ P.card + (N + 1) * m := by
      rw [Nat.succ_mul]
      have := Nat.mul_le_mul_right m hi'
      omega
    exact le_trans (by exact_mod_cast h) hm
  have ze : 0 ∈ E.image e := by simpa using mem_image_of_mem e zE
  have se : ∀ y ∈ E.image e, -y ∈ E.image e := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    simpa using mem_image_of_mem e (hs _ hz)
  let H := cost2Ball (E.image e) Q (3 * b)
  have hsub : cost2Ball (E.image e) Q b ⊆ H := cost_increase ze Subset.rfl (by omega)
  refine ⟨U, hu, T, ht, H, zu, zero_mem_cost2Ball ze _ _, neg_cost2Ball se _,
    hbase.trans hsub, hk.trans (add_subset_add_left hsub), hj.trans (add_subset_add_left hsub),
    ?_, pay e Q _ (le_trans (by exact_mod_cast Nat.le_add_right _ m) hmarks) ?_, ?_⟩
  · have h := hcov.trans (add_subset_add (add_subset_add hk hj) hbase)
    rw [add_add_add_comm, add_assoc, ← two_smul ℕ, ← succ_nsmul] at h
    have eq : (3 : ℕ) • cost2Ball (E.image e) Q b = H := by
      unfold H cost2Ball
      rw [nsmul_add, smul_smul, signedBall_nsmul]
    exact h.trans (add_subset_add_left (le_of_eq eq))
  · change 3 * b ≤ 14000 * (L ^ N * n)
    omega
  intro X hX
  obtain ⟨R, zr, hr', hap⟩ := test X hX
  let F := cost2Ball (E.image e) (Q ∪ X) (2000 * b)
  let B := cost2Ball (E.image e) (Q ∪ X) (14000 * b)
  have hm' : ((Q ∪ X).card : ℝ) ≤ τ :=
    le_trans (by exact_mod_cast (card_union_le Q X).trans (Nat.add_le_add_left hX _)) hmarks
  refine ⟨R, F, B, zr, le_trans (by exact_mod_cast hr') hr, zero_mem_cost2Ball ze _ _,
    ?_, cost_nested ze (Subset.refl H) ?_, ?_, hap, pay e _ _ hm' ?_⟩
  · intro y hy
    have h := neg_mem_neg hy
    unfold F at h
    rwa [neg_cost2Ball se] at h
  · omega
  · unfold F B cost2Ball
    rw [nsmul_add, smul_smul, signedBall_nsmul, ← Nat.mul_assoc 7 2000]
  exact Nat.mul_le_mul_left 14000 hb'

/-- At sufficiently large least prime factor the projected price is controlled after subtracting
the first rule cost and `ε * s`. -/
theorem eventual_control {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ M : ℕ, 0 < M →
      ∃ (f : ℕ) (θ : ℝ), 0 < θ ∧ C * (7 / 8) ^ f ≤ θ ∧ ∀ᶠ s : ℝ in atTop,
      ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      ∀ (A W R D₀ D₁ : Finset G) (r₀ r₁ : ℕ) (rule : G → Multiset G),
        let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
        let E := signedBall r₀ D₀ + signedBall r₁ D₁
        A.Nonempty → Uniform A 3 2 → (R.card : ℝ) ≤ θ * s →
        (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
        Real.log (2 + (r₀ : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
        (D₁.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
        Real.log (2 + (r₁ : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
        MixedRules W R E rule →
        (∃ b : ℕ, 2 ≤ b ∧ b ≤ 6 ∧ ∀ x ∈ W \ R, (rule x).card = b) →
        ProjectionControl A (signedBall 1 W + E) (M * (1000 ^ f + 1))
          (4 * θ * s) (C * s) (ζ * s) δ
          (Real.log ((Nat.card G).minFac : ℝ) - ruleCost W R rule δ - ε * s) := by
  obtain ⟨ζ, hz, h⟩ := eventual_projection hC hε hδ hδ'
  refine ⟨ζ, hz, ?_⟩
  intro M hM
  obtain ⟨f, θ, hθ, hf, pay⟩ := h M hM
  refine ⟨f, θ, hθ, hf, ?_⟩
  filter_upwards [pay, eventually_ge_atTop 0] with s pay hs
  intro G _ _ _ A W R D₀ D₁ r₀ r₁ rule s₀ u₀ E ha hu hr hd₀
    hb₀ hd₁ hb₁ old same e Q n hq hn
  obtain ⟨g, hg, eq, len⟩ := old.transport e δ
  unfold E at hg ⊢
  rw [image_add, pullback_ball, pullback_ball] at hg
  rw [image_add, image_add, pullback_ball, pullback_ball, pullback_ball]
  have hd₀' : ((D₀.image e).card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) :=
    le_trans (by exact_mod_cast card_image_le) hd₀
  have hd₁' : ((D₁.image e).card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) :=
    le_trans (by exact_mod_cast card_image_le) hd₁
  have hr' : ((R.image e).card : ℝ) ≤ θ * s :=
    le_trans (by exact_mod_cast card_image_le) hr
  obtain ⟨exactPrice, rough⟩ := pay G A _ _ _ _ Q r₀ r₁ n g ha hu hr' hq hn
    hd₀' hb₀ hd₁' hb₁ hg
  constructor
  · intro U v hU hv hbox
    have empty : MixedRules (∅ : Finset G) ∅
        (cost2Ball (signedBall 1 (W.image e) +
          (signedBall r₀ (D₀.image e) + signedBall r₁ (D₁.image e))) Q n)
        (fun _ => 0) := by constructor <;> simp
    have b := exactPrice ∅ ∅ ∅ _
      (Or.inr ⟨U, v, hU, hv, hbox⟩) (by simp only [card_empty, Nat.cast_zero]; positivity)
      (by simp only [card_empty, Nat.cast_zero]; positivity)
      (Or.inl empty)
    rw [eq] at b
    simp only [ruleCost, sdiff_empty, sum_empty, add_zero] at b
    unfold ruleCost
    linarith only [b]
  · intro V S Y step hcov hy hs' hstep
    have b := exactPrice V S Y step (Or.inl hcov) hy hs' hstep
    rw [eq] at b
    linarith only [b]
  intro Y hcov
  obtain ⟨b, hb, hb', hlen⟩ := same
  have hlen' : ∀ x ∈ W.image e \ R.image e, (g x).card = b := by
    rw [← image_sdiff _ _ e.injective]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [len, hlen x hx]
  have h := rough Y b hb hb' hlen' hcov
  rw [eq] at h
  linarith only [h]

omit [Finite G] in
lemma NearFull.restrict (h : NearFull A E K J Δ)
    (hU : U ⊆ K) (hT : T ⊆ J) (hh : E ⊆ H) : NearFull A H U T Δ := by
  intro y hy
  refine le_trans (card_le_card ?_) (h y (hT hy))
  intro z hz
  obtain ⟨hu, hn⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hU hu, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨ha, he⟩ := mem_inter.mp ha
  exact hn ⟨a, mem_inter.mpr ⟨ha, add_subset_add_left hh he⟩⟩

lemma projection_parameters {C ζ ρ θ : ℝ}
    (hρ : 0 < ρ) (hρ' : 32 * ρ ≤ ζ) (hθ : 0 < θ)
    (t N : ℕ) (ht : 4 * C ≤ (t : ℝ) * ζ) (hN : 4 * C ≤ (N : ℝ) * ρ) :
    ∀ᶠ s : ℝ in atTop, ∀ v : ℕ, (v : ℝ) ≤ C * s →
      ∃ k c d q : ℕ, 0 < c ∧ 0 < d ∧ v ≤ c * d ∧ v ^ 12 * d ^ 7 < 4 ^ q ∧
        (∀ i : ℕ, i * k ≤ 2 * v → i ≤ N) ∧ (k : ℝ) + 1 ≤ ρ * s ∧
        (((N + 1) * (56 * q * c) : ℕ) : ℝ) ≤ θ * s ∧
        ((7 * (2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ ρ * s ∧
        2 * (C * s) + t * (12 * (ρ * s) + 2) ≤ t * (ζ * s) := by
  let D := Nat.ceil (((N : ℝ) + 1) / θ)
  filter_upwards [matching_parameters C ρ hρ D, eventually_ge_atTop 1,
    eventually_ge_atTop (4 / ρ)] with s h hs hρs
  intro v hv
  have hs' : 0 < s := by linarith
  have hconst_le : 4 ≤ ρ * s := by simpa [mul_comm] using (div_le_iff₀ hρ).mp hρs
  obtain ⟨c, d, q, hc, hd, hcd, _, hq, he, hq0, _, _, hp, hm⟩ :=
    h v (by linarith)
  let k := Nat.ceil (ρ * s / 2)
  have hk : ρ * s / 2 ≤ k := Nat.le_ceil _
  refine ⟨k, c, d, q, hc, hd, hcd, ?_, ?_, ?_, ?_, hm, ?_⟩
  · have hq1 : 0 < q := by omega
    subst d
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      ((Nat.pow_le_pow_right (by positivity) (by decide : 7 ≤ 12)).trans
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right hq1 (by decide)) _))) hq
  · intro i hi
    have h : (i : ℝ) * k ≤ 2 * v := by exact_mod_cast hi
    have h' : (i : ℝ) ≤ N := by
      apply le_of_mul_le_mul_right _ (show 0 < ρ * s by positivity)
      linarith only [h, hv, mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) i),
        mul_le_mul_of_nonneg_right hN hs'.le]
    exact_mod_cast h'
  · have hk' : (k : ℝ) < ρ * s / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  · have hD := (div_le_iff₀ hθ).mp (show ((N : ℝ) + 1) / θ ≤ D from Nat.le_ceil _)
    have hmark : ((56 * q * c : ℕ) : ℝ) * D ≤ s := by
      have hle := (le_div_iff₀ (by positivity : 0 < (D : ℝ) + 1)).mp hp
      apply le_trans _ (hle.trans (mul_le_of_le_one_right hs'.le (Real.exp_le_one_iff.mpr ?_)))
      · gcongr <;> norm_num
      have := Real.rpow_nonneg (Real.log_nonneg hs) ((1 : ℝ) / 4)
      linarith
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left hmark hθ.le, mul_le_mul_of_nonneg_right hD
      (Nat.cast_nonneg (α := ℝ) (56 * q * c))]
  have hsmall : 12 * (ρ * s) + 2 ≤ ζ * s / 2 := by
    linarith only [hconst_le, mul_le_mul_of_nonneg_right hρ' hs'.le]
  linarith only [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_right ht hs'.le]

/-- A second alphabet still covers every original core letter, and every original letter on the
independent side. -/
def Surviving (A W E K J : Finset G) (M μ r δ x : ℝ) : Prop :=
  ∃ U ⊆ K, ∃ T ⊆ J, ∃ H : Finset G, 0 ∈ U ∧ 0 ∈ H ∧ -H = H ∧
    signedBall 1 W + E ⊆ H ∧ K ⊆ U + H ∧ K ∪ J ⊆ (U ∪ T) + H ∧
    A ⊆ U + (U ∪ T) + H ∧ μ < U.card ∧
    (8 * r < T.card → x ≤ (U ∪ T).card * Real.log (3 + δ) ∧
      x ≤ ((U.card : ℝ) + 8 * r + μ) * Real.log (9 + δ)) ∧
    ProjectionBound A H M μ δ x ∧
    ∃ c d q t : ℕ, 0 < c ∧ 0 < d ∧ (U ∪ T).card ≤ c * d ∧
      (U ∪ T).card ^ 12 * d ^ 7 < 4 ^ q ∧
      ((7 * (2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ r ∧
      0 < t ∧ 2 * M + t * (12 * r + 2) ≤ t * μ ∧
      PackedCover A (U ∪ T) H t (56 * q * c) r M μ δ x

omit [Finite G] in
lemma ProjectionControl.restrict {ν : ℝ} (h : ProjectionControl A E n τ M μ δ x) (hν :
    ν ≤ μ) :
    ProjectionControl A E n τ M ν δ x := by
  intro e Q b hq hb
  have p := h e Q b hq hb
  exact ⟨p.box, (fun V S Y f hc hy hs => p.price V S Y f hc hy (hs.trans hν)), p.rough⟩

/-- Projection of a nearly full rectangle gives the survival bounds on its two sides. -/
theorem project_rectangle {C ε η δ : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hη : 0 < η) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (P₀ : ℕ) (θ ζ : ℝ), 0 < θ ∧ 0 < ζ ∧ ζ ≤ η ∧ ∀ᶠ s : ℝ in atTop,
      ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      P₀ ≤ (Nat.card G).minFac →
      ∀ (A W R V K J D₀ D₁ : Finset G) (r₀ r₁ Δ : ℕ) (rule : G → Multiset G),
        let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
        let E := signedBall r₀ D₀ + signedBall r₁ D₁
        let x := Real.log ((Nat.card G).minFac : ℝ) - ruleCost W R rule δ - ε * s
        A.Nonempty → Uniform A 3 2 → (R.card : ℝ) ≤ θ * s →
        (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
        Real.log (2 + (r₀ : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
        (D₁.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
        Real.log (2 + (r₁ : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
        MixedRules W R E rule →
        (∃ b : ℕ, 2 ≤ b ∧ b ≤ 6 ∧ ∀ x ∈ W \ R, (rule x).card = b) →
        A ⊆ ((W + V) ∪ (K + (K ∪ J))) + E →
        ((K ∪ J ∪ V).card : ℝ) ≤ C * s → 0 ∈ K → Disjoint K J →
        NearFull A E K J Δ → 128 * (Δ : ℝ) ≤ ζ * s → 0 < x →
        Surviving A W E K J (C * s) (ζ * s) (ζ / 32 * s) δ x := by
  obtain ⟨ζ₀, hz₀, choose⟩ := eventual_control hC hε hδ hδ'
  let ζ := min ζ₀ η
  have hz : 0 < ζ := lt_min hz₀ hη
  let ρ := ζ / 32
  have hρ : 0 < ρ := by unfold ρ; positivity
  let t := Nat.ceil (4 * C / ζ)
  let N := Nat.ceil (4 * C / ρ)
  have ht : 4 * C ≤ (t : ℝ) * ζ := (div_le_iff₀ hz).mp (Nat.le_ceil _)
  have ht' : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have hN : 4 * C ≤ (N : ℝ) * ρ := (div_le_iff₀ hρ).mp (Nat.le_ceil _)
  let M := 14000 * packingFactor t 2000 ^ N
  have hM : 0 < M := by
    unfold M packingFactor
    have := lcmUpTo_pos (6 ^ t)
    positivity
  obtain ⟨f, θ, hθ, hf, pay⟩ := choose M hM
  refine ⟨6 ^ t + 1, θ, ζ, hθ, hz, min_le_right _ _, ?_⟩
  filter_upwards [pay, singles_parameters C θ f hθ hf,
    projection_parameters hρ (by unfold ρ; linarith) hθ t N ht hN,
    eventually_ge_atTop 1] with s pay singles parms hs
  intro G _ _ _ hp A W R V K J D₀ D₁ r₀ r₁ Δ rule s₀ u₀ E x
    ha hu hr hd₀ hb₀ hd₁ hb₁
    old same cov size zk hkj full hΔ hx
  have hs' : 0 < s := by linarith
  let n := 1000 ^ f + 1
  have hn : 0 < n := Nat.succ_pos _
  let B := signedBall 1 W + E
  have ctrl : ProjectionControl A B (M * n) (4 * θ * s) (C * s) (ζ * s) δ x :=
    (pay G A W R D₀ D₁ r₀ r₁ rule ha hu hr hd₀ hb₀ hd₁ hb₁ old same).restrict
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hs'.le)
  have ze : 0 ∈ E := by
    simpa using Finset.add_mem_add
      (zero_mem_radius_ball r₀ D₀) (zero_mem_radius_ball r₁ D₁)
  have se : ∀ y ∈ E, -y ∈ E := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
    rw [neg_add]
    exact Finset.add_mem_add (neg_mem_radius_ball ha) (neg_mem_radius_ball hb)
  have zb : 0 ∈ B := by simpa using Finset.add_mem_add (zero_mem_radius_ball 1 W) ze
  have sb : ∀ y ∈ B, -y ∈ B := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
    rw [neg_add]
    exact Finset.add_mem_add (neg_mem_radius_ball ha) (se _ hb)
  obtain ⟨c₀, d₀, q₀, L, hc₀, hd, hcd, hq, hl, fuel, cost⟩ := singles _ size
  have hv : V.card ≤ (K ∪ J ∪ V).card := card_le_card subset_union_right
  obtain ⟨P, hP, hcov⟩ := project_singles hu zk ze se cov hc₀ hd
    (le_trans (Nat.le_succ _) hcd)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)) hq)
    hl ((Nat.mul_le_mul_left _ hv).trans fuel)
  have hP' : (P.card : ℝ) ≤ 3 * θ * s := le_trans (by exact_mod_cast hP) cost
  have cover : A ⊆ K + (K ∪ J) + cost2Ball B P n := by
    rcases hcov with h | ⟨U, v, hfst, hsnd, hother⟩
    · exact h
    have h := ctrl (AddEquiv.refl G) P n (by nlinarith only [hP', mul_pos hθ hs'])
      (Nat.le_mul_of_pos_left _ hM)
    simp only [AddEquiv.coe_refl, image_id] at h
    exact (hx.not_ge (h.box U v hfst hsnd hother)).elim
  have hv' : ((K ∪ J).card : ℝ) ≤ C * s :=
    le_trans (by exact_mod_cast card_le_card (subset_union_left (s₂ := V))) size
  obtain ⟨k, c, d, q, hc, hd, hcd, hq, hi, hr, mark, hm, budget⟩ := parms _ hv'
  have hmark : ((P.card + (N + 1) * (56 * q * c) : ℕ) : ℝ) ≤ 4 * θ * s := by
    rw [Nat.cast_add]
    linarith only [hP', mark]
  unfold M at ctrl
  rw [Nat.mul_assoc] at ctrl
  obtain ⟨U, hU, T, hT, H, zu, zh, sh, he, hk, hj, cover', bound, tests⟩ :=
    exists_packed_cover zb sb zk hp hn cover hi hmark hr ctrl
  have hB := (subset_cost_of_pos P zb hn).trans he
  have hE : E ⊆ H := by
    intro y hy
    exact hB (by simpa using Finset.add_mem_add (zero_mem_radius_ball 1 W) hy)
  have hv'' := card_le_card (union_subset_union hU hT)
  have hcd' := hv''.trans hcd
  have hq' := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv'' _)) hq
  have hsize := le_trans (Nat.cast_le.mpr hv'') hv'
  obtain ⟨large, prices⟩ := tests.prices bound hu zh sh zu (hkj.mono hU hT)
    cover' (full.restrict hU hT hE) (by unfold ρ; linarith only [hΔ])
    (by unfold ρ; nlinarith only [mul_pos hz hs']) hc hd hcd' hq' hm hδ hx hsize ht'
      (by linarith only [budget, mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (mul_pos hρ hs').le])
  exact ⟨U, hU, T, hT, H, zu, zh, sh, hB, hk, hj, cover', large, prices, bound,
    c, d, q, t, hc, hd, hcd', hq', hm, ht', budget, tests⟩

/-- The smaller of the two ternary prices suffices even if every binary rule on the independent
side is lost in the packing. -/
lemma ternary_width {w k i j : ℝ} (hw : 0 ≤ w) (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hind : w * i + k * j ≤ 1) (hn : 3.28 ≤ w + k + i + j)
    (cases : w + k ≤ 1.1 ∨
      (w ≤ 0.324 ∧ 0.98 ≤ i ∧ 2 * w * i + k * (k + j) ≤ 2)) :
    w + k + min k j ≤ 2.02 := by
  let m := min k j
  have hm : 0 ≤ m := le_min hk hj
  have hmk : m ≤ k := min_le_left _ _
  have hmj : m ≤ j := min_le_right _ _
  change w + k + m ≤ _
  rcases cases with h | ⟨hw', hi', h⟩
  · by_contra! hf
    have hconst_lt : 0.92 < k := by linarith
    have hk' : k * j ≤ 1 := by linarith [mul_nonneg hw hi]
    have hj' : j ≤ 1.1 := by
      nlinarith only [hk', mul_le_mul_of_nonneg_right hconst_lt.le hj]
    have hm' : m ≤ 1 := by
      nlinarith only [hm, hk', mul_le_mul hmk hmj hm hk]
    have hmi : m ≤ i := by linarith
    have bound : (w + k) * m ≤ 1 := by
      linarith only [hind, mul_le_mul_of_nonneg_left hmi hw, mul_le_mul_of_nonneg_left hmj hk]
    have ha : 1.02 ≤ w + k := by linarith only [hf, hm']
    nlinarith only [bound, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h),
      mul_lt_mul_of_pos_left hf (by linarith only [ha] : 0 < w + k)]
  have hsq : (k + m) ^ 2 ≤ 2 * k * (k + j) := by
    nlinarith only [mul_le_mul hmk hmk hm hk, mul_le_mul_of_nonneg_left hmj hk]
  nlinarith only [hsq, h, hw', mul_le_mul_of_nonneg_left hi' hw, sq_nonneg (k + m - 2)]

lemma projected_cost {k j u v n : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hμ : 0 ≤ μ) (hk : u ≤ k) (hj : v ≤ j) (hn : n ≤ u + v)
    (prices : x ≤ n * Real.log (3 + δ) ∧
      x ≤ (u + 8 * r + μ) * Real.log (9 + δ)) :
    x ≤ (k + min k j + 16 * r + 2 * μ) * Real.log (3 + δ) := by
  have hlog := Real.log_nonneg (show 1 ≤ 3 + δ by linarith)
  rcases le_total k j with h | h
  · rw [min_eq_left h]
    have he := Real.log_le_log (show 0 < 9 + δ by positivity)
      (show 9 + δ ≤ (3 + δ) ^ 2 by nlinarith)
    rw [Real.log_pow] at he
    have hc := mul_le_mul_of_nonneg_left he (show 0 ≤ u + 8 * r + μ by positivity)
    apply prices.2.trans
    push_cast at hc
    linarith only [hc, mul_le_mul_of_nonneg_right hk hlog]
  rw [min_eq_right h]
  exact prices.1.trans (mul_le_mul_of_nonneg_right (by linarith) hlog)

omit [Finite G] in
lemma NormalizedDegrees.combined {I X : Finset G} {s w k i j : ℝ}
    (h : NormalizedDegrees W K I J s w k i j) (hp : RectParts X W K I J)
    (hs : 1000000 ≤ s) (hx : 3.281 * s < X.card)
    (cases : w + k ≤ 1.1 ∨ w ≤ 0.324 ∧ 0.98 ≤ i) :
    (W.card : ℝ) + K.card + min (K.card : ℝ) J.card ≤ 2.021 * s := by
  have hs' : 0 < s := by linarith
  have xc : (X.card : ℝ) ≤ W.card + (K.card : ℝ) + (I.card + (J.card : ℝ)) := by
    rw [hp.cover]
    exact_mod_cast (card_union_le (W ∪ K) (I ∪ J)).trans
      (Nat.add_le_add (card_union_le W K) (card_union_le I J))
  have hn : 3.28 ≤ w + k + i + j := by
    apply le_of_mul_le_mul_right _ hs'
    linarith only [xc, hx, h.highW, h.highK, h.highI, h.highJ, hs]
  have hdeg := ternary_width h.nw h.nk h.ni h.nj
    (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) h.nj))
      h.independent) hn (cases.imp_right fun h' => ⟨h'.1, h'.2, h.inner⟩)
  have hmin : min (K.card : ℝ) J.card ≤ min k j * (1.0001 * s) := by
    rcases le_total k j with e | e
    · rw [min_eq_left e]
      exact (min_le_left _ _).trans h.highK
    rw [min_eq_right e]
    exact (min_le_right _ _).trans h.highJ
  linarith only [mul_le_mul_of_nonneg_right hdeg (by positivity : 0 ≤ 1.0001 * s), hs,
    hmin, h.highW, h.highK]

end TripleSums
