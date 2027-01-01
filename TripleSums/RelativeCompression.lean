/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.MarkedLetters
public import TripleSums.Words

/-!
We prove the binary and ternary compression estimates relative to a fixed closed alphabet.
(Section 6 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]
  {A W R V D₀ D₁ P : Finset G} {b r r₀ r₁ : ℕ} {rule : G → Multiset G}

/-- Rules supported on W. A linear function satisfying the rules and vanishing on the roots
must vanish on W. -/
structure ClosedRules (W R E : Finset G) (rule : G → Multiset G) (b : ℕ) : Prop where
  low : 2 ≤ b
  high : b ≤ 6
  len : ∀ x ∈ W \ R, (rule x).card = b
  out : ∀ x ∈ W \ R, ∀ y ∈ rule x, y ∈ W
  path : ∀ S ⊆ W \ R, S.Nonempty → ∃ x ∈ S, ∃ y ∈ rule x, y ∉ S
  err : ∀ x ∈ W \ R, b • x - (rule x).sum ∈ E

private noncomputable def unitPrice (r : ℕ) := 1 / (20000 * (1 + (r : ℝ)))

private lemma unitPrice_bounds (r : ℕ) :
    0 < unitPrice r ∧ unitPrice r ≤ 1 ∧ (r : ℝ) * unitPrice r ≤ 1 / 20000 := by
  unfold unitPrice
  have h := Nat.cast_nonneg (α := ℝ) r
  exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith,
    by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith⟩

private lemma relative_price {U : Fin 3 → Finset G} (hne : ∀ j, (U j).Nonempty)
    (hu : ClosedBox U)
    (h : ClosedRules W R (signedBall r₀ D₀ + signedBall r₁ D₁) rule b)
    (x : Fin 3 → G)
    (hcov : ∀ i, U i ⊆ {x i} + cost2Ball
      (signedBall 1 W + (signedBall r₀ D₀ + signedBall r₁ D₁)) P r) :
    ((Nat.card G).minFac : ℝ) * (unitPrice r₀ ^ D₀.card * unitPrice r₁ ^ D₁.card) ≤
      (b + 1 / 10000) ^ W.card *
        (6 * (3 * (r + 1))) ^ (R.card + (D₀.card + (D₁.card + P.card))) := by
  let κ := ↥D₀ ⊕ ↥D₁ ⊕ ↥P
  let τ := ↥W ⊕ κ
  let g : τ → G := Sum.elim Subtype.val (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val))
  let v : (τ → ℤ) →ₗ[ℤ] G :=
    { toFun := fun u => ∑ i, u i • g i
      map_add' := fun a b => by simp only [Pi.add_apply, add_zsmul, sum_add_distrib]
      map_smul' := fun a b => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_zsmul, Finset.smul_sum, RingHom.id_apply] }
  have hv (i : τ) : v (Pi.single i 1) = g i := by simp [v, Pi.single_apply, ite_smul]
  let p : κ → ℝ := Sum.elim (fun _ => unitPrice r₀)
    (Sum.elim (fun _ => unitPrice r₁) (fun _ => 1))
  let q : τ → ℝ := Sum.elim (fun _ => 1) p
  let mask : τ → Prop := Sum.elim (fun _ => True) (fun _ => False)
  obtain ⟨ha, ha', ha''⟩ := unitPrice_bounds r₀
  obtain ⟨hb, hb', hb''⟩ := unitPrice_bounds r₁
  have hp (i) : 0 < p i ∧ p i ≤ 1 := by
    rcases i with i | i | i
    · exact ⟨ha, ha'⟩
    · exact ⟨hb, hb'⟩
    exact ⟨one_pos, le_rfl⟩
  have hbase : Liftable v q mask (1 / 20000) (signedBall r₀ D₀) :=
    liftable_ball _ _ (by norm_num) fun y hy =>
      ⟨.inr (.inl ⟨y, hy⟩), hv _, id, ha, ha''⟩
  have hfst : Liftable v q mask (1 / 20000) (signedBall r₁ D₁) :=
    liftable_ball _ _ (by norm_num) fun y hy =>
      ⟨.inr (.inr (.inl ⟨y, hy⟩)), hv _, id, hb, hb''⟩
  have herr := hbase.add hfst
  rw [show (1 : ℝ) / 20000 + 1 / 20000 = 1 / 10000 by norm_num] at herr
  have hw : Liftable v q (fun _ => False) 1 (signedBall 1 W) :=
    liftable_ball _ _ zero_le_one fun y hy =>
      ⟨.inl ⟨y, hy⟩, hv _, id, one_pos, by change (↑(1 : ℕ) : ℝ) * 1 ≤ 1; norm_num⟩
  have e : Liftable v q (fun _ => False) (1 / 10000)
      (signedBall r₀ D₀ + signedBall r₁ D₁) := by
    intro y hy
    obtain ⟨u, hfst, _, hsnd⟩ := herr y hy
    exact ⟨u, hfst, fun _ h => h.elim, hsnd⟩
  have hm : Liftable v q (fun _ => False) r (signedBall r P) :=
    liftable_ball _ _ (by positivity) fun y hy =>
      ⟨.inr (.inr (.inr ⟨y, hy⟩)), hv _, id, one_pos, mul_one _ |>.le⟩
  have hF := ((hw.add e).smul r).add hm
  have bound := box_price hne hu v (fun i => hv (.inl i)) p hp
    (show 2 ≤ 3 * ((r : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) r])
    (show (0 : ℝ) ≤ 1 / 10000 by norm_num) (by norm_num)
    h.low h.high h.len h.out h.path x hcov
  have h' := bound (fun y hy => by
    obtain ⟨u, hu, hz, hc⟩ := herr _ (h.err y hy)
    exact ⟨u, hu, fun i => hz (.inl i) trivial, hc⟩) (fun y hy => by
      obtain ⟨u, hu, hz, hc⟩ := hF y hy
      refine ⟨u, hu, hz, fun l z hl hl' hfst => (hc l z hl hl' hfst).trans ?_⟩
      linarith [Nat.cast_nonneg (α := ℝ) r])
  simpa only [p, κ, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ,
    Fintype.card_sum, Fintype.card_coe, one_pow, mul_one] using h'

omit [Finite G] in
/-- A cover by translated singles produces a closed box after finitely many rounds. The
survivors are charged only at the end. -/
lemma singles_box {E : Finset G} {c d q f L : ℕ} (ha : A.Nonempty)
    (hu : Uniform A 3 2) (z : 0 ∈ E) (hs : ∀ x ∈ E, -x ∈ E)
    (hcov : A ⊆ V + E) (hc : 0 < c) (hd : 0 < d)
    (hv : V.card + 1 ≤ c * d) (hq : (V.card + 1) ^ 11 * d ^ 7 < 4 ^ q)
    (hl : 4 * (7 * (2 * (7 * d ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d ^ 6) + 1) ^ 5 + 1) ≤ L)
    (hf : 7 ^ f * V.card ≤ 8 ^ f * L) :
    ∃ (P : Finset G) (r : ℕ) (U : Fin 3 → Finset G) (x : Fin 3 → G),
      P.card ≤ f * (26 * q * c) + L ∧ r ≤ 1000 ^ f + 1 ∧
      (∀ i, (U i).Nonempty) ∧ (∀ i, U i ⊆ {x i} + cost2Ball E P r) ∧
      ClosedBox U := by
  let Z := ({0} : Finset G)
  let S := coreSumset Z (fun _ _ => True)
  have hcore : CorePairProp Z (fun _ _ => True) :=
    corePairProp_fullSquare (mem_singleton_self _)
  have hsize : (Z ∪ V).card ≤ V.card + 1 :=
    (card_union_le _ _).trans (by simp [Z, add_comm])
  have hq' := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize 11)) hq
  have hcov' : A ⊆ (S ∪ V) + cost2Ball E ∅ 1 := by
    refine hcov.trans (add_subset_add subset_union_right ?_)
    intro y hy
    exact mem_add.mpr ⟨y, by simpa using hy, 0, zero_mem_signedBall _ _, add_zero _⟩
  by_contra hno
  have hbox : ∀ (P : Finset G) (r : ℕ), ∅ ⊆ P →
    P.card ≤ (∅ : Finset G).card + f * (26 * q * c) →
      r ≤ 1000 ^ f * 1 → ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G),
      (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + cost2Ball E P r) →
      ¬ ClosedBox U := by
    intro P r _ hP hr U x hne hsub hcl
    simp only [card_empty, zero_add] at hP
    rw [mul_one] at hr
    exact hno ⟨P, r, U, x, by omega, by omega, hne, hsub, hcl⟩
  obtain ⟨T, Q, r, _, _, _, hQ, hr, hc', ht⟩ :=
    twoPool_split_core_single_letter_absorb hcore hu z hs hc hd hl V ∅ 1
      le_rfl (hsize.trans hv) hq' hcov' hbox
  have hT : T.card ≤ L :=
    ht.elim id fun h => Nat.le_of_mul_le_mul_left (h.trans hf) (by positivity)
  simp only [card_empty, zero_add] at hQ
  rw [mul_one] at hr
  refine hno ⟨Q ∪ T, r + 1, fun _ => A, fun _ => 0,
    (card_union_le _ _).trans (Nat.add_le_add hQ hT), by omega, fun _ => ha, ?_,
    closedBox_const_of_uniform hu⟩
  intro i a hA
  rw [show ({0} : Finset G) = 0 from rfl, zero_add]
  obtain ⟨y, hy, x, hx, rfl⟩ := mem_add.mp (hc' hA)
  have hx' := (mem_cost2Ball_iff.mp hx).up z (subset_union_left (s₂ := T)) le_rfl
  rcases mem_union.mp hy with hy | hy
  · have hz : y = 0 := by simpa [coreSumset, Z] using hy
    rw [hz, zero_add]
    exact mem_cost2Ball_iff.mpr (hx'.up z Subset.rfl (Nat.le_succ r))
  rw [add_comm y x]
  exact mem_cost2Ball_iff.mpr
    (hx'.plus (Cost2.unit z (mem_union_right _ hy)))

/-- Logarithmic price of the auxiliary coordinates, including the residual list. -/
noncomputable def relativeCharge (r f M d₀ d₁ r₀ r₁ : ℕ) : ℝ :=
  (r + ((d₀ : ℝ) + (d₁ + M))) * Real.log (6 * ((3 : ℝ) * (1000 ^ f + 2))) +
    d₀ * (Real.log 20000 + Real.log (1 + (r₀ : ℝ))) +
    d₁ * (Real.log 20000 + Real.log (1 + (r₁ : ℝ)))

/-- Closed rules of radix `b` bound the logarithm of the least prime factor in terms of the
alphabet size and the relative charge. -/
theorem relative_compression {c d q f L : ℕ} (ha : A.Nonempty)
    (hu : Uniform A 3 2)
    (h : ClosedRules W R (signedBall r₀ D₀ + signedBall r₁ D₁) rule b)
    (hcov : A ⊆ W + V + (signedBall r₀ D₀ + signedBall r₁ D₁))
    (hc : 0 < c) (hd : 0 < d)
    (hv : V.card + 1 ≤ c * d) (hq : (V.card + 1) ^ 11 * d ^ 7 < 4 ^ q)
    (hl : 4 * (7 * (2 * (7 * d ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d ^ 6) + 1) ^ 5 + 1) ≤ L)
    (hf : 7 ^ f * V.card ≤ 8 ^ f * L) :
    Real.log ((Nat.card G).minFac : ℝ) ≤ (W.card : ℝ) * Real.log (b + 1 / 10000) +
      relativeCharge R.card f (f * (26 * q * c) + L) D₀.card D₁.card r₀ r₁ := by
  let F := signedBall r₀ D₀ + signedBall r₁ D₁
  let E := signedBall 1 W + F
  have zE : 0 ∈ E := by
    unfold E F
    simpa using add_mem_add (zero_mem_radius_ball 1 W)
      (add_mem_add (zero_mem_radius_ball r₀ D₀) (zero_mem_radius_ball r₁ D₁))
  have sym (x) (hx : x ∈ E) : -x ∈ E := by
    obtain ⟨w, hw, y, hy, rfl⟩ := mem_add.mp hx
    obtain ⟨u, hfst, v, hsnd, rfl⟩ := mem_add.mp hy
    rw [neg_add, neg_add]
    exact add_mem_add (neg_mem_radius_ball hw)
      (add_mem_add (neg_mem_radius_ball hfst) (neg_mem_radius_ball hsnd))
  have hcov' : A ⊆ V + E := by
    rw [add_comm W, add_assoc] at hcov
    exact hcov.trans (add_subset_add_left (add_subset_add
      (fun _ hw => mem_radius_ball_one hw) Subset.rfl))
  obtain ⟨P, r, U, x, hp, hr, hne, hsub, hbox⟩ :=
    singles_box ha hu zE sym hcov' hc hd hv hq hl hf
  have hprice := relative_price hne hbox h x hsub
  have hP : 0 < ((Nat.card G).minFac : ℝ) := by exact_mod_cast Nat.minFac_pos _
  have hp₀ := (unitPrice_bounds r₀).1
  have hp₁ := (unitPrice_bounds r₁).1
  have hle := Real.log_le_log (by positivity) hprice
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow] at hle
  have hlog (n) : Real.log (unitPrice n) =
      -(Real.log 20000 + Real.log (1 + (n : ℝ))) := by
    unfold unitPrice
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_mul (by norm_num) (by positivity)]
  rw [hlog, hlog] at hle
  let M := f * (26 * q * c) + L
  have hr' : (r : ℝ) ≤ (1000 : ℝ) ^ f + 1 := by exact_mod_cast hr
  have haux : ((R.card : ℝ) + (D₀.card + (D₁.card + (P.card : ℝ)))) *
      Real.log (6 * (3 * ((r : ℝ) + 1))) ≤
      ((R.card : ℝ) + (D₀.card + (D₁.card + (M : ℝ)))) *
      Real.log (6 * (3 * ((1000 : ℝ) ^ f + 2))) := by
    apply mul_le_mul _ _ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r]))
      (by positivity)
    · gcongr
    exact Real.log_le_log (by positivity) (by linarith)
  unfold M at haux
  unfold relativeCharge
  push_cast at hle
  linarith only [hle, haux]

open Filter

lemma choose_fuel {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ (f : ℕ) (δ : ℝ), 0 < δ ∧ C * (7 / 8) ^ f ≤ δ ∧
      4 * δ * Real.log (6 * (3 * ((1000 : ℝ) ^ f + 2))) ≤ ε := by
  have h (k) := tendsto_pow_const_mul_const_pow_of_lt_one k
    (show (0 : ℝ) ≤ 7 / 8 by norm_num) (by norm_num)
  have ht := (((h 1).add (h 0)).const_mul (4 * C)).mul_const (Real.log 1000)
  simp only [pow_one, pow_zero, one_mul, zero_add, mul_zero, zero_mul] at ht
  obtain ⟨f, hf⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨f, C * (7 / 8) ^ f, by positivity, le_rfl, ?_⟩
  have hle : 6 * (3 * ((1000 : ℝ) ^ f + 2)) ≤ 1000 ^ (f + 1) := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1000) (n := f)]
  apply le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hle)
    (by positivity))
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  linarith only [hf]

lemma singles_parameters (C δ : ℝ) (f : ℕ) (hδ : 0 < δ)
    (hf : C * (7 / 8) ^ f ≤ δ) :
    ∀ᶠ s : ℝ in atTop, ∀ v : ℕ, (v : ℝ) ≤ C * s →
      ∃ c d q L : ℕ, 0 < c ∧ 0 < d ∧ v + 1 ≤ c * d ∧ (v + 1) ^ 11 * d ^ 7 < 4 ^ q ∧
        4 * (7 * (2 * (7 * d ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d ^ 6) + 1) ^ 5 + 1) ≤ L ∧
        7 ^ f * v ≤ 8 ^ f * L ∧ ((f * (26 * q * c) + L : ℕ) : ℝ) ≤ 3 * δ * s := by
  let N := Nat.ceil ((f : ℝ) / δ)
  filter_upwards [matching_parameters C (δ / 12) (by positivity) N,
    eventually_ge_atTop 1, eventually_ge_atTop (1 / δ)] with s h hs hδs
  intro v hv
  have hs' : 0 < s := by linarith
  obtain ⟨c, d, q, hc, hd, hcd, _, hq, he, hq0, _, _, hp, hm⟩ :=
    h (v + 1) (by push_cast; linarith)
  let L := Nat.ceil (δ * s)
  have hl : δ * s ≤ L := Nat.le_ceil _
  refine ⟨c, d, q, L, hc, hd, hcd, ?_, ?_, ?_, ?_⟩
  · have hq1 : 0 < q := by omega
    subst d
    exact lt_of_le_of_lt (Nat.mul_le_mul
      ((Nat.pow_le_pow_right (Nat.succ_pos v) (by decide : 11 ≤ 12)).trans
        (Nat.pow_le_pow_left (by omega) _))
      ((Nat.pow_le_pow_right (by positivity) (by decide : 7 ≤ 12)).trans
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right hq1 (by decide)) _))) hq
  · let B := 2 * (7 * d ^ 7) + 1
    have hle : 2 * (6 * d ^ 6) + 1 ≤ B := by
      unfold B
      have := Nat.pow_le_pow_right hd (by decide : 6 ≤ 7)
      omega
    have hle' := (Nat.pow_le_pow_left hle 5).trans
      (Nat.pow_le_pow_right (by unfold B; omega) (by decide : 5 ≤ 6))
    have hpos := Nat.one_le_pow 6 B (by unfold B; omega)
    have hL : 12 * (7 * B ^ 6) ≤ L := by
      exact_mod_cast (show (12 : ℝ) * ((7 * B ^ 6 : ℕ) : ℝ) ≤ L by
        unfold B
        linarith only [hm, hl])
    unfold B at *
    omega
  · rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hf
    have hmul := mul_le_mul_of_nonneg_right hf hs'.le
    have hmul' := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (7 : ℝ) ^ f)
    have hmul'' := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (8 : ℝ) ^ f)
    exact_mod_cast (show (7 : ℝ) ^ f * v ≤ 8 ^ f * L by linarith only [hmul, hmul', hmul''])
  have hN := (div_le_iff₀ hδ).mp (show (f : ℝ) / δ ≤ N from Nat.le_ceil _)
  have hmark : ((26 * q * c : ℕ) : ℝ) * N ≤ s := by
    have hle := (le_div_iff₀ (by positivity : 0 < (N : ℝ) + 1)).mp hp
    apply le_trans _ (hle.trans (mul_le_of_le_one_right hs'.le (Real.exp_le_one_iff.mpr ?_)))
    · gcongr <;> norm_num
    have := Real.rpow_nonneg (Real.log_nonneg hs) ((1 : ℝ) / 4)
    linarith
  have hL : (L : ℝ) < δ * s + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [Nat.cast_add, Nat.cast_mul]
  linarith only [hL, mul_le_mul_of_nonneg_right hN
    (Nat.cast_nonneg (α := ℝ) (26 * q * c)), mul_le_mul_of_nonneg_left hmark hδ.le,
    (div_le_iff₀ hδ).mp hδs]

/-- For sufficiently large least prime factor the charge for closed rules is at most `ε * s`
above the alphabet term. -/
theorem eventual_relative {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℝ in atTop,
    ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
    ∀ (A V W R D₀ D₁ : Finset G) (r₀ r₁ b : ℕ) (rule : G → Multiset G),
      let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
      let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
      let F := signedBall r₀ D₀ + signedBall r₁ D₁
      A.Nonempty → Uniform A 3 2 → A ⊆ W + V + F →
      (V.card : ℝ) ≤ C * s → (R.card : ℝ) ≤ δ * s →
      (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
      Real.log (2 + (r₀ : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
      (D₁.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
      Real.log (2 + (r₁ : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
      ClosedRules W R F rule b →
      Real.log ((Nat.card G).minFac : ℝ) ≤ W.card * Real.log (b + 1 / 10000) + ε * s := by
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨f, δ, hδ, hf, hsmall⟩ := choose_fuel hC hε'
  let K := Real.log (6 * (3 * ((1000 : ℝ) ^ f + 2)))
  have hk : 0 ≤ K := Real.log_nonneg (by
    linarith [pow_nonneg (show (0 : ℝ) ≤ 1000 by norm_num) f])
  have hbase := one_pool_charge (a := 3/5) (b := 4) (c := 9)
    (by norm_num) (by norm_num) (by norm_num) hε'
  have hfst := one_pool_charge (a := 1/4) (b := 1/8) (c := 1/4)
    (by norm_num) (by norm_num) (by norm_num) hε'
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbase, hfst, singles_parameters C δ f hδ hf, eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (K + Real.log 20000))]
    with s hbase hfst parms hs hs'
  intro G _ _ _ A V W R D₀ D₁ r₀ r₁ b rule s₀ u₀ F ha hu hcov
    hv hr hd₀ hr₀ hd₁ hr₁ hcl
  obtain ⟨c, d, q, L, hc, hd, hv', hq, hl, hf', hp⟩ := parms V.card hv
  have hcost := relative_compression ha hu hcl hcov hc hd hv' hq hl hf'
  have hleft := hbase D₀.card r₀ hd₀ hr₀
  have hright := hfst D₁.card r₁
    (by rw [show -(1 / 4) * u₀ = -u₀ / 4 by ring]; exact hd₁)
    (by rw [show 1 / 8 * u₀ = u₀ / 8 by ring]; exact hr₁)
  apply hcost.trans
  apply add_le_add_right
  have he : K + Real.log 20000 ≤ 3 * Real.log s := by
    linarith only [hs', Real.log_nonneg hs]
  have hadd := mul_le_mul_of_nonneg_right (add_le_add hr hp) hk
  unfold relativeCharge
  unfold K at he hadd
  linarith only [mul_le_mul_of_nonneg_right hsmall (by linarith : 0 ≤ s), hadd,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) D₀.card),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) D₁.card), hleft, hright]

omit [Finite G] in
lemma Apart.shorten {E : Finset G} {t T : ℕ} (h : Apart V R E T) (z : 0 ∈ E) (ht : t ≤ T) :
    Apart V R E t := by
  intro x hx y hy hne j hj hj' hm
  exact h x hx y hy hne j hj (hj'.trans (Nat.pow_le_pow_right (by decide) ht))
    (nsmul_subset_nsmul Subset.rfl z (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ht) (Nat.pow_le_pow_right (by decide) ht))) hm)

/-- Separated rules with the given radix and size bounds imply the logarithmic lower bound for
`s`. -/
theorem relative_radix {C ε M : ℝ} {b : ℕ} (hb : 2 ≤ b) (hb' : b ≤ 6)
    (hM : M ≤ 3.2) (hle : M * Real.log (b + 1 / 10000) ≤ Real.sqrt 2 * Real.log 5)
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ (t : ℕ) (ζ : ℝ), 0 < t ∧ 0 < ζ ∧ ∀ᶠ s : ℝ in atTop,
    ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
    ∀ (A V W R D₀ D₁ : Finset G) (r₀ r₁ : ℕ),
      let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
      let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
      let F := signedBall r₀ D₀ + signedBall r₁ D₁
      A.Nonempty → Uniform A 3 2 → A ⊆ W + V + F →
      (V.card : ℝ) ≤ C * s → (W.card : ℝ) ≤ M * s → (R.card : ℝ) ≤ ζ * s →
      (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
      Real.log (2 + (r₀ : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
      (D₁.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
      Real.log (2 + (r₁ : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
      0 ∈ W → 0 ∈ R → (∀ x ∈ W \ R,
        ∃ a ∈ W, a ≠ x ∧ ∃ z ∈ (b - 1) • W, b • x - (a + z) ∈ F) →
          Apart W R F t →
      Real.log ((Nat.card G).minFac : ℝ) ≤ (Real.sqrt 2 + ε) * Real.log 5 * s := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  obtain ⟨δ, hδ, h⟩ := eventual_relative hC (mul_pos hε hlog)
  let t := Nat.ceil (20 / δ)
  have ht := (div_le_iff₀ hδ).mp (show 20 / δ ≤ (t : ℝ) from Nat.le_ceil _)
  have ht' : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity : 0 < 20 / δ) (Nat.le_ceil _)
  have ht0 : 0 < t := by exact_mod_cast ht'
  refine ⟨t, δ / 3, ht0, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (6 / δ), eventually_ge_atTop 0] with s h hs hs'
  intro G _ _ _ A V W R D₀ D₁ r₀ r₁ s₀ u₀ F ha hu hcov hv hw
    hr hd₀ hr₀ hd₁ hr₁ zw zr hm hap
  have zF : 0 ∈ F := by
    simpa using add_mem_add (zero_mem_radius_ball r₀ D₀) (zero_mem_radius_ball r₁ D₁)
  have sym (x) (hx : x ∈ F) : -x ∈ F := by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    rw [neg_add]
    exact add_mem_add (neg_mem_radius_ball hu) (neg_mem_radius_ball hv)
  obtain ⟨T, rule, _, hT, hl, ho, hp, he⟩ :=
    radix_paths (b := b) (by omega) hb' zF sym zw zr ht0 hm hap
  have hT' : (T.card : ℝ) ≤ δ * s := by
    have hc : (t : ℝ) * T.card ≤ 2 * (W.card : ℝ) + t * ((R.card : ℝ) + 2) := by
      exact_mod_cast hT
    apply le_of_mul_le_mul_left _ ht'
    linarith only [hc, hw.trans (mul_le_mul_of_nonneg_right hM hs'),
      mul_le_mul_of_nonneg_left hr ht'.le,
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp hs) ht'.le,
      mul_le_mul_of_nonneg_right ht hs', hs']
  have hfinal := h G A V W T D₀ D₁ r₀ r₁ b rule ha hu hcov hv hT' hd₀ hr₀ hd₁ hr₁
    ⟨hb, hb', hl, ho, hp, he⟩
  have hB := Real.log_nonneg (show 1 ≤ (b : ℝ) + 1 / 10000 by
    have h : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith)
  apply hfinal.trans
  rw [add_mul, add_mul]
  exact add_le_add_left ((mul_le_mul_of_nonneg_right hw hB).trans
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hle hs')) _

/-- Binary moves on a separated alphabet give the lower bound for `s`. -/
theorem relative_binary {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ (t : ℕ) (ζ : ℝ), 0 < t ∧ 0 < ζ ∧ ∀ᶠ s : ℝ in atTop,
    ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
    ∀ (A V W R D₀ D₁ : Finset G) (r₀ r₁ : ℕ),
      let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
      let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
      let F := signedBall r₀ D₀ + signedBall r₁ D₁
      A.Nonempty → Uniform A 3 2 → A ⊆ W + V + F →
      (V.card : ℝ) ≤ C * s → (W.card : ℝ) ≤ 3.2 * s → (R.card : ℝ) ≤ ζ * s →
      (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
      Real.log (2 + (r₀ : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
      (D₁.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
      Real.log (2 + (r₁ : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
      0 ∈ W → 0 ∈ R → BinaryMoves W R F → Apart W R F t →
      Real.log ((Nat.card G).minFac : ℝ) ≤ (Real.sqrt 2 + ε) * Real.log 5 * s := by
  have hlog' := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  let B := (2 : ℝ) + 1 / 10000
  have hh : B ^ 32 ≤ (5 : ℝ) ^ 14 := by unfold B; norm_num
  have hlog := Real.log_le_log (show 0 < B ^ 32 by unfold B; positivity) hh
  rw [Real.log_pow, Real.log_pow] at hlog
  have hsq : (1.4 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hle : 3.2 * Real.log B ≤ Real.sqrt 2 * Real.log 5 := by
    push_cast at hlog
    apply le_trans _ (mul_le_mul_of_nonneg_right hsq hlog'.le)
    convert mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / 10 by norm_num) using 1 <;> ring
  obtain ⟨t, ζ, ht, hζ, H⟩ := relative_radix (b := 2) (M := 3.2) le_rfl (by decide)
    le_rfl (by simpa [B] using hle) hC hε
  refine ⟨t, ζ, ht, hζ, ?_⟩
  filter_upwards [H] with s h
  intro G _ _ _ A V W R D₀ D₁ r₀ r₁ s₀ u₀ F ha hu hcov hv hw
    hr hd₀ hr₀ hd₁ hr₁ zw zr hm hap
  exact h G A V W R D₀ D₁ r₀ r₁ ha hu hcov hv hw hr hd₀ hr₀
    hd₁ hr₁ zw zr hm.changed hap

/-- Ternary moves on a separated alphabet give the lower bound for `s`. -/
theorem relative_ternary {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ (t : ℕ) (ζ : ℝ), 0 < t ∧ 0 < ζ ∧ ∀ᶠ s : ℝ in atTop,
    ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
    ∀ (A V W R D₀ D₁ : Finset G) (r₀ r₁ : ℕ),
      let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
      let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
      let F := signedBall r₀ D₀ + signedBall r₁ D₁
      A.Nonempty → Uniform A 3 2 → A ⊆ W + V + F →
      (V.card : ℝ) ≤ C * s → (W.card : ℝ) ≤ 2.07 * s → (R.card : ℝ) ≤ ζ * s →
      (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
      Real.log (2 + (r₀ : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
      (D₁.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
      Real.log (2 + (r₁ : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
      0 ∈ W → 0 ∈ R → TernaryMoves W R F → Apart W R F t →
      Real.log ((Nat.card G).minFac : ℝ) ≤ (Real.sqrt 2 + ε) * Real.log 5 * s := by
  have hlog' := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  let B := (3 : ℝ) + 1 / 10000
  have hh : B ^ 101 ≤ (5 : ℝ) ^ 69 := by unfold B; norm_num
  have hlog := Real.log_le_log (show 0 < B ^ 101 by unfold B; positivity) hh
  rw [Real.log_pow, Real.log_pow] at hlog
  have hsq : (1.4142 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hle : 2.07 * Real.log B ≤ Real.sqrt 2 * Real.log 5 := by
    push_cast at hlog
    apply le_trans _ (mul_le_mul_of_nonneg_right hsq hlog'.le)
    refine (show 2.07 * Real.log B ≤ (2.07 * 69 / 101) * Real.log 5 from ?_).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hlog'.le)
    convert mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2.07 /
      101 by norm_num) using 1 <;> ring
  exact relative_radix (b := 3) (M := 2.07) (by decide) (by decide)
    (by norm_num) (by simpa [B] using hle) hC hε

end TripleSums
