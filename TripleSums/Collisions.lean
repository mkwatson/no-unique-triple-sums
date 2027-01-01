/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.RepresentationTests
public import TripleSums.Balls
public import TripleSums.Construction
public import TripleSums.EndpointMatching
public import TripleSums.RadixSum
public import TripleSums.Neighbourhoods
public import TripleSums.Division

/-!
We compare two matchings of an occupied pair and obtain a score when the orbit alternative
fails. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise

/-! ### Signed-ball bridges and `closedBox_minFac_le` non-locking -/

private lemma cost2_one_of_mem_E0 {G : Type*} [AddCommGroup G] [DecidableEq G]
    {E₀ P : Finset G} {e : G} (he : e ∈ E₀) : Cost2 E₀ P 1 e := by
  unfold Cost2
  rw [one_nsmul]
  exact Finset.mem_add.mpr ⟨e, he, 0, zero_mem_signedBall 1 P, add_zero e⟩

private lemma cost2_cast {G : Type*} [AddCommGroup G] [DecidableEq G]
    {E₀ P : Finset G} {r₁ r₂ : ℕ} {x : G} (h : r₁ = r₂) (hx : Cost2 E₀ P r₁ x) :
    Cost2 E₀ P r₂ x := h ▸ hx

lemma cost2_signedBall_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    {F P : Finset G} {r m : ℕ} {x : G}
    (hx : Cost2 (signedBall r F) P m x) :
    x ∈ signedBall (m * r) F + signedBall m P := by
  unfold Cost2 at hx
  rwa [signedBall_nsmul] at hx

/-- Non-locking criterion for a single signed ball via `closedBox_minFac_le`. -/
theorem no_closed_box_of_signedBall {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (F : Finset G) (r k : ℕ) (hk : 1 ≤ k)
    (hdom_log : 2 * Real.log ((signedBall (k * r) F).card : ℝ) <
      (k : ℝ) * Real.log (3 / 2 : ℝ))
    (hP_log : Real.log ((signedBall (3 * k * r) F).card : ℝ) <
      Real.log ((Nat.card G).minFac : ℝ)) :
    ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G),
      (∀ i, (U i).Nonempty) →
      (∀ i, U i ⊆ {x i} + ballOn F r) →
      ¬ ClosedBox U := by
  intro U x hne hsub hclosed
  let B : Finset G := signedBall r F
  have hsubB : ∀ i, U i ⊆ {x i} + B := fun i => by
    simpa only [B, signedBall_eq_ballOn] using hsub i
  have hkB : k • B = signedBall (k * r) F := signedBall_nsmul k r F
  have h3kB : (3 * k) • B = signedBall (3 * k * r) F :=
    signedBall_nsmul (3 * k) r F
  have hcard_pos : (0 : ℝ) < ((k • B).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, hkB ▸ zero_mem_radius_ball (k * r) F⟩
  have hdom_nat : (3 - 1) ^ k * (k • B).card ^ (3 - 1) < 3 ^ k := by
    have hlog_ineq : Real.log (((2 : ℝ) ^ k) * ((k • B).card : ℝ) ^ 2) <
        Real.log ((3 : ℝ) ^ k) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
        hkB]
      rw [Real.log_div (by norm_num) (by norm_num)] at hdom_log
      push_cast at hdom_log ⊢
      linarith only [hdom_log]
    have hreal := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_ineq
    exact_mod_cast hreal
  have hmin_le : (Nat.card G).minFac ≤ ((3 * k) • B).card :=
    closedBox_minFac_le (by decide : 2 ≤ 3) B U x hne hsubB hclosed hk hdom_nat
  rw [h3kB] at hmin_le
  have hP_pos : (0 : ℝ) < ((Nat.card G).minFac : ℝ) := by
    exact_mod_cast Nat.minFac_pos (Nat.card G)
  have hlog_le : Real.log ((Nat.card G).minFac : ℝ) ≤
      Real.log ((signedBall (3 * k * r) F).card : ℝ) :=
    Real.log_le_log hP_pos (by exact_mod_cast hmin_le)
  linarith only [hlog_le, hP_log]

/-! ### Finite multiset permutation helpers for `h = 1` and `h = 3` -/

private lemma multiset_pair_eq_iff {α : Type*} (a b c d : α) :
    ({a, b} : Multiset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Multiset α) := h ▸ by simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h)
    · right; refine ⟨rfl, ?_⟩
      rw [Multiset.pair_comm c a] at h
      exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Multiset.pair_comm a b

private lemma multiset_three_eq_iff {α : Type*} (u₁ u₂ u₃ v₁ v₂ v₃ : α)
    (h : ({u₁, u₂, u₃} : Multiset α) = {v₁, v₂, v₃}) :
    (u₁ = v₁ ∧ u₂ = v₂ ∧ u₃ = v₃) ∨ (u₁ = v₁ ∧
      u₂ = v₃ ∧ u₃ = v₂) ∨
    (u₁ = v₂ ∧ u₂ = v₁ ∧ u₃ = v₃) ∨ (u₁ = v₂ ∧
      u₂ = v₃ ∧ u₃ = v₁) ∨
    (u₁ = v₃ ∧ u₂ = v₁ ∧ u₃ = v₂) ∨ (u₁ = v₃ ∧
      u₂ = v₂ ∧ u₃ = v₁) := by
  classical
  have hu1 : u₁ ∈ ({v₁, v₂, v₃} : Multiset α) := h ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu1
  rcases hu1 with rfl | rfl | rfl
  · have hu₂_eq : ({u₂, u₃} : Multiset α) = {v₂, v₃} :=
      (Multiset.cons_inj_right u₁).mp h
    rcases (multiset_pair_eq_iff u₂ u₃ v₂ v₃).mp hu₂_eq with ⟨rfl,
      rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · have hsw : ({v₁, u₁, v₃} : Multiset α) = {u₁, v₁, v₃} :=
      (Multiset.cons_swap u₁ v₁ {v₃}).symm
    rw [hsw] at h
    have hu₂_eq : ({u₂, u₃} : Multiset α) = {v₁, v₃} :=
      (Multiset.cons_inj_right u₁).mp h
    rcases (multiset_pair_eq_iff u₂ u₃ v₁ v₃).mp hu₂_eq with ⟨rfl,
      rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · have hsw : ({v₁, v₂, u₁} : Multiset α) = {u₁, v₁, v₂} :=
      Multiset.ext.mpr fun z => by
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
    rw [hsw] at h
    have hu₂_eq : ({u₂, u₃} : Multiset α) = {v₁, v₂} :=
      (Multiset.cons_inj_right u₁).mp h
    rcases (multiset_pair_eq_iff u₂ u₃ v₁ v₂).mp hu₂_eq with ⟨rfl,
      rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

private lemma multiset_map_perm_fin6 {α : Type*} (f : Fin 6 → α) (σ : Equiv.Perm (Fin 6)) :
    ({f (σ 0), f (σ 1), f (σ 2), f (σ 3), f (σ 4), f (σ 5)} : Multiset α) =
      {f 0, f 1, f 2, f 3, f 4, f 5} := by
  have hfun (g : Fin 6 → α) :
      ({g 0, g 1, g 2, g 3, g 4, g 5} : Multiset α) =
        (Finset.univ : Finset (Fin 6)).val.map g := by
    have hu : (Finset.univ : Finset (Fin 6)).val =
        (↑([(0 : Fin 6), 1, 2, 3, 4, 5] : List (Fin 6))) := by decide
    rw [hu]; simp; rfl
  rw [hfun (fun i => f (σ i)), hfun f]
  have hcomp : (fun i => f (σ i)) = f ∘ σ := rfl
  rw [hcomp, ← Multiset.map_map]
  have hmap : (Finset.univ : Finset (Fin 6)).val.map σ = (Finset.univ : Finset (Fin 6)).val := by
    have huniv_eq : (Finset.univ : Finset (Fin 6)).map σ.toEmbedding = Finset.univ := by
      ext i; simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and,
        iff_true]
      exact ⟨σ.symm i, σ.apply_symm_apply i⟩
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using congrArg Finset.val huniv_eq
  rw [hmap]

/-! ### Exact pair-collision + triple-exit live-class graph -/

private lemma supp_map_fin_subset {G : Type*} [DecidableEq G]
    {n : ℕ} {V : Finset G} (f g : Fin n → G) (hf : ∀ i, f i ∈ V) (hg : ∀ j, g j ∈ V) :
    supp (((Finset.univ : Finset (Fin n)).val.map fun i => (f i, true)) +
      ((Finset.univ : Finset (Fin n)).val.map fun j => (g j, false))) ⊆ V := by
  intro x hx
  rw [mem_supp_iff] at hx
  rcases hx with h | h <;> rcases Multiset.mem_add.mp h with hm | hm <;>
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hm
  · cases hk; exact hf k
  · cases hk
  · cases hk
  · cases hk; exact hg k

private lemma signedSum_map_fin2 {G : Type*} [AddCommGroup G] (f g : Fin (2 * 1) → G) :
    signedSum (((Finset.univ : Finset (Fin (2 * 1))).val.map fun i => (f i, true)) +
      ((Finset.univ : Finset (Fin (2 * 1))).val.map fun j => (g j, false))) =
      (f 0 + f 1) - (g 0 + g 1) := by
  have hu2 : (Finset.univ : Finset (Fin 2)).val = (↑([(0 : Fin 2), 1] : List (Fin 2))) := by
    decide
  change signedSum (((Finset.univ : Finset (Fin 2)).val.map fun i => (f i, true)) +
    ((Finset.univ : Finset (Fin 2)).val.map fun j => (g j, false))) = _
  simp only [signedSum, Multiset.map_add, Multiset.sum_add, hu2, Multiset.map_coe,
    List.map_cons, List.map_nil, ↓reduceIte, Bool.false_eq_true, Multiset.sum_coe,
    List.sum_cons, List.sum_nil, add_zero]
  abel

private lemma signedSum_map_fin6 {G : Type*} [AddCommGroup G] (f g : Fin (2 * 3) → G) :
    signedSum (((Finset.univ : Finset (Fin (2 * 3))).val.map fun i => (f i, true)) +
      ((Finset.univ : Finset (Fin (2 * 3))).val.map fun j => (g j, false))) =
      (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) - (g 0 + g 1 + g 2 + g 3 + g 4 + g 5) := by
  have hu6 : (Finset.univ : Finset (Fin 6)).val =
      (↑([(0 : Fin 6), 1, 2, 3, 4, 5] : List (Fin 6))) := by decide
  change signedSum (((Finset.univ : Finset (Fin 6)).val.map fun i => (f i, true)) +
    ((Finset.univ : Finset (Fin 6)).val.map fun j => (g j, false))) = _
  simp only [signedSum, Multiset.map_add, Multiset.sum_add, hu6, Multiset.map_coe,
    List.map_cons, List.map_nil, ↓reduceIte, Bool.false_eq_true, Multiset.sum_coe,
    List.sum_cons, List.sum_nil, add_zero]
  abel

/-- The fifteen exclusions give six distinct entries unrelated in either order. -/
private lemma six_pairwise_unrelated {α : Type*} (R : α → α → Prop) (C : α → α → Prop)
    (hnotC : ∀ x y, ¬ C x y → (x ≠ y ∧ ¬ R x y) ∧ (y ≠ x ∧ ¬ R y x))
    (a b c' y₁ y₂ y₃ : α)
    (hnab : ¬ C a b) (hnac : ¬ C a c') (hnay1 : ¬ C a y₁) (hnay2 :
      ¬ C a y₂) (hnay3 : ¬ C a y₃)
    (hnbc : ¬ C b c') (hnby1 : ¬ C b y₁) (hnby2 : ¬ C b y₂) (hnby3 : ¬ C b y₃)
    (hncy1 : ¬ C c' y₁) (hncy2 : ¬ C c' y₂) (hncy3 : ¬ C c' y₃)
    (hny12 : ¬ C y₁ y₂) (hny13 : ¬ C y₁ y₃) (hny23 : ¬ C y₂ y₃) :
    let v : Fin (2 * 3) → α := ![a, y₁, b, y₂, c', y₃]
    ∀ i j : Fin (2 * 3), i ≠ j → v i ≠ v j ∧ ¬ R (v i) (v j) := by
  intro v i j hij
  fin_cases i <;> fin_cases j <;> dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · exact (hij rfl).elim
  · exact (hnotC a y₁ hnay1).1
  · exact (hnotC a b hnab).1
  · exact (hnotC a y₂ hnay2).1
  · exact (hnotC a c' hnac).1
  · exact (hnotC a y₃ hnay3).1
  · exact (hnotC a y₁ hnay1).2
  · exact (hij rfl).elim
  · exact (hnotC b y₁ hnby1).2
  · exact (hnotC y₁ y₂ hny12).1
  · exact (hnotC c' y₁ hncy1).2
  · exact (hnotC y₁ y₃ hny13).1
  · exact (hnotC a b hnab).2
  · exact (hnotC b y₁ hnby1).1
  · exact (hij rfl).elim
  · exact (hnotC b y₂ hnby2).1
  · exact (hnotC b c' hnbc).1
  · exact (hnotC b y₃ hnby3).1
  · exact (hnotC a y₂ hnay2).2
  · exact (hnotC y₁ y₂ hny12).2
  · exact (hnotC b y₂ hnby2).2
  · exact (hij rfl).elim
  · exact (hnotC c' y₂ hncy2).2
  · exact (hnotC y₂ y₃ hny23).1
  · exact (hnotC a c' hnac).2
  · exact (hnotC c' y₁ hncy1).1
  · exact (hnotC b c' hnbc).2
  · exact (hnotC c' y₂ hncy2).1
  · exact (hij rfl).elim
  · exact (hnotC c' y₃ hncy3).1
  · exact (hnotC a y₃ hnay3).2
  · exact (hnotC y₁ y₃ hny13).2
  · exact (hnotC b y₃ hnby3).2
  · exact (hnotC y₂ y₃ hny23).2
  · exact (hnotC c' y₃ hncy3).2
  · exact (hij rfl).elim

private lemma pair_collision_degree_sum
    {G : Type} [AddCommGroup G] [DecidableEq G]
    {A V E₀ : Finset G} (h0E₀ : (0 : G) ∈ E₀) (hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀)
    {𝔉_all Pieces : Finset (SignedBag G)} {SetAside : Finset G}
    {Live : Finset (Finset G)} {ΓAdj : Finset G → Finset G → Prop}
    (h𝔉_mem : ∀ m : SignedBag G, m.card ≤ 12 → supp m ⊆ V →
      Cost2 E₀ ∅ 6 (signedSum m) → m ∈ 𝔉_all)
    (h𝔉_dec : ∀ m ∈ 𝔉_all, ∃ (P_canc P_pieces : Multiset (SignedBag G)),
      (∀ p ∈ P_canc, ∃ x : G, p = cancelPair x) ∧ (∀ p ∈ P_pieces, p ∈ Pieces) ∧
      P_canc.join + P_pieces.join = m)
    (hLive_spec : ∀ K ∈ Live, K ⊆ V \ SetAside ∧ K.Nonempty)
    (hLive_disj : ∀ K₁ ∈ Live, ∀ K₂ ∈ Live, K₁ ≠ K₂ → Disjoint K₁ K₂)
    (hΓ_sym : ∀ K₁ K₂, ΓAdj K₁ K₂ → K₁ ∈ Live ∧
      K₂ ∈ Live ∧ K₁ ≠ K₂ ∧ ΓAdj K₂ K₁)
    (hP1 : ∀ p ∈ Pieces, ∀ K₁ ∈ Live, ∀ K₂ ∈ Live, ∀ u ∈ K₁, ∀ v ∈ K₂,
      u ∈ supp p → v ∈ supp p → K₁ = K₂ ∨ ΓAdj K₁ K₂)
    (hP2 : ∀ p ∈ Pieces, ∀ K ∈ Live, ∀ x ∈ K,
      p.filter (fun t => t.2 = true) = (x, true) ::ₘ 0 →
      (∃ y : G, (y, false) ∈ p) ∧ (∀ y : G, p = (x, true) ::ₘ (y,
        false) ::ₘ 0 → y ∈ K))
    (C_live E_live : Finset G → Finset G → Prop) [DecidableRel E_live]
    (hC_def : C_live = fun K₁ K₂ =>
      K₁ = K₂ ∨ ΓAdj K₁ K₂ ∨ ∃ K₃ ∈ Live, ΓAdj K₁ K₃ ∧ ΓAdj K₃ K₂)
    (hE_def : E_live = fun K₁ K₂ =>
      K₁ ∈ Live ∧ K₂ ∈ Live ∧ ¬ C_live K₁ K₂ ∧
        (A ∩ (K₁ + K₂ + E₀)).Nonempty) :
    ∑ u ∈ Live, (nbhdIn Live E_live u).card ≤ 2 * A.card := by
  let E_pairs := (Live ×ˢ Live).filter fun p => E_live p.1 p.2
  have hsum_eq : ∑ u ∈ Live, (nbhdIn Live E_live u).card = E_pairs.card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [nbhdIn, Finset.card_filter]
  rw [hsum_eq]
  have hpick : ∀ p ∈ E_pairs, ∃ x ∈ A, ∃ u ∈ p.1, ∃ v ∈ p.2,
    x - (u + v) ∈ E₀ := by
    intro p hp
    have hEp := (Finset.mem_filter.mp hp).2
    rw [hE_def] at hEp
    obtain ⟨x, hx⟩ := hEp.2.2.2
    obtain ⟨hxA, hxsum⟩ := Finset.mem_inter.mp hx
    obtain ⟨uv, huv, e, he, hxeq⟩ := Finset.mem_add.mp hxsum
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp huv
    exact ⟨x, hxA, u, hu, v, hv, by rwa [← hxeq, add_sub_cancel_left]⟩
  have hpick_all : ∀ p : Finset G × Finset G,
      ∃ x u v : G, p ∈ E_pairs → x ∈ A ∧ u ∈ p.1 ∧ v ∈ p.2 ∧
        x - (u + v) ∈ E₀ := by
    intro p
    by_cases hp : p ∈ E_pairs
    · obtain ⟨x, hxA, u, hu, v, hv, he⟩ := hpick p hp
      exact ⟨x, u, v, fun _ => ⟨hxA, hu, hv, he⟩⟩
    · exact ⟨0, 0, 0, fun h => (hp h).elim⟩
  choose wit witU witV hwit using hpick_all
  have hmemV : ∀ K ∈ Live, ∀ x ∈ K, x ∈ V := fun K hK x hx =>
    (Finset.mem_sdiff.mp ((hLive_spec K hK).1 hx)).1
  have hfib_le2 : ∀ a ∈ A, (E_pairs.filter fun p => wit p = a).card ≤ 2 := by
    intro a _
    by_cases hne : (E_pairs.filter fun p => wit p = a).Nonempty
    case neg => rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    obtain ⟨p₀, hp₀f⟩ := hne
    have hp₀ : p₀ ∈ E_pairs := (Finset.mem_filter.mp hp₀f).1
    have hw₀ : wit p₀ = a := (Finset.mem_filter.mp hp₀f).2
    have hsub : E_pairs.filter (fun p => wit p = a) ⊆ {p₀, (p₀.2, p₀.1)} := by
      intro p₁ hp₁f
      have hp₁ : p₁ ∈ E_pairs := (Finset.mem_filter.mp hp₁f).1
      have hw₁ : wit p₁ = a := (Finset.mem_filter.mp hp₁f).2
      have hE0 := (Finset.mem_filter.mp hp₀).2; rw [hE_def] at hE0
      have hE1 := (Finset.mem_filter.mp hp₁).2; rw [hE_def] at hE1
      let u₀ := witU p₀; let v₀ := witV p₀
      let u₁ := witU p₁; let v₁ := witV p₁
      have hu₀ : u₀ ∈ p₀.1 := (hwit p₀ hp₀).2.1
      have hv₀ : v₀ ∈ p₀.2 := (hwit p₀ hp₀).2.2.1
      have hu₁ : u₁ ∈ p₁.1 := (hwit p₁ hp₁).2.1
      have hv₁ : v₁ ∈ p₁.2 := (hwit p₁ hp₁).2.2.1
      let inRep : Fin (2 * 1) → G := ![u₀, v₀]
      let inCls : Fin (2 * 1) → Finset G := ![p₀.1, p₀.2]
      let outRep : Fin (2 * 1) → G := ![u₁, v₁]
      let m : SignedBag G :=
        ((Finset.univ : Finset (Fin (2 * 1))).val.map fun i => (inRep i, true)) +
        ((Finset.univ : Finset (Fin (2 * 1))).val.map fun j => (outRep j, false))
      have hm_in : m ∈ 𝔉_all := by
        refine h𝔉_mem m ?_ ?_ ?_
        · simp only [m, Multiset.card_add, Multiset.card_map, Finset.card_val,
            Finset.card_univ, Fintype.card_fin]
          decide
        · exact supp_map_fin_subset inRep outRep
            (fun i => by
              fin_cases i
              · exact hmemV p₀.1 hE0.1 u₀ hu₀
              · exact hmemV p₀.2 hE0.2.1 v₀ hv₀)
            (fun j => by
              fin_cases j
              · exact hmemV p₁.1 hE1.1 u₁ hu₁
              · exact hmemV p₁.2 hE1.2.1 v₁ hv₁)
        · have hmsum : signedSum m = (a - (u₁ + v₁)) - (a - (u₀ + v₀)) := by
            rw [signedSum_map_fin2 inRep outRep]
            simp only [inRep, outRep, Matrix.cons_val_zero, Matrix.cons_val_one]
            abel
          rw [hmsum]
          have hleft : Cost2 E₀ ∅ 1 (a - (u₁ + v₁)) := by
            rw [← hw₁]; exact cost2_one_of_mem_E0 (hwit p₁ hp₁).2.2.2
          have hright : Cost2 E₀ ∅ 1 (a - (u₀ + v₀)) := by
            rw [← hw₀]; exact cost2_one_of_mem_E0 (hwit p₀ hp₀).2.2.2
          exact (hleft.minus hsymE₀ hright).up h0E₀ Subset.rfl (by decide)
      obtain ⟨P_canc, P_pieces, hPc, hPp, hjoin⟩ := h𝔉_dec m hm_in
      have hnc0 := hE0.2.2.1; rw [hC_def] at hnc0
      have hin_far : ∀ i j : Fin (2 * 1), i ≠ j →
          inCls i ≠ inCls j ∧ ¬ ΓAdj (inCls i) (inCls j) := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact ⟨fun h => hnc0 (Or.inl h), fun h => hnc0 (Or.inr (Or.inl h))⟩
        · exact ⟨fun h => hnc0 (Or.inl h.symm),
            fun h => hnc0 (Or.inr (Or.inl (hΓ_sym _ _ h).2.2.2))⟩
        · exact (hij rfl).elim
      obtain ⟨σ, hσ⟩ := matching_of_split_relations hLive_disj hP1 hP2 inRep inCls
        (fun i => by
          fin_cases i
          · exact hE0.1
          · exact hE0.2.1)
        (fun i => by
          fin_cases i
          · exact hu₀
          · exact hv₀)
        hin_far outRep P_canc P_pieces hPc hPp hjoin
      have hcls_eq : ∀ {K₁ K₂ : Finset G} {x : G},
          K₁ ∈ Live → K₂ ∈ Live → x ∈ K₁ → x ∈ K₂ → K₁ = K₂ := by
        intro K₁ K₂ x hleft hright hx1 hx2
        by_contra hne
        exact Finset.disjoint_left.mp (hLive_disj K₁ hleft K₂ hright hne) hx1 hx2
      have hzero' := hσ 0; have hleft' := hσ 1
      dsimp only [outRep, Matrix.cons_val_zero, Matrix.cons_val_one] at hzero' hleft'
      have hσne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
      have hfin2 : ∀ t : Fin (2 * 1), t = 0 ∨ t = 1 := fun t => by fin_cases t <;> simp
      rcases hfin2 (σ 0) with hσ0 | hσ0 <;> rcases hfin2 (σ 1) with hσ1 | hσ1
      · exact (hσne (hσ0.trans hσ1.symm)).elim
      · rw [hσ0] at hzero'; rw [hσ1] at hleft'
        exact Finset.mem_insert.mpr (Or.inl (Prod.ext
          (hcls_eq hE1.1 hE0.1 hu₁ hzero') (hcls_eq hE1.2.1 hE0.2.1 hv₁ hleft')))
      · rw [hσ0] at hzero'; rw [hσ1] at hleft'
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext
          (hcls_eq hE1.1 hE0.2.1 hu₁ hzero') (hcls_eq hE1.2.1 hE0.1 hv₁ hleft'))))
      · exact (hσne (hσ0.trans hσ1.symm)).elim
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  calc E_pairs.card
      = ∑ a ∈ A, (E_pairs.filter fun p => wit p = a).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := wit) (t := A) (fun p hp => (hwit p hp).1)]
    _ ≤ ∑ _a ∈ A, 2 := Finset.sum_le_sum hfib_le2
    _ = 2 * A.card := by simp [mul_comm]

/-- An exit from a triple supplies a second matching of its six letters. -/
private lemma triple_exit_hasAlternativeMatching
    {G : Type} [AddCommGroup G] [DecidableEq G]
    {A V E₀ : Finset G} (hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀)
    (hcov : A ⊆ V + V + E₀)
    {𝔉_all Pieces : Finset (SignedBag G)}
    {Live : Finset (Finset G)} {ΓAdj : Finset G → Finset G → Prop}
    (h𝔉_mem : ∀ m : SignedBag G, m.card ≤ 12 → supp m ⊆ V →
      Cost2 E₀ ∅ 6 (signedSum m) → m ∈ 𝔉_all)
    (h𝔉_dec : ∀ m ∈ 𝔉_all, ∃ (P_canc P_pieces : Multiset (SignedBag G)),
      (∀ p ∈ P_canc, ∃ x : G, p = cancelPair x) ∧ (∀ p ∈ P_pieces, p ∈ Pieces) ∧
      P_canc.join + P_pieces.join = m)
    (hLive_memV : ∀ K ∈ Live, ∀ x ∈ K, x ∈ V)
    (hLive_disj : ∀ K₁ ∈ Live, ∀ K₂ ∈ Live, K₁ ≠ K₂ → Disjoint K₁ K₂)
    (hΓ_sym : ∀ K₁ K₂, ΓAdj K₁ K₂ → K₁ ∈ Live ∧
      K₂ ∈ Live ∧ K₁ ≠ K₂ ∧ ΓAdj K₂ K₁)
    (hP1 : ∀ p ∈ Pieces, ∀ K₁ ∈ Live, ∀ K₂ ∈ Live, ∀ u ∈ K₁, ∀ v ∈ K₂,
      u ∈ supp p → v ∈ supp p → K₁ = K₂ ∨ ΓAdj K₁ K₂)
    (hP2 : ∀ p ∈ Pieces, ∀ K ∈ Live, ∀ x ∈ K,
      p.filter (fun t => t.2 = true) = (x, true) ::ₘ 0 →
      (∃ y : G, (y, false) ∈ p) ∧ (∀ y : G, p = (x, true) ::ₘ (y,
        false) ::ₘ 0 → y ∈ K))
    (C_live E_live : Finset G → Finset G → Prop)
    (hC_def : C_live = fun K₁ K₂ =>
      K₁ = K₂ ∨ ΓAdj K₁ K₂ ∨ ∃ K₃ ∈ Live, ΓAdj K₁ K₃ ∧ ΓAdj K₃ K₂)
    (hE_def : E_live = fun K₁ K₂ =>
      K₁ ∈ Live ∧ K₂ ∈ Live ∧ ¬ C_live K₁ K₂ ∧
        (A ∩ (K₁ + K₂ + E₀)).Nonempty)
    (sel : {p : Finset G × Finset G // E_live p.1 p.2} → G)
    (hsel_mem : ∀ i, sel i ∈ A ∩ (i.1.1 + i.1.2 + E₀))
    (hsel_exit : ∀ i₁ i₂ i₃ : {p : Finset G × Finset G // E_live p.1 p.2},
      ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A,
        x₁ + x₂ + x₃ = sel i₁ + sel i₂ + sel i₃ ∧
        ∀ y₁ ∈ A ∩ (i₁.1.1 + i₁.1.2 + E₀),
        ∀ y₂ ∈ A ∩ (i₂.1.1 + i₂.1.2 + E₀),
        ∀ y₃ ∈ A ∩ (i₃.1.1 + i₃.1.2 + E₀),
        ({x₁, x₂, x₃} : Multiset G) ≠ {y₁, y₂, y₃}) :
    ∀ a ∈ Live, ∀ b ∈ Live, ∀ c' ∈ Live, ∀ y₁ ∈ Live,
      ∀ y₂ ∈ Live, ∀ y₃ ∈ Live,
      E_live a y₁ → E_live b y₂ → E_live c' y₃ →
      ¬ C_live a b → ¬ C_live a c' → ¬ C_live a y₁ →
        ¬ C_live a y₂ → ¬ C_live a y₃ →
      ¬ C_live b c' → ¬ C_live b y₁ → ¬ C_live b y₂ → ¬ C_live b y₃ →
      ¬ C_live c' y₁ → ¬ C_live c' y₂ → ¬ C_live c' y₃ →
      ¬ C_live y₁ y₂ → ¬ C_live y₁ y₃ → ¬ C_live y₂ y₃ →
      HasAlternativeMatching (fun u v => E_live u v ∨ C_live u v) a b c' y₁ y₂ y₃ := by
  intro a ha b hb c' hc' y₁ hy₁ y₂ hy₂ y₃ hy₃ he1 he2 he3
    hnab hnac hnay1 hnay2 hnay3 hnbc hnby1 hnby2 hnby3 hncy1 hncy2 hncy3 hny12 hny13 hny23
  let FibCls : Finset G → Finset G → Finset G := fun K₁ K₂ => A ∩ (K₁ + K₂ + E₀)
  have hFib_sym : ∀ K₁ K₂, FibCls K₁ K₂ = FibCls K₂ K₁ := fun K₁ K₂ => by
    simp only [FibCls, add_comm K₁ K₂]
  let i₁ : {p : Finset G × Finset G // E_live p.1 p.2} := ⟨(a, y₁), he1⟩
  let i₂ : {p : Finset G × Finset G // E_live p.1 p.2} := ⟨(b, y₂), he2⟩
  let i₃ : {p : Finset G × Finset G // E_live p.1 p.2} := ⟨(c', y₃), he3⟩
  obtain ⟨x₁, hx₁A, x₂, hx₂A, x₃, hx₃A, hsum_x, hexit_ne⟩ :=
    hsel_exit i₁ i₂ i₃
  have hdec_in : ∀ (K₁ K₂ : Finset G) (x : G), x ∈ FibCls K₁ K₂ →
      ∃ u ∈ K₁, ∃ v ∈ K₂, ∃ e ∈ E₀, u + v + e = x := by
    intro K₁ K₂ x hx
    obtain ⟨uv, huv, e, he, hxeq⟩ := Finset.mem_add.mp (Finset.mem_inter.mp hx).2
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp huv
    exact ⟨u, hu, v, hv, e, he, hxeq⟩
  have hdec_out : ∀ x ∈ A, ∃ w ∈ V, ∃ z ∈ V, ∃ e ∈ E₀, w + z + e = x := by
    intro x hx
    obtain ⟨wz, hwz, e, he, hxeq⟩ := Finset.mem_add.mp (hcov hx)
    obtain ⟨w, hw, z, hz, rfl⟩ := Finset.mem_add.mp hwz
    exact ⟨w, hw, z, hz, e, he, hxeq⟩
  obtain ⟨u₁, hu₁, v₁, hv₁, e₁, he₁, hsel1⟩ :=
    hdec_in a y₁ (sel i₁) (hsel_mem i₁)
  obtain ⟨u₂, hu₂, v₂, hv₂, e₂, he₂, hsel2⟩ :=
    hdec_in b y₂ (sel i₂) (hsel_mem i₂)
  obtain ⟨u₃, hu₃, v₃, hv₃, e₃, he₃, hsel3⟩ :=
    hdec_in c' y₃ (sel i₃) (hsel_mem i₃)
  obtain ⟨w₁, hw₁, z₁, hz₁, f₁, hf₁, hx1eq⟩ := hdec_out x₁ hx₁A
  obtain ⟨w₂, hw₂, z₂, hz₂, f₂, hf₂, hx2eq⟩ := hdec_out x₂ hx₂A
  obtain ⟨w₃, hw₃, z₃, hz₃, f₃, hf₃, hx3eq⟩ := hdec_out x₃ hx₃A
  let inRep : Fin (2 * 3) → G := ![u₁, v₁, u₂, v₂, u₃, v₃]
  let inCls : Fin (2 * 3) → Finset G := ![a, y₁, b, y₂, c', y₃]
  let outRep : Fin (2 * 3) → G := ![w₁, z₁, w₂, z₂, w₃, z₃]
  let m : SignedBag G :=
    ((Finset.univ : Finset (Fin (2 * 3))).val.map fun i => (inRep i, true)) +
    ((Finset.univ : Finset (Fin (2 * 3))).val.map fun j => (outRep j, false))
  have hm_in : m ∈ 𝔉_all := by
    refine h𝔉_mem m ?_ ?_ ?_
    · simp only [m, Multiset.card_add, Multiset.card_map, Finset.card_val,
        Finset.card_univ, Fintype.card_fin]
      decide
    · exact supp_map_fin_subset inRep outRep
        (fun i => by
          fin_cases i
          · exact hLive_memV a ha u₁ hu₁
          · exact hLive_memV y₁ hy₁ v₁ hv₁
          · exact hLive_memV b hb u₂ hu₂
          · exact hLive_memV y₂ hy₂ v₂ hv₂
          · exact hLive_memV c' hc' u₃ hu₃
          · exact hLive_memV y₃ hy₃ v₃ hv₃)
        (fun j => by
          fin_cases j
          · exact hw₁
          · exact hz₁
          · exact hw₂
          · exact hz₂
          · exact hw₃
          · exact hz₃)
    · have hmsum : signedSum m = (f₁ + f₂ + f₃) - (e₁ + e₂ + e₃) := by
        rw [signedSum_map_fin6 inRep outRep]
        dsimp only [inRep, outRep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have htot : (u₁ + v₁ + e₁) + (u₂ + v₂ + e₂) + (u₃ + v₃ + e₃) =
            (w₁ + z₁ + f₁) + (w₂ + z₂ + f₂) + (w₃ + z₃ + f₃) := by
          rw [hsel1, hsel2, hsel3, hx1eq, hx2eq, hx3eq, hsum_x]
        have hleft : (u₁ + v₁ + u₂ + v₂ + u₃ + v₃) + (e₁ + e₂ + e₃) =
            (w₁ + z₁ + w₂ + z₂ + w₃ + z₃) + (f₁ + f₂ + f₃) := by
          calc (u₁ + v₁ + u₂ + v₂ + u₃ + v₃) + (e₁ + e₂ + e₃)
              = (u₁ + v₁ + e₁) + (u₂ + v₂ + e₂) + (u₃ + v₃ + e₃) := by abel
            _ = (w₁ + z₁ + f₁) + (w₂ + z₂ + f₂) + (w₃ + z₃ + f₃) := htot
            _ = (w₁ + z₁ + w₂ + z₂ + w₃ + z₃) + (f₁ + f₂ + f₃) := by abel
        calc (u₁ + v₁ + u₂ + v₂ + u₃ + v₃) - (w₁ + z₁ + w₂ + z₂ + w₃ + z₃)
            = ((u₁ + v₁ + u₂ + v₂ + u₃ + v₃) + (e₁ + e₂ + e₃)) -
                (w₁ + z₁ + w₂ + z₂ + w₃ + z₃) - (e₁ + e₂ + e₃) := by abel
          _ = ((w₁ + z₁ + w₂ + z₂ + w₃ + z₃) + (f₁ + f₂ + f₃)) -
                (w₁ + z₁ + w₂ + z₂ + w₃ + z₃) - (e₁ + e₂ + e₃) := by rw [hleft]
          _ = (f₁ + f₂ + f₃) - (e₁ + e₂ + e₃) := by abel
      rw [hmsum]
      have hc1 : ∀ {e : G}, e ∈ E₀ → Cost2 E₀ ∅ 1 e := fun he => cost2_one_of_mem_E0 he
      exact cost2_cast (by decide) ((((hc1 hf₁).plus (hc1 hf₂)).plus (hc1 hf₃)).minus hsymE₀
        (((hc1 he₁).plus (hc1 he₂)).plus (hc1 he₃)))
  obtain ⟨P_canc, P_pieces, hPc, hPp, hjoin⟩ := h𝔉_dec m hm_in
  have hnot_C_ne : ∀ K₁ K₂ : Finset G, ¬ C_live K₁ K₂ →
      (K₁ ≠ K₂ ∧ ¬ ΓAdj K₁ K₂) ∧ (K₂ ≠ K₁ ∧ ¬ ΓAdj K₂ K₁) := by
    intro K₁ K₂ hnc
    rw [hC_def] at hnc
    exact ⟨⟨fun h => hnc (Or.inl h), fun h => hnc (Or.inr (Or.inl h))⟩,
      ⟨fun h => hnc (Or.inl h.symm), fun h =>
        hnc (Or.inr (Or.inl (hΓ_sym K₂ K₁ h).2.2.2))⟩⟩
  have hin_far : ∀ i j : Fin (2 * 3), i ≠ j →
      inCls i ≠ inCls j ∧ ¬ ΓAdj (inCls i) (inCls j) :=
    six_pairwise_unrelated ΓAdj C_live hnot_C_ne a b c' y₁ y₂ y₃
      hnab hnac hnay1 hnay2 hnay3 hnbc hnby1 hnby2 hnby3 hncy1 hncy2 hncy3 hny12 hny13 hny23
  have hin_Live : ∀ i : Fin (2 * 3), inCls i ∈ Live := fun i => by fin_cases i <;> assumption
  obtain ⟨σ, hσ⟩ := matching_of_split_relations hLive_disj hP1 hP2 inRep inCls hin_Live
    (fun i => by fin_cases i <;> assumption) hin_far outRep P_canc P_pieces hPc hPp hjoin
  let p₁ := inCls (σ 0); let q₁ := inCls (σ 1)
  let p₂ := inCls (σ 2); let q₂ := inCls (σ 3)
  let p₃ := inCls (σ 4); let q₃ := inCls (σ 5)
  have hx₁_fib : x₁ ∈ FibCls p₁ q₁ := Finset.mem_inter.mpr ⟨hx₁A,
    Finset.mem_add.mpr ⟨w₁ + z₁, Finset.add_mem_add (hσ 0) (hσ 1), f₁, hf₁, hx1eq⟩⟩
  have hx₂_fib : x₂ ∈ FibCls p₂ q₂ := Finset.mem_inter.mpr ⟨hx₂A,
    Finset.mem_add.mpr ⟨w₂ + z₂, Finset.add_mem_add (hσ 2) (hσ 3), f₂, hf₂, hx2eq⟩⟩
  have hx₃_fib : x₃ ∈ FibCls p₃ q₃ := Finset.mem_inter.mpr ⟨hx₃A,
    Finset.mem_add.mpr ⟨w₃ + z₃, Finset.add_mem_add (hσ 4) (hσ 5), f₃, hf₃, hx3eq⟩⟩
  have hadj_of_fib : ∀ (P Q : Finset G) (x : G), P ∈ Live → Q ∈ Live →
    x ∈ FibCls P Q →
      E_live P Q ∨ C_live P Q := fun P Q x hP hQ hx =>
    (Classical.em (C_live P Q)).elim Or.inr (fun hnc =>
      Or.inl (hE_def ▸ ⟨hP, hQ, hnc, ⟨x, hx⟩⟩))
  refine ⟨p₁, q₁, p₂, q₂, p₃, q₃,
    hadj_of_fib p₁ q₁ x₁ (hin_Live (σ 0)) (hin_Live (σ 1)) hx₁_fib,
    hadj_of_fib p₂ q₂ x₂ (hin_Live (σ 2)) (hin_Live (σ 3)) hx₂_fib,
    hadj_of_fib p₃ q₃ x₃ (hin_Live (σ 4)) (hin_Live (σ 5)) hx₃_fib, ?_, ?_⟩
  · have hp6 := multiset_map_perm_fin6 inCls σ
    have hreord : ({a, y₁, b, y₂, c', y₃} : Multiset (Finset G)) = {a,
      b, c', y₁, y₂, y₃} :=
      Multiset.ext.mpr fun s => by
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
    exact hp6.trans hreord
  · intro hmatch_eq
    have hfib_eq : ∀ {P Q R S : Finset G}, ({P, Q} : Multiset (Finset G)) = {R, S} →
        FibCls P Q = FibCls R S := by
      intro P Q R S h
      rcases (multiset_pair_eq_iff P Q R S).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hFib_sym P Q
    have hmem_fib : ∀ {P Q R S : Finset G} {x : G}, ({P, Q} : Multiset (Finset G)) = {R, S} →
        x ∈ FibCls P Q → x ∈ A ∩ (R + S + E₀) := fun {P Q R S x} h hx => by
      change x ∈ FibCls R S; rwa [← hfib_eq h]
    rcases multiset_three_eq_iff _ _ _ _ _ _ hmatch_eq with
      ⟨hleft, hright, hthird⟩ | ⟨hleft, hright, hthird⟩ | ⟨hleft, hright,
        hthird⟩ | ⟨hleft, hright,
        hthird⟩ | ⟨hleft, hright, hthird⟩ | ⟨hleft, hright, hthird⟩
    · exact hexit_ne x₁ (hmem_fib hleft hx₁_fib) x₂ (hmem_fib hright hx₂_fib)
        x₃ (hmem_fib hthird hx₃_fib) rfl
    · exact hexit_ne x₁ (hmem_fib hleft hx₁_fib) x₃ (hmem_fib hthird hx₃_fib)
        x₂ (hmem_fib hright hx₂_fib) (Multiset.ext.mpr fun t => by
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring)
    · exact hexit_ne x₂ (hmem_fib hright hx₂_fib) x₁ (hmem_fib hleft hx₁_fib)
        x₃ (hmem_fib hthird hx₃_fib) (Multiset.ext.mpr fun t => by
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring)
    · exact hexit_ne x₃ (hmem_fib hthird hx₃_fib) x₁ (hmem_fib hleft hx₁_fib)
        x₂ (hmem_fib hright hx₂_fib) (Multiset.ext.mpr fun t => by
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring)
    · exact hexit_ne x₂ (hmem_fib hright hx₂_fib) x₃ (hmem_fib hthird hx₃_fib)
        x₁ (hmem_fib hleft hx₁_fib) (Multiset.ext.mpr fun t => by
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring)
    · exact hexit_ne x₃ (hmem_fib hthird hx₃_fib) x₂ (hmem_fib hright hx₂_fib)
        x₁ (hmem_fib hleft hx₁_fib) (Multiset.ext.mpr fun t => by
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring)

private lemma two_pool_score_of_no_orb
    {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    (A F P_fine : Finset G) (r r_cls P_cap : ℕ)
    (hP_le : P_fine.card ≤ P_cap)
    (hno_orb :
      (F.card : ℝ) * Real.log (2 * ((3 * (r_cls * r) * (F.card + P_cap) : ℕ) : ℝ) + 1) +
        (P_cap : ℝ) * Real.log (2 * ((3 * r_cls * (F.card + P_cap) : ℕ) : ℝ) + 1) <
        Real.log ((Nat.card G).minFac : ℝ)) :
    ∃ f : G → ℚ,
      (∀ x ∈ signedBall (r_cls * r) F + signedBall r_cls P_fine,
        x ∈ A - A → (f x = 0 ↔ x = 0)) ∧
      (∀ x ∈ signedBall (r_cls * r) F + signedBall r_cls P_fine,
        ∀ y ∈ signedBall (r_cls * r) F + signedBall r_cls P_fine,
        ∀ z ∈ signedBall (r_cls * r) F + signedBall r_cls P_fine,
        x + y + z = 0 → f x + f y + f z = 0) := by
  rcases two_pool_rational_score_dichotomy A F P_fine (r_cls * r) r_cls with
    ⟨g₀, _, hg₀0, horb⟩ | ⟨f, hsep, htri⟩
  · exfalso
    have hlog_orb := log_minFac_le_of_cyclic_orbit hg₀0 horb
    have hM_le : F.card + P_fine.card ≤ F.card + P_cap := Nat.add_le_add_left hP_le _
    have hlog1 : Real.log (2 * ((3 * (r_cls * r) * (F.card + P_fine.card) : ℕ) : ℝ) + 1) ≤
        Real.log (2 * ((3 * (r_cls * r) * (F.card + P_cap) : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by
        have : 3 * (r_cls * r) * (F.card + P_fine.card) ≤
            3 * (r_cls * r) * (F.card + P_cap) := Nat.mul_le_mul_left _ hM_le
        exact_mod_cast (show 2 * (3 * (r_cls * r) * (F.card + P_fine.card)) + 1 ≤
          2 * (3 * (r_cls * r) * (F.card + P_cap)) + 1 by omega))
    have hlog2 : Real.log (2 * ((3 * r_cls * (F.card + P_fine.card) : ℕ) : ℝ) + 1) ≤
        Real.log (2 * ((3 * r_cls * (F.card + P_cap) : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by
        have : 3 * r_cls * (F.card + P_fine.card) ≤
            3 * r_cls * (F.card + P_cap) := Nat.mul_le_mul_left _ hM_le
        exact_mod_cast (show 2 * (3 * r_cls * (F.card + P_fine.card)) + 1 ≤
          2 * (3 * r_cls * (F.card + P_cap)) + 1 by omega))
    have ht1 := mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg F.card)
    have ht2 := mul_le_mul (Nat.cast_le.mpr hP_le) hlog2
      (Real.log_nonneg (by
        have : (0 : ℝ) ≤ 2 * ((3 * r_cls * (F.card + P_fine.card) : ℕ) : ℝ) := by positivity
        linarith only [this]))
      (Nat.cast_nonneg P_cap)
    linarith only [hlog_orb, ht1, ht2, hno_orb]
  · exact ⟨f, hsep, htri⟩

end TripleSums
