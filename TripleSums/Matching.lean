/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.SignedSums

/-!
The matching argument of Section 3 uses two sets of marks. We bound the number of marks needed
to meet the short relations involving a variable letter.
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

/-! ### Two-pool cost predicate `Cost2` -/

section Cost2

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Two-pool error membership: `x ∈ r • E₀ + signedBall r P`. -/
def Cost2 (E₀ P : Finset G) (r : ℕ) (x : G) : Prop :=
  x ∈ r • E₀ + signedBall r P

lemma zero_mem_nsmul_of_zero {E₀ : Finset G} (hE₀_mem : (0 : G) ∈ E₀) (r :
    ℕ) : (0 : G) ∈ r • E₀ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [succ_nsmul]
    simpa using add_mem_add ih hE₀_mem

lemma nsmul_subset_nsmul_of_zero {E₀ : Finset G} (hzero : (0 : G) ∈
    E₀) {r s : ℕ} (hrs : r ≤ s) :
    r • E₀ ⊆ s • E₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  intro x hx
  rw [add_nsmul]
  simpa using add_mem_add hx (zero_mem_nsmul_of_zero hzero k)

lemma neg_mem_nsmul_of_symm {E₀ : Finset G} (hsym : ∀ x ∈ E₀, -x ∈ E₀) {r : ℕ} {x : G}
    (hx : x ∈ r • E₀) : -x ∈ r • E₀ := by
  induction r generalizing x with
  | zero =>
    simp only [zero_smul, mem_zero] at hx ⊢
    simp [hx]
  | succ r ih =>
    rw [succ_nsmul] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    rw [neg_add]
    exact add_mem_add (ih ha) (hsym b hb)

lemma Cost2.zero {E₀ : Finset G} (hE₀_mem : (0 : G) ∈ E₀) (P : Finset G) (r : ℕ) :
    Cost2 E₀ P r 0 := by
  simpa [Cost2] using add_mem_add (zero_mem_nsmul_of_zero hE₀_mem r) (zero_mem_signedBall r P)

lemma Cost2.unit {E₀ : Finset G} (hE₀_mem : (0 : G) ∈ E₀) {P : Finset G} {x :
    G} (hx : x ∈ P) :
    Cost2 E₀ P 1 x := by
  simpa [Cost2, one_nsmul] using add_mem_add (zero_mem_nsmul_of_zero hE₀_mem 1)
    (mem_signedBall_one hx)

lemma Cost2.up {E₀ P Q : Finset G} (hE₀_mem : (0 : G) ∈ E₀) {r s : ℕ} {x : G}
    (hx : Cost2 E₀ P r x) (hPQ : P ⊆ Q) (hrs : r ≤ s := by omega) :
    Cost2 E₀ Q s x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
  have hneg : -P ⊆ -Q := fun z hz =>
    let ⟨w, hw, hwz⟩ := mem_neg.mp hz
    hwz ▸ neg_mem_neg (hPQ hw)
  have hsub : signedBall s P ⊆ signedBall s Q :=
    nsmul_subset_nsmul_left (insert_subset_insert 0 (union_subset_union hPQ hneg))
  have hb' : b ∈ signedBall s P :=
    nsmul_subset_nsmul_of_zero (mem_insert_self 0 (P ∪ -P)) hrs hb
  exact add_mem_add (nsmul_subset_nsmul_of_zero hE₀_mem hrs ha) (hsub hb')

lemma Cost2.plus {E₀ P : Finset G} {r s : ℕ} {x y : G}
    (hx : Cost2 E₀ P r x) (hy : Cost2 E₀ P s y) :
    Cost2 E₀ P (r + s) (x + y) := by
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_add.mp hx
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_add.mp hy
  rw [show a₁ + b₁ + (a₂ + b₂) = (a₁ + a₂) + (b₁ + b₂) by abel]
  refine add_mem_add ?_ (signedBall_add_mem hb₁ hb₂)
  rw [add_nsmul]
  exact add_mem_add ha₁ ha₂

lemma Cost2.neg {E₀ P : Finset G} (hsym : ∀ x ∈ E₀, -x ∈ E₀) {r : ℕ} {x : G}
    (hx : Cost2 E₀ P r x) : Cost2 E₀ P r (-x) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
  rw [neg_add]
  exact add_mem_add (neg_mem_nsmul_of_symm hsym ha) (neg_mem_signedBall hb)

lemma Cost2.minus {E₀ P : Finset G} (hsym : ∀ x ∈ E₀, -x ∈ E₀) {r s : ℕ} {x y : G}
    (hx : Cost2 E₀ P r x) (hy : Cost2 E₀ P s y) :
    Cost2 E₀ P (r + s) (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.plus (hy.neg hsym)

lemma Cost2.rev {E₀ P : Finset G} (hsym : ∀ x ∈ E₀, -x ∈ E₀) {r : ℕ} {x y : G}
    (h : Cost2 E₀ P r (x - y)) : Cost2 E₀ P r (y - x) := by
  simpa [neg_sub] using h.neg hsym

lemma Cost2.sum_multiset {E₀ P : Finset G} (hE₀_mem : (0 : G) ∈ E₀)
    {s : Multiset G} (hsub : ∀ x ∈ s, x ∈ P) :
    Cost2 E₀ P s.card s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using Cost2.zero hE₀_mem P 0
  | @cons a s ih =>
    rw [Multiset.card_cons, Multiset.sum_cons, add_comm a]
    exact (ih (fun x hx => hsub x (Multiset.mem_cons_of_mem hx))).plus
      (Cost2.unit hE₀_mem (hsub a (Multiset.mem_cons_self _ _)))

end Cost2

/-! ### Greedy hitting set (`hit_every`) and disjoint-support marking (`supports`) -/

section GreedyHit

private lemma pow_four_shrink {c : ℕ} (hc : 0 < c) : 4 * (c - 1) ^ (2 * c) ≤ c ^ (2 * c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [Nat.succ_sub_one]
  cases k with
  | zero => decide
  | succ m =>
    let a := m + 1
    have hbern : ∀ n : ℕ, a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        cases n with
        | zero => simp
        | succ r =>
          have hstep : a ^ (r + 2) + (r + 2) * a ^ (r + 1) ≤
              (a + 1) * (a ^ (r + 1) + (r + 1) * a ^ r) := by
            have ha_eq : a ^ (r + 2) = a * a ^ (r + 1) := by rw [pow_succ']
            have ha_eq' : a ^ (r + 1) = a * a ^ r := by rw [pow_succ']
            rw [ha_eq, ha_eq']
            have hnn : 0 ≤ (r + 1) * a ^ r := Nat.zero_le _
            nlinarith
          have ih' : a ^ (r + 1) + (r + 1) * a ^ r ≤ (a + 1) ^ (r + 1) := by
            simpa [Nat.add_sub_cancel] using ih
          have hstep2 : (a + 1) * (a ^ (r + 1) + (r + 1) * a ^ r) ≤ (a + 1) ^ (r + 2) := by
            rw [pow_succ' (a + 1) (r + 1)]
            exact Nat.mul_le_mul_left (a + 1) ih'
          exact hstep.trans hstep2
    have hhalf : 2 * a ^ (a + 1) ≤ (a + 1) ^ (a + 1) := by
      have hbernSpec := hbern (a + 1)
      simp only [Nat.add_sub_cancel] at hbernSpec
      have ha_le : a ^ (a + 1) ≤ (a + 1) * a ^ a := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    calc
      4 * a ^ (2 * (a + 1)) = (2 * a ^ (a + 1)) * (2 * a ^ (a + 1)) := by
        rw [mul_comm 2 (a + 1), pow_mul]; ring
      _ ≤ (a + 1) ^ (a + 1) * (a + 1) ^ (a + 1) := Nat.mul_le_mul hhalf hhalf
      _ = (a + 1) ^ (2 * (a + 1)) := by rw [mul_comm 2 (a + 1), pow_mul]; ring

/-- Deterministic greedy hitting-set lemma: if each `F i` covers at least a `1 / c`-fraction of
a nonempty finite set `V` and `|I| < 4 ^ q`, then at most `q * (2 * c)` elements of `V` hit
every `F i` (`i ∈ I`). -/
theorem hit_every {ι V : Type*} [Fintype V] [Nonempty V]
    {I : Finset ι} (F : ι → Finset V) {c q : ℕ} (hc : 0 < c)
    (hsize : ∀ i ∈ I, Fintype.card V ≤ c * (F i).card) (hq : I.card < 4 ^ q) :
    ∃ D : Finset V, D.card ≤ q * (2 * c) ∧ ∀ i ∈ I, ∃ v ∈ D, v ∈ F i := by
  classical
  -- one greedy step shrinks the unhit subset by a factor `(c - 1) / c`.
  have greedy_hit : ∀ J : Finset ι, J ⊆ I →
      ∃ v : V, c * (J.filter fun i => v ∉ F i).card ≤ (c - 1) * J.card := by
    intro J hJI
    let deg (v : V) : ℕ := (J.filter fun i => v ∈ F i).card
    have hsum : J.card * Fintype.card V ≤ c * ∑ v : V, deg v := by
      have hswap : ∑ v : V, deg v = ∑ i ∈ J, (F i).card := by
        simp only [deg, card_filter]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        simp
      rw [hswap, mul_sum]
      calc
        J.card * Fintype.card V = ∑ _i ∈ J, Fintype.card V := by simp
        _ ≤ ∑ i ∈ J, c * (F i).card := sum_le_sum fun i hi => hsize i (hJI hi)
    obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image (univ : Finset V) deg univ_nonempty
    have hsum_le : ∑ w : V, deg w ≤ Fintype.card V * deg v := by
      calc
        ∑ w : V, deg w ≤ ∑ _w : V, deg v := sum_le_sum fun w _ => hvmax w (mem_univ w)
        _ = Fintype.card V * deg v := by simp
    have hVpos : 0 < Fintype.card V := Fintype.card_pos
    have hdeg : J.card ≤ c * deg v := by
      have hcardJ_le : J.card * Fintype.card V ≤ (c * deg v) * Fintype.card V := by
        calc
          J.card * Fintype.card V ≤ c * ∑ w : V, deg w := hsum
          _ ≤ c * (Fintype.card V * deg v) := Nat.mul_le_mul_left c hsum_le
          _ = (c * deg v) * Fintype.card V := by ring
      exact Nat.le_of_mul_le_mul_right hcardJ_le hVpos
    have hpart : (J.filter fun i => v ∈ F i).card + (J.filter fun i => v ∉ F i).card = J.card :=
      card_filter_add_card_filter_not _
    refine ⟨v, ?_⟩
    have hsub : c * (J.filter fun i => v ∉ F i).card + c * deg v = c * J.card := by
      dsimp only [deg]; rw [← mul_add, add_comm, hpart]
    have hcm1 : (c - 1) * J.card + J.card = c * J.card := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
      simp [Nat.succ_mul]
    omega
  -- `k` greedy steps shrink `J` by `((c - 1) / c)^k`.
  have k_steps : ∀ k (J : Finset ι), J ⊆ I →
      ∃ D : Finset V, D.card ≤ k ∧
        c ^ k * (J.filter fun i => ∀ v ∈ D, v ∉ F i).card ≤ (c - 1) ^ k * J.card := by
    intro k
    induction k with
    | zero =>
      intro J _
      exact ⟨∅, by simp, by simp⟩
    | succ k ih =>
      intro J hJI
      obtain ⟨D, hDc, hshrink⟩ := ih J hJI
      let J' := J.filter fun i => ∀ v ∈ D, v ∉ F i
      obtain ⟨v, hv⟩ := greedy_hit J' ((filter_subset _ _).trans hJI)
      refine ⟨insert v D, (card_insert_le v D).trans (Nat.add_le_add_right hDc 1), ?_⟩
      have hfeq : (J.filter fun i => ∀ w ∈ insert v D, w ∉ F i) =
          J'.filter fun i => v ∉ F i := by
        ext i
        simp only [J', mem_filter, mem_insert, forall_eq_or_imp, and_assoc]
        tauto
      rw [hfeq, pow_succ, pow_succ]
      calc
        c ^ k * c * (J'.filter fun i => v ∉ F i).card
            = c ^ k * (c * (J'.filter fun i => v ∉ F i).card) := by ring
        _ ≤ c ^ k * ((c - 1) * J'.card) := Nat.mul_le_mul_left _ hv
        _ = (c - 1) * (c ^ k * J'.card) := by ring
        _ ≤ (c - 1) * ((c - 1) ^ k * J.card) := Nat.mul_le_mul_left _ hshrink
        _ = (c - 1) ^ k * (c - 1) * J.card := by ring
  -- `q` rounds of `2 * c` steps shrink `I` below `1`.
  have hgreedy : ∀ r (J : Finset ι), J ⊆ I → J.card < 4 ^ r →
      ∃ D : Finset V, D.card ≤ r * (2 * c) ∧ ∀ i ∈ J, ∃ v ∈ D, v ∈ F i := by
    intro r
    induction r with
    | zero =>
      intro J _ hJ
      have hJe : J = ∅ := card_eq_zero.mp (by simpa using hJ)
      exact ⟨∅, by simp, fun i hi => by simp [hJe] at hi⟩
    | succ r ih =>
      intro J hJI hJ
      obtain ⟨D₁, hD₁, hsh⟩ := k_steps (2 * c) J hJI
      let J₁ := J.filter fun i => ∀ v ∈ D₁, v ∉ F i
      have hJ₁_lt : J₁.card < 4 ^ r := by
        by_contra hge
        push Not at hge
        have hc_le : 4 * (c - 1) ^ (2 * c) ≤ c ^ (2 * c) := pow_four_shrink hc
        have hpow_pos : 0 < c ^ (2 * c) := Nat.pow_pos hc
        have hr_le : 4 ^ (r + 1) * (c - 1) ^ (2 * c) ≤ c ^ (2 * c) * J₁.card := by
          calc
            4 ^ (r + 1) * (c - 1) ^ (2 * c) = 4 ^ r * (4 * (c - 1) ^ (2 * c)) := by
              rw [pow_succ]; ring
            _ ≤ 4 ^ r * c ^ (2 * c) := Nat.mul_le_mul_left _ hc_le
            _ ≤ J₁.card * c ^ (2 * c) := Nat.mul_le_mul_right _ hge
            _ = c ^ (2 * c) * J₁.card := mul_comm _ _
        have hcardc_le : c ^ (2 * c) * J₁.card ≤ (c - 1) ^ (2 * c) * J.card := hsh
        by_cases hc1 : c = 1
        · subst hc1
          simp only [Nat.sub_self, one_pow, one_mul] at hsh
          have hpow_eq : 0 ^ 2 = 0 := rfl
          rw [hpow_eq, zero_mul] at hsh
          have hJ₁0 : J₁.card = 0 := Nat.eq_zero_of_le_zero hsh
          have h4pos : 0 < 4 ^ r := by positivity
          omega
        · have hcm1_pos : 0 < (c - 1) ^ (2 * c) := Nat.pow_pos (by omega)
          have hle : 4 ^ (r + 1) ≤ J.card :=
            Nat.le_of_mul_le_mul_right (hr_le.trans (hcardc_le.trans_eq (mul_comm _ _))) hcm1_pos
          omega
      obtain ⟨D₂, hD₂, hhit₂⟩ := ih J₁ ((filter_subset _ _).trans hJI) hJ₁_lt
      refine ⟨D₁ ∪ D₂, (card_union_le D₁ D₂).trans ?_, fun i hi => ?_⟩
      · rw [Nat.succ_mul]; omega
      · by_cases hi1 : i ∈ J₁
        · obtain ⟨v, hv, hFv⟩ := hhit₂ i hi1
          exact ⟨v, mem_union_right _ hv, hFv⟩
        · simp only [J₁, mem_filter, hi, true_and, not_forall, Classical.not_not] at hi1
          obtain ⟨v, hv, hFv⟩ := hi1
          exact ⟨v, mem_union_left _ hv, hFv⟩
  exact hgreedy q I Subset.rfl hq

private lemma mark_supports {G ι : Type*} [Fintype ι]
    {V : Finset G} [Nonempty V] {d k c q : ℕ}
    (hc : V.card ≤ c * d) (pc : 0 < c) (pd : 0 < d) (hq : Fintype.card ι * d ^ k < 4 ^ q)
    (s : ι → Fin (d ^ k) → Finset G)
    (sub : ∀ i j, s i j ⊆ V) (sz : ∀ i j, (s i j).card ≤ k)
    (dis : ∀ i a b x, x ∈ s i a → x ∈ s i b → a = b) :
    ∃ P : Finset G, P.card ≤ k * (q * (2 * c)) ∧ ∀ i, ∃ j, s i j ⊆ P := by
  classical
  induction k with
  | zero =>
    refine ⟨∅, by simp, fun i => ?_⟩
    let j : Fin (d ^ 0) := ⟨0, by simp⟩
    exact ⟨j, by rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (sz i j))]⟩
  | succ k ih =>
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (d ^ k) × Fin d) ≤ Fintype.card (Fin (d ^ (k + 1))) by
        simp [pow_succ])
    let T (z : ι × Fin (d ^ k)) (a : Fin d) := s z.1 (f (z.2, a))
    let F (z : ι × Fin (d ^ k)) : Finset V := univ.filter fun x : V =>
      ∃ a, T z a = ∅ ∨ x.val ∈ T z a
    have size (z : ι × Fin (d ^ k)) (_ : z ∈ (univ : Finset (ι × Fin (d ^ k)))) :
        Fintype.card V ≤ c * (F z).card := by
      by_cases h : ∃ a, T z a = ∅
      · obtain ⟨a, ha⟩ := h
        have eq : F z = univ := eq_univ_of_forall fun _ =>
          mem_filter.mpr ⟨mem_univ _, a, .inl ha⟩
        rw [eq, card_univ]
        exact Nat.le_mul_of_pos_left _ pc
      push Not at h
      choose g hg using h
      let w (a : Fin d) : V := ⟨g a, sub _ _ (hg a)⟩
      have inj : Function.Injective w := by
        intro a b e
        have e' : g a = g b := congrArg Subtype.val e
        have hm : g a ∈ T z b := e' ▸ hg b
        exact (Prod.mk.inj (f.injective (dis _ _ _ _ (hg a) hm))).2
      have le : d ≤ (F z).card := by
        have sub' : univ.image w ⊆ F z := image_subset_iff.mpr fun a _ =>
          mem_filter.mpr ⟨mem_univ _, a, .inr (hg a)⟩
        simpa [card_image_of_injective _ inj] using card_le_card sub'
      rw [Fintype.card_coe]
      exact hc.trans (Nat.mul_le_mul_left c le)
    have budget : Fintype.card ι * d ^ k < 4 ^ q :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pd (Nat.le_succ _))) hq
    obtain ⟨D, hD, hit⟩ := hit_every (I := univ) F pc size (by simpa using budget)
    have pick (z : ι × Fin (d ^ k)) :
        ∃ x : V, ∃ a, x ∈ D ∧ (T z a = ∅ ∨ x.val ∈ T z a) := by
      obtain ⟨x, hx, h⟩ := hit z (mem_univ _)
      obtain ⟨a, ha⟩ := (mem_filter.mp h).2
      exact ⟨x, a, hx, ha⟩
    choose x a hx ha using pick
    let b (i : ι) (j : Fin (d ^ k)) := f (j, a (i, j))
    let u (i : ι) (j : Fin (d ^ k)) := (s i (b i j)).erase (x (i, j)).val
    have sm (i j) : (u i j).card ≤ k := by
      have h : s i (b i j) = ∅ ∨ (x (i, j)).val ∈ s i (b i j) := ha (i, j)
      unfold u
      rcases h with h | h
      · simp [h]
      have := sz i (b i j)
      rw [card_erase_of_mem h]
      omega
    obtain ⟨P, hP, take⟩ := ih budget u (fun i j => (erase_subset _ _).trans (sub i _)) sm
      (fun i j l v h g => (Prod.mk.inj (f.injective
        (dis i (b i j) (b i l) v (mem_erase.mp h).2 (mem_erase.mp g).2))).1)
    refine ⟨P ∪ D.image Subtype.val, (card_union_le _ _).trans ?_, fun i => ?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hP (card_image_le.trans hD)
    obtain ⟨j, hj⟩ := take i
    refine ⟨b i j, fun z hz => ?_⟩
    by_cases eq : z = (x (i, j)).val
    · exact mem_union_right _ (mem_image.mpr ⟨_, hx _, eq.symm⟩)
    exact mem_union_left _ (hj (mem_erase.mpr ⟨eq, hz⟩))

/-- Richness: every small hitting set leaves a disjoint support `S ⊆ V` satisfying `R`. -/
def Rich {G : Type*} (V : Finset G) (d k : ℕ) (R : Finset G → Prop) : Prop :=
  ∀ T : Finset G, T.card ≤ k * d ^ k →
    ∃ S ⊆ V, S.Nonempty ∧ S.card ≤ k ∧ R S ∧ Disjoint S T

private lemma family_of_rich {G : Type*} {V : Finset G} {d k : ℕ}
    {R : Finset G → Prop} (h : Rich V d k R) :
    ∃ s : Fin (d ^ k) → Finset G, (∀ j, s j ⊆ V) ∧ (∀ j, (s j).card ≤ k) ∧
      (∀ j, R (s j)) ∧ ∀ a b x, x ∈ s a → x ∈ s b → a = b := by
  classical
  let F := V.powerset.powerset.filter fun U =>
    (∀ S ∈ U, S.Nonempty ∧ S.card ≤ k ∧ R S) ∧
    (∀ S ∈ U, ∀ T ∈ U, ∀ x ∈ S, x ∈ T → S = T)
  have fe : ∅ ∈ F := by simp [F]
  obtain ⟨U, hu, best⟩ := F.exists_max_image card ⟨_, fe⟩
  obtain ⟨sub, hU, dis⟩ := mem_filter.mp hu
  have uv := mem_powerset.mp sub
  have big : d ^ k ≤ U.card := by
    by_contra hlt
    push Not at hlt
    have le : (U.biUnion id).card ≤ k * d ^ k := by
      rw [mul_comm]
      exact (card_biUnion_le_card_mul _ _ k (fun S hS => (hU S hS).2.1)).trans
        (Nat.mul_le_mul_right _ hlt.le)
    obtain ⟨S, sv, sn, sk, sr, st⟩ := h _ le
    have sep (T) (ht : T ∈ U) (x) (xs : x ∈ S) (xt : x ∈ T) : False :=
      disjoint_left.mp st xs (mem_biUnion.mpr ⟨T, ht, xt⟩)
    have fresh : S ∉ U := by
      obtain ⟨x, hx⟩ := sn
      exact fun t => sep _ t x hx hx
    have ok : insert S U ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr sv) uv), ?_, ?_⟩
      · intro T ht
        rcases mem_insert.mp ht with rfl | ht
        · exact ⟨sn, sk, sr⟩
        exact hU _ ht
      intro B hb C hc x xb xc
      rcases mem_insert.mp hb with hb1 | hb1 <;> rcases mem_insert.mp hc with hc1 | hc1
      · exact hb1.trans hc1.symm
      · exact (sep _ hc1 x (hb1 ▸ xb) xc).elim
      · exact (sep _ hb1 x (hc1 ▸ xc) xb).elim
      exact dis _ hb1 _ hc1 _ xb xc
    have := best _ ok
    rw [card_insert_of_notMem fresh] at this
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d ^ k)) ≤ Fintype.card U by simpa using big)
  exact ⟨fun j => (g j).val, fun j => mem_powerset.mp (uv (g j).property),
    fun j => (hU _ (g j).property).2.1, fun j => (hU _ (g j).property).2.2,
    fun a b x hleft hright => g.injective (Subtype.ext (dis _ (g a).property _ (g
        b).property x hleft hright))⟩

/-- Marking supports across a shift family `I`: either a full support is marked in `P`, or a
small transversal `T` of size `≤ k * d ^ k` hits every support. -/
theorem supports {G ι : Type*}
    (V : Finset G) (I : Finset ι) (R : ι → Finset G → Prop) {c d k q : ℕ}
    (hc : V.card ≤ c * d) (pc : 0 < c) (pd : 0 < d) (hq : I.card * d ^ k < 4 ^ q) :
    ∃ P : Finset G, P.card ≤ k * (q * (2 * c)) ∧ ∀ i ∈ I,
      (∃ S ⊆ P, R i S) ∨ ∃ T : Finset G, T.card ≤ k * d ^ k ∧
        ∀ S ⊆ V, S.Nonempty → S.card ≤ k → R i S → ¬ Disjoint S T := by
  classical
  by_cases hn : V.Nonempty
  case neg =>
    refine ⟨∅, by simp, fun i _ => .inr ⟨∅, by simp, ?_⟩⟩
    exact fun _ sub ne => (hn (ne.mono sub)).elim
  have : Nonempty V := hn.to_subtype
  let J := I.filter fun i => Rich V d k (R i)
  choose s sub sz good dis using fun i : J => family_of_rich (mem_filter.mp i.property).2
  obtain ⟨P, hp, hit⟩ := mark_supports hc pc pd
    (show Fintype.card J * d ^ k < 4 ^ q by
      rw [Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_filter_le _ _)) hq)
    (fun i => s i) sub sz dis
  refine ⟨P, hp, fun i hi => ?_⟩
  by_cases h : Rich V d k (R i)
  · let a : J := ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
    obtain ⟨j, hj⟩ := hit a
    exact .inl ⟨_, hj, good a j⟩
  right
  unfold Rich at h
  push Not at h
  exact h

end GreedyHit

/-! ### Generalized `matching` (`qMax` arbitrary, including `qMax = 6`) -/

section Matching

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Either `h` itself has small cost in `P ∪ D`, or a small hitting set `T ⊆ V` intersects
every short-sums relation for `h`. -/
def ShiftDichotomy (qMax coeff : ℕ) (V E₀ P D : Finset G) (r m : ℕ) (h : G) : Prop :=
  Cost2 E₀ (P ∪ D) (r + qMax + coeff) h ∨
  ∃ T ⊆ V, T.card ≤ m ∧
    ∀ y ∈ V, ∀ s : Multiset G, s.card ≤ qMax → (∀ a ∈ s, a ∈ V) →
      Cost2 E₀ P r (h + coeff • y - s.sum) → y ∈ T ∨ ∃ a ∈ s, a ∈ T

/-- One bounded set of marks gives the cost or hitting-set alternative for every shift. -/
lemma exists_shift_marks (qMax coeff : ℕ) (V H E₀ P : Finset G)
    (hE₀_mem : (0 : G) ∈ E₀) (hsym : ∀ x ∈ E₀, -x ∈ E₀)
    {r c d q : ℕ} (hc : V.card ≤ c * d) (pc : 0 < c) (pd : 0 < d)
    (hq : H.card * d ^ (qMax + 1) < 4 ^ q) :
    ∃ D : Finset G, D.card ≤ (qMax + 1) * (q * (2 * c)) ∧
      ∀ h ∈ H, ShiftDichotomy qMax coeff V E₀ P D r ((qMax + 1) * d ^ (qMax + 1)) h := by
  classical
  let shortRelation (h : G) (S : Finset G) :=
    ∃ y ∈ V, ∃ s : Multiset G, s.card ≤ qMax ∧ (∀ a ∈ s, a ∈ V) ∧
      Cost2 E₀ P r (h + coeff • y - s.sum) ∧ S = insert y s.toFinset
  obtain ⟨D, sz, good⟩ := supports V H shortRelation hc pc pd hq
  refine ⟨D, sz, fun h hh => ?_⟩
  rcases good h hh with ⟨S, sub, y, _, s, le, _, e, rfl⟩ | ⟨T, ct, hit⟩
  · left
    have hy : y ∈ D := sub (mem_insert_self _ _)
    have hs : ∀ a ∈ s, a ∈ D :=
      fun a ha => sub (mem_insert_of_mem (Multiset.mem_toFinset.mpr ha))
    have hcy : Cost2 E₀ D coeff (coeff • y) := by
      have hrep : (Multiset.replicate coeff y).sum = coeff • y := by simp
      rw [← hrep]
      simpa using Cost2.sum_multiset (E₀ := E₀) (P := D) hE₀_mem
        (s := Multiset.replicate coeff y) (fun z hz =>
          (Multiset.eq_of_mem_replicate hz).symm ▸ hy)
    have hdiff : Cost2 E₀ D (s.card + coeff) (s.sum - coeff • y) :=
      (Cost2.sum_multiset hE₀_mem hs).minus hsym hcy
    have t := (e.up hE₀_mem (show P ⊆ P ∪ D from subset_union_left) le_rfl).plus
      (hdiff.up hE₀_mem (show D ⊆ P ∪ D from subset_union_right) (by omega :
        s.card + coeff ≤ qMax + coeff))
    have hrw : r + (qMax + coeff) = r + qMax + coeff := by omega
    rw [hrw, show h + coeff • y - s.sum + (s.sum - coeff • y) = h by abel] at t
    exact t
  · right
    refine ⟨T ∩ V, inter_subset_right, (card_le_card inter_subset_left).trans ct, ?_⟩
    intro y hy s le sub e
    have sv : insert y s.toFinset ⊆ V :=
      insert_subset hy (fun _ ha => sub _ (Multiset.mem_toFinset.mp ha))
    have size : (insert y s.toFinset).card ≤ qMax + 1 :=
      (card_insert_le _ _).trans (by have := Multiset.toFinset_card_le s; omega)
    have n := hit _ sv (insert_nonempty _ _) size ⟨y, hy, s, le, sub, e, rfl⟩
    obtain ⟨a, ha, at'⟩ := not_disjoint_iff.mp n
    have mem := mem_inter.mpr ⟨at', sv ha⟩
    rcases mem_insert.mp ha with rfl | ha
    · exact .inl mem
    exact .inr ⟨_, Multiset.mem_toFinset.mp ha, mem⟩

/-- Standard coefficient-`1` short-sums matching outcome (for arbitrary `qMax`). -/
def Matches (qMax : ℕ) (V E₀ P Q : Finset G) (r m n : ℕ) (h : G) : Prop :=
  ∃ X : Finset G, X.card ≤ (2 * m + 1) ^ n ∧
    ∀ y ∈ V, ∀ s : Multiset G, s.card = n → (∀ a ∈ s, a ∈ V) →
      Cost2 E₀ P r (h + y - s.sum) →
      (∃ x ∈ X, Cost2 E₀ Q (2 * r + qMax + 1) (y - x)) ∨
      (∃ a ∈ s, Cost2 E₀ Q (2 * r + qMax + 1) (y - a)) ∨
      (∃ w ≤ s, w.card + 2 ≤ n ∧ Cost2 E₀ Q (2 * r + qMax + 1) (h - w.sum))

private lemma tree_coeff1 {qMax : ℕ} {V H E₀ P D : Finset G}
    (hE₀_mem : (0 : G) ∈ E₀) (hsym : ∀ x ∈ E₀, -x ∈ E₀) (z : (0 : G) ∈ V)
    {r m : ℕ} (cases : ∀ u ∈ H - qMax • V, ShiftDichotomy qMax 1 V E₀ P D r m u)
    {n : ℕ} (le : n ≤ qMax) {h : G} (hh : h ∈ H - (qMax - n) • V) :
    Matches qMax V E₀ P (P ∪ D) r m n h := by
  classical
  induction n generalizing h with
  | zero =>
    refine ⟨{-h}, by simp, fun y _ s hc _ e => .inl ⟨_, mem_singleton_self _, ?_⟩⟩
    have t := e.up hE₀_mem (show P ⊆ P ∪ D from subset_union_left) (by omega :
      r ≤ 2 * r + qMax + 1)
    rw [Multiset.card_eq_zero.mp hc, Multiset.sum_zero, sub_zero] at t
    rwa [sub_neg_eq_add, add_comm y h]
  | succ n ih =>
    have hh' : h ∈ H - qMax • V :=
      sub_subset_sub Subset.rfl (nsmul_subset_nsmul_of_zero z (by omega :
        qMax - (n + 1) ≤ qMax)) hh
    rcases cases _ hh' with low | ⟨T, tv, sz, hit⟩
    · refine ⟨∅, by simp, fun y _ s hc _ e => .inr ?_⟩
      by_cases hn : n = 0
      · subst n
        obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc
        refine .inl ⟨a, by simp, ?_⟩
        have t := (e.up hE₀_mem (show P ⊆ P ∪ D from subset_union_left) le_rfl).minus hsym low
        rw [Multiset.sum_singleton, show h + y - a - h = y - a by abel] at t
        exact t.up hE₀_mem Subset.rfl (by omega)
      · exact .inr ⟨0, Multiset.zero_le _, by simp; omega,
          by simpa using (low.up hE₀_mem Subset.rfl (by omega : r + qMax +
            1 ≤ 2 * r + qMax + 1))⟩
    · have step (a : G) (ha : a ∈ T) : Matches qMax V E₀ P (P ∪ D) r m n (h - a) := by
        apply ih (by omega)
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hh
        have mem : v + a ∈ (qMax - n) • V := by
          have := add_mem_add hv (tv ha)
          rwa [← succ_nsmul, show qMax - (n + 1) + 1 = qMax - n by omega] at this
        exact mem_sub.mpr ⟨_, hu, _, mem, by abel⟩
      unfold Matches at step
      choose X size use using step
      refine ⟨T ∪ T.attach.biUnion (fun a => X a.1 a.2), (card_union_le _ _).trans ?_, ?_⟩
      · have hbi : (T.attach.biUnion fun a => X a.1 a.2).card ≤ T.card * (2 * m + 1) ^ n := by
          calc
            (T.attach.biUnion fun a => X a.1 a.2).card
                ≤ T.attach.card * (2 * m + 1) ^ n :=
              card_biUnion_le_card_mul _ _ _ fun a _ => size a.1 a.2
            _ = T.card * (2 * m + 1) ^ n := by simp
        have p : 1 ≤ (2 * m + 1) ^ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
        rw [pow_succ]
        nlinarith only [hbi, sz, Nat.mul_le_mul_right ((2 * m + 1) ^ n) sz,
          Nat.mul_le_mul_left m p, p]
      intro y hy s hc hs e
      have e1 : Cost2 E₀ P r (h + (1 : ℕ) • y - s.sum) := by simpa using e
      rcases hit y hy s (by omega) hs e1 with yt | ⟨a, ha, at'⟩
      · exact .inl ⟨y, mem_union_left _ yt, by rw [sub_self]; exact Cost2.zero hE₀_mem _ _⟩
      obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.card_cons] at hc
      rw [Multiset.sum_cons, show h + y - (a + b.sum) = h - a + y - b.sum by abel] at e
      rcases use a at' y hy b (by omega) (fun t ht => hs _ (Multiset.mem_cons_of_mem ht)) e with
        ⟨x, hx, xl⟩ | ⟨x, hx, xl⟩ | ⟨w, wb, wl, we⟩
      · exact .inl ⟨x, mem_union_right _ (mem_biUnion.mpr ⟨⟨a,
          at'⟩, mem_attach _ _, hx⟩), xl⟩
      · exact .inr (.inl ⟨x, Multiset.mem_cons_of_mem hx, xl⟩)
      · exact .inr (.inr ⟨a ::ₘ w,
          Multiset.cons_le_cons _ wb, by rw [Multiset.card_cons]; omega,
          by rwa [Multiset.sum_cons, show h - (a + w.sum) = h - a - w.sum by abel]⟩)

/-- Short-sum matching for arbitrary `qMax`: with a single Pool-1 mark set `D` of size `≤ (qMax
+ 1) * q * (2 * c)`, every shift `h ∈ H` and every length `n ≤ qMax` satisfies `Matches qMax V
E₀ P (P ∪ D) r ((qMax + 1) * d^(qMax + 1)) n h`. -/
theorem matching (qMax : ℕ) (V H E₀ P : Finset G)
    (hE₀_mem : (0 : G) ∈ E₀) (hsym : ∀ x ∈ E₀, -x ∈ E₀) (z : (0 : G) ∈ V)
    {r c d q : ℕ} (hc : V.card ≤ c * d) (pc : 0 < c) (pd : 0 < d)
    (hq : (H - qMax • V).card * d ^ (qMax + 1) < 4 ^ q) :
    ∃ D : Finset G, D.card ≤ (qMax + 1) * (q * (2 * c)) ∧
      ∀ h ∈ H, ∀ n ≤ qMax,
        Matches qMax V E₀ P (P ∪ D) r ((qMax + 1) * d ^ (qMax + 1)) n h := by
  obtain ⟨D, sz, test⟩ :=
    exists_shift_marks qMax 1 V (H - qMax • V) E₀ P hE₀_mem hsym hc pc pd hq
  refine ⟨D, sz, fun h hh n le => tree_coeff1 hE₀_mem hsym z test le ?_⟩
  simpa using sub_mem_sub hh (zero_mem_nsmul_of_zero z (qMax - n))

/-! ### Coefficient-`2` short-sums matching variant -/

/-- Suppose that `h + 2 • y` agrees with the sum of `n` letters up to the initial error. With
the enlarged error allowance, either `2 • y` is close to an element of a fixed exceptional set,
or it matches a sum of at most two of the letters, or `h` matches a sum that leaves at least
three letters unused. -/
def MatchesCoeff2 (qMax : ℕ) (V E₀ P Q : Finset G) (r m n : ℕ) (h : G) : Prop :=
  ∃ X : Finset G, X.card ≤ (2 * m + 1) ^ n ∧
    ∀ y ∈ V, ∀ s : Multiset G, s.card = n → (∀ a ∈ s, a ∈ V) →
      Cost2 E₀ P r (h + (2 : ℕ) • y - s.sum) →
      (∃ x ∈ X, Cost2 E₀ Q (2 * r + qMax + 2) ((2 : ℕ) • y - x)) ∨
      (∃ w ≤ s, w.card ≤ 2 ∧ Cost2 E₀ Q (2 * r + qMax + 2) ((2 : ℕ) • y - w.sum)) ∨
      (∃ w ≤ s, w.card + 3 ≤ n ∧ Cost2 E₀ Q (2 * r + qMax + 2) (h - w.sum))

private lemma tree_coeff2 {qMax : ℕ} {V H E₀ P D : Finset G}
    (hE₀_mem : (0 : G) ∈ E₀) (hsym : ∀ x ∈ E₀, -x ∈ E₀) (z : (0 : G) ∈ V)
    {r m : ℕ} (cases : ∀ u ∈ H - qMax • V, ShiftDichotomy qMax 2 V E₀ P D r m u)
    {n : ℕ} (le : n ≤ qMax) {h : G} (hh : h ∈ H - (qMax - n) • V) :
    MatchesCoeff2 qMax V E₀ P (P ∪ D) r m n h := by
  classical
  induction n generalizing h with
  | zero =>
    refine ⟨{-h}, by simp, fun y _ s hc _ e => .inl ⟨-h, mem_singleton_self _, ?_⟩⟩
    have t := e.up hE₀_mem (show P ⊆ P ∪ D from subset_union_left) (by omega :
      r ≤ 2 * r + qMax + 2)
    rw [Multiset.card_eq_zero.mp hc, Multiset.sum_zero, sub_zero] at t
    rwa [sub_neg_eq_add, add_comm ((2 : ℕ) • y) h]
  | succ n ih =>
    have hh' : h ∈ H - qMax • V :=
      sub_subset_sub Subset.rfl (nsmul_subset_nsmul_of_zero z (by omega :
        qMax - (n + 1) ≤ qMax)) hh
    rcases cases _ hh' with low | ⟨T, tv, sz, hit⟩
    · refine ⟨∅, by simp, fun y _ s hc _ e => .inr ?_⟩
      by_cases hn : n + 1 ≤ 2
      · left
        refine ⟨s, le_rfl, by omega, ?_⟩
        have t := (e.up hE₀_mem (show P ⊆ P ∪ D from subset_union_left) le_rfl).minus hsym low
        rw [show h + (2 : ℕ) • y - s.sum - h = (2 : ℕ) • y - s.sum by abel] at t
        exact t.up hE₀_mem Subset.rfl (by omega)
      · right
        exact ⟨0, Multiset.zero_le _, by simp; omega,
          by simpa using (low.up hE₀_mem Subset.rfl (by omega : r + qMax +
            2 ≤ 2 * r + qMax + 2))⟩
    · have step (a : G) (ha : a ∈ T) : MatchesCoeff2 qMax V E₀ P (P ∪ D) r m n (h - a) := by
        apply ih (by omega)
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hh
        have mem : v + a ∈ (qMax - n) • V := by
          have := add_mem_add hv (tv ha)
          rwa [← succ_nsmul, show qMax - (n + 1) + 1 = qMax - n by omega] at this
        exact mem_sub.mpr ⟨_, hu, _, mem, by abel⟩
      unfold MatchesCoeff2 at step
      choose X size use using step
      refine ⟨(T.image fun y => (2 : ℕ) • y) ∪ T.attach.biUnion (fun a => X a.1 a.2),
        (card_union_le _ _).trans ?_, ?_⟩
      · have hbi : (T.attach.biUnion fun a => X a.1 a.2).card ≤ T.card * (2 * m + 1) ^ n := by
          calc
            (T.attach.biUnion fun a => X a.1 a.2).card
                ≤ T.attach.card * (2 * m + 1) ^ n :=
              card_biUnion_le_card_mul _ _ _ fun a _ => size a.1 a.2
            _ = T.card * (2 * m + 1) ^ n := by simp
        have hTi : (T.image fun y => (2 : ℕ) • y).card ≤ T.card := card_image_le
        have p : 1 ≤ (2 * m + 1) ^ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
        rw [pow_succ]
        nlinarith only [hbi, hTi, sz, Nat.mul_le_mul_right ((2 * m + 1) ^ n) sz,
          Nat.mul_le_mul_left m p, p]
      intro y hy s hc hs e
      rcases hit y hy s (by omega) hs e with yt | ⟨a, ha, at'⟩
      · exact .inl ⟨(2 : ℕ) • y, mem_union_left _ (mem_image_of_mem _ yt),
          by rw [sub_self]; exact Cost2.zero hE₀_mem _ _⟩
      obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.card_cons] at hc
      rw [Multiset.sum_cons,
        show h + (2 : ℕ) • y - (a + b.sum) = h - a + (2 : ℕ) • y - b.sum by abel] at e
      rcases use a at' y hy b (by omega) (fun t ht => hs _ (Multiset.mem_cons_of_mem ht)) e with
        ⟨x, hx, xl⟩ | ⟨w, wb, wl, we⟩ | ⟨w, wb, wl, we⟩
      · exact .inl ⟨x, mem_union_right _ (mem_biUnion.mpr ⟨⟨a,
          at'⟩, mem_attach _ _, hx⟩), xl⟩
      · exact .inr (.inl ⟨w, wb.trans (Multiset.le_cons_self _ _), wl, we⟩)
      · exact .inr (.inr ⟨a ::ₘ w,
          Multiset.cons_le_cons _ wb, by rw [Multiset.card_cons]; omega,
          by rwa [Multiset.sum_cons, show h - (a + w.sum) = h - a - w.sum by abel]⟩)

/-- Coefficient-`2` short-sums matching theorem for arbitrary `qMax` (use `qMax = 5` in Case
A). -/
theorem matching_coeff2 (qMax : ℕ) (V H E₀ P : Finset G)
    (hE₀_mem : (0 : G) ∈ E₀) (hsym : ∀ x ∈ E₀, -x ∈ E₀) (z : (0 : G) ∈ V)
    {r c d q : ℕ} (hc : V.card ≤ c * d) (pc : 0 < c) (pd : 0 < d)
    (hq : (H - qMax • V).card * d ^ (qMax + 1) < 4 ^ q) :
    ∃ D : Finset G, D.card ≤ (qMax + 1) * (q * (2 * c)) ∧
      ∀ h ∈ H, ∀ n ≤ qMax,
        MatchesCoeff2 qMax V E₀ P (P ∪ D) r ((qMax + 1) * d ^ (qMax + 1)) n h := by
  obtain ⟨D, sz, test⟩ :=
    exists_shift_marks qMax 2 V (H - qMax • V) E₀ P hE₀_mem hsym hc pc pd hq
  refine ⟨D, sz, fun h hh n le => tree_coeff2 hE₀_mem hsym z test le ?_⟩
  simpa using sub_mem_sub hh (zero_mem_nsmul_of_zero z (qMax - n))

end Matching

end TripleSums
