/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.ClosedBoxes
public import Mathlib.Tactic

/-!
We bound the least prime factor of the group order in terms of a closed Cartesian box. (Section
3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Filter Finset
open scoped Pointwise

/-! ### Sumset and `ballOn` helpers -/

/-- The sum of an `h`-tuple of elements of `A` lies in the `h`-fold Minkowski sumset `h • A`.
-/
lemma sum_mem_nsmul_of_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {h : ℕ} {u : Fin h → G} (hu : ∀ i, u i ∈ A) :
    ∑ i, u i ∈ h • A := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.sum_univ_succ, succ_nsmul']
    exact Finset.add_mem_add (hu 0) (ih fun i => hu i.succ)

/-- Every element of `k • A` is the sum of a `k`-tuple of elements of `A`. -/
lemma exists_tuple_of_mem_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {k : ℕ} {t : G} (ht : t ∈ k • A) :
    ∃ u : Fin k → G, (∀ i, u i ∈ A) ∧ ∑ i, u i = t := by
  induction k generalizing t with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at ht
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [ht]⟩
  | succ k ih =>
    rw [succ_nsmul'] at ht
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp ht
    obtain ⟨u, hu, rfl⟩ := ih hb
    refine ⟨Fin.cons a u, fun i => Fin.cases ha hu i, ?_⟩
    simp [Fin.sum_univ_succ]

/-- Membership in an iterated pointwise sum of finsets is equivalent to choosing one element
from each summand. -/
lemma mem_finset_sum_iff {ι G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset ι) (S : ι → Finset G) (t : G) :
    t ∈ ∑ i ∈ s, S i ↔ ∃ z : ι → G, (∀ i ∈ s, z i ∈ S i) ∧
      ∑ i ∈ s, z i = t := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp only [Finset.sum_empty, Finset.mem_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, exists_const, eq_comm]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.mem_add]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (ih y).mp hy
      refine ⟨Function.update z a x, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa using hx
        · have hne : i ≠ a := fun h => ha (h ▸ hi)
          simpa [hne] using hz i hi
      · rw [Finset.sum_insert ha, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [hne]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z a, hz a (Finset.mem_insert_self a s), ∑ i ∈ s, z i,
        (ih _).mpr ⟨z, fun i hi => hz i (Finset.mem_insert_of_mem hi), rfl⟩,
        (Finset.sum_insert ha).symm⟩

/-- Pointwise `k`-fold sumset of a translate `{x} + F` equals `{k • x} + k • F`. -/
lemma nsmul_singleton_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (k : ℕ) (x : G) (F : Finset G) :
    k • ({x} + F) = {k • x} + k • F := by
  induction k with
  | zero =>
    ext a; simp
  | succ k ih =>
    rw [succ_nsmul', ih, succ_nsmul', succ_nsmul']
    calc ({x} + F) + ({k • x} + k • F)
        = ({x} + {k • x}) + (F + k • F) := by ac_rfl
      _ = {x + k • x} + (F + k • F) := by rw [Finset.singleton_add_singleton]

/-- If `U ⊆ {x} + F`, then `(k • U).card ≤ (k • F).card`. -/
lemma card_nsmul_le_of_subset_translate {G : Type*} [AddCommGroup G] [DecidableEq G]
    {U F : Finset G} {x : G} (hsub : U ⊆ {x} + F) (k : ℕ) :
    (k • U).card ≤ (k • F).card := by
  have hk_sub : k • U ⊆ {k • x} + k • F := by
    rw [← nsmul_singleton_add]
    exact Finset.nsmul_subset_nsmul_left hsub
  calc (k • U).card ≤ ({k • x} + k • F).card := Finset.card_le_card hk_sub
    _ = (k • F).card := by simp

/-- For nonempty `F`, `(m • F).card ≤ (n • F).card` whenever `m ≤ n`. -/
lemma card_nsmul_mono {G : Type*} [AddCommGroup G] [DecidableEq G]
    {F : Finset G} (hne : F.Nonempty) {m n : ℕ} (hmn : m ≤ n) :
    (m • F).card ≤ (n • F).card := by
  obtain ⟨a, ha⟩ := hne
  have hsub : {(n - m) • a} + m • F ⊆ n • F := by
    have hn_sub : {(n - m) • a} ⊆ (n - m) • F := by
      rw [Finset.singleton_subset_iff]
      exact Finset.nsmul_mem_nsmul ha
    have hn_eq : (n - m) • F + m • F = n • F := by
      rw [← add_nsmul, Nat.sub_add_cancel hmn]
    rw [← hn_eq]
    exact Finset.add_subset_add_right hn_sub
  calc (m • F).card = ({(n - m) • a} + m • F).card := by simp
    _ ≤ (n • F).card := Finset.card_le_card hsub

/-- Coarse polynomial bound `(k • A).card ≤ (k + 1) ^ A.card`. -/
lemma card_nsmul_le_pow {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (k : ℕ) :
    (k • A).card ≤ (k + 1) ^ A.card := by
  classical
  let f : (A → Fin (k + 1)) → G := fun c => ∑ a : A, (c a).val • a.val
  have hsub : k • A ⊆ Finset.univ.image f := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := exists_tuple_of_mem_nsmul ht
    let c : A → Fin (k + 1) := fun a =>
      ⟨(Finset.univ.filter fun i : Fin k => u i = a.val).card,
        Nat.lt_succ_of_le (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) _)⟩
    refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
    change ∑ a : A, (Finset.univ.filter fun i : Fin k => u i = a.val).card • a.val = ∑ i, u i
    rw [Finset.sum_coe_sort A (fun x => (Finset.univ.filter fun i : Fin k => u i = x).card • x)]
    trans ∑ x ∈ A, ∑ i ∈ Finset.univ.filter (fun i : Fin k => u i = x), u i
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const]
    · exact Finset.sum_fiberwise_of_maps_to (fun i _ => hu i) u
  calc (k • A).card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (A → Fin (k + 1))).card := Finset.card_image_le
    _ = (k + 1) ^ A.card := by simp

/-! ### Proposition 2.1: `closedBox_of_uniform` -/

/-- Any `(h, 2)`-uniform set `A` forms a sum-closed `h`-fold Cartesian box `A ^ h`. -/
theorem closedBox_of_uniform
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {h : ℕ} (hunif : Uniform A h 2) :
    ClosedBox (fun _ : Fin h => A) := by
  intro u hu
  let m : Multiset G := ↑(List.ofFn u)
  have hm_sum : m.sum = ∑ i : Fin h, u i := by
    simp [m, List.sum_ofFn]
  have hmem : ∑ i : Fin h, u i ∈ h • A := sum_mem_nsmul_of_mem hu
  obtain ⟨W, hW_card, hW⟩ := hunif (∑ i, u i) hmem
  have hW_gt : 1 < W.card := by omega
  obtain ⟨m₁, hm₁, m₂, hm₂, hne12⟩ := Finset.one_lt_card.mp hW_gt
  obtain ⟨m', hm'_mem, hm'_ne⟩ : ∃ m' ∈ W, m' ≠ m := by
    by_cases hleft : m₁ = m
    · exact ⟨m₂, hm₂, fun hright => hne12 (hleft.trans hright.symm)⟩
    · exact ⟨m₁, hm₁, hleft⟩
  obtain ⟨hm'_card, hm'_sub, hm'_sum⟩ := hW m' hm'_mem
  obtain ⟨l, rfl⟩ := Quotient.exists_rep m'
  have hl_len : l.length = h := by simpa using hm'_card
  let v : Fin h → G := fun i => l[i.val]'(hl_len.symm ▸ i.isLt)
  have hofFn : List.ofFn v = l := by
    apply List.ext_getElem
    · simp [hl_len]
    · intro i hi1 hi2
      simp [v]
  refine ⟨v, fun i => hm'_sub (v i) (Multiset.mem_coe.mpr (List.getElem_mem _)), ?_, ?_⟩
  · intro hvu
    apply hm'_ne
    change (l : Multiset G) = ↑(List.ofFn u)
    rw [← hofFn, hvu]
  · calc ∑ i : Fin h, v i = (List.ofFn v).sum := List.sum_ofFn.symm
      _ = l.sum := by rw [hofFn]
      _ = (l : Multiset G).sum := by simp
      _ = ∑ i : Fin h, u i := hm'_sum

/-! ### Pascal domination for closed boxes -/

section PascalDomination

/-- The slice of tuples in `∏ i, (m i) • V i` summing to `t`. -/
def boxSlice {G : Type*} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    (V : Fin r → Finset G) (m : Fin r → ℕ) (t : G) : Finset (Fin r → G) :=
  (Fintype.piFinset fun i => m i • V i).filter fun z => ∑ i, z i = t

/-- Minimum coordinate of a tuple `m : Fin r → ℕ` (for `0 < r`). -/
def minCoord {r : ℕ} (hr : 0 < r) (m : Fin r → ℕ) : ℕ :=
  (Finset.univ.image m).min' ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)).image m)

lemma minCoord_le {r : ℕ} (hr : 0 < r) (m : Fin r → ℕ) (i : Fin r) :
    minCoord hr m ≤ m i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem m (Finset.mem_univ i))

lemma exists_eq_minCoord {r : ℕ} (hr : 0 < r) (m : Fin r → ℕ) :
    ∃ i : Fin r, m i = minCoord hr m := by
  have hmem := Finset.min'_mem (Finset.univ.image m)
    ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)).image m)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, hi⟩

lemma le_minCoord_iff {r : ℕ} (hr : 0 < r) (m : Fin r → ℕ) (a : ℕ) :
    a ≤ minCoord hr m ↔ ∀ i : Fin r, a ≤ m i := by
  unfold minCoord
  simp [Finset.le_min'_iff]

/-- Pure `ℕ` slice-cardinality induction for a minimal closed `r`-box `V` with `r ≥ 2`. -/
private lemma slice_card_lower
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {r : ℕ} (hr : 2 ≤ r) (V : Fin r → Finset G)
    (hclosed : ClosedBox V)
    (hmin : ∀ W : Fin r → Finset G, (∀ i, W i ⊆ V i) → (∀ i, (W i).Nonempty) →
      ClosedBox W → (∀ i, W i = V i))
    (u : G) (hu : u ∈ V ⟨0, by omega⟩) :
    ∀ (M : ℕ) (m : Fin r → ℕ) (t : G),
      ∑ i, m i = M →
      t ∈ ∑ i, m i • V i →
      (m ⟨0, by omega⟩ = 0 ∨
        t - u ∉ (m ⟨0, by omega⟩ - 1) • V ⟨0, by omega⟩ +
          ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, m i • V i) →
      r ^ minCoord (by omega) m ≤ (r - 1) ^ minCoord (by omega) m * (boxSlice V m t).card := by
  have hr0 : 0 < r := by omega
  let i₀ : Fin r := ⟨0, hr0⟩
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro m t hsum ht hmiss
    set μ := minCoord hr0 m
    by_cases hμ : μ = 0
    · rw [hμ, pow_zero, pow_zero, one_mul]
      obtain ⟨z, hz, hzt⟩ := (mem_finset_sum_iff Finset.univ (fun i => m i • V i) t).mp ht
      exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => hz i (Finset.mem_univ i), hzt⟩⟩
    have hμ_pos : 1 ≤ μ := Nat.pos_of_ne_zero hμ
    have hm_pos : ∀ i : Fin r, 1 ≤ m i := fun i => hμ_pos.trans (minCoord_le hr0 m i)
    have hmiss' : t - u ∉ (m i₀ - 1) • V i₀ + ∑ i ∈ Finset.univ.erase i₀,
      m i • V i := by
      change m i₀ = 0 ∨ _ at hmiss
      exact hmiss.resolve_left (by have := hm_pos i₀; omega)
    let X : Fin r → Finset G := fun j =>
      (V j).filter fun a =>
        t - a ∈ (m j - 1) • V j + ∑ i ∈ Finset.univ.erase j, m i • V i
    have hX_sub : ∀ j, X j ⊆ V j := fun j => Finset.filter_subset _ _
    have hX_ne : ∀ j, (X j).Nonempty := by
      intro j
      have ht' : t ∈ m j • V j + ∑ i ∈ Finset.univ.erase j, m i • V i := by
        rwa [Finset.add_sum_erase Finset.univ (fun i => m i • V i) (Finset.mem_univ j)]
      have hm_eq : m j = (m j - 1) + 1 := by have := hm_pos j; omega
      rw [hm_eq, succ_nsmul', add_assoc] at ht'
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp ht'
      refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩⟩
      have : t - a = b := by rw [← hab]; abel
      rwa [this]
    have hu_not_X : u ∉ X i₀ := fun h => hmiss' (Finset.mem_filter.mp h).2
    have hX_not_closed : ¬ ClosedBox X := by
      intro hXc
      have heq := hmin X hX_sub hX_ne hXc i₀
      exact hu_not_X (heq.symm ▸ hu)
    unfold ClosedBox at hX_not_closed
    push Not at hX_not_closed
    obtain ⟨a, haX, ha_uniq⟩ := hX_not_closed
    have hno_pred : t - ∑ i, a i ∉ ∑ i, (m i - 1) • V i := by
      intro hpred
      obtain ⟨c, hcV, hca, hcsum⟩ := hclosed a (fun i => hX_sub i (haX i))
      have hcX : ∀ j, c j ∈ X j := by
        intro j
        refine Finset.mem_filter.mpr ⟨hcV j, ?_⟩
        have hleft : t - ∑ i, a i ∈
            (m j - 1) • V j + ∑ i ∈ Finset.univ.erase j, (m i - 1) • V i := by
          rwa [Finset.add_sum_erase Finset.univ (fun i => (m i - 1) • V i) (Finset.mem_univ j)]
        have huniv_mem'' : ∑ i ∈ Finset.univ.erase j, c i ∈ ∑ i ∈
          Finset.univ.erase j, V i :=
          (mem_finset_sum_iff _ _ _).mpr ⟨c, fun i _ => hcV i, rfl⟩
        have hadd' := Finset.add_mem_add hleft huniv_mem''
        have huniv_mem' : (m j - 1) • V j + ∑ i ∈ Finset.univ.erase j, (m i - 1) • V i +
            ∑ i ∈ Finset.univ.erase j, V i =
            (m j - 1) • V j + ∑ i ∈ Finset.univ.erase j, m i • V i := by
          rw [add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [add_comm, ← succ_nsmul', Nat.sub_add_cancel (hm_pos i)]
        rw [huniv_mem'] at hadd'
        have huniv_mem : t - c j = (t - ∑ i, a i) + ∑ i ∈ Finset.univ.erase j, c i := by
          rw [← hcsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          abel
        rwa [huniv_mem]
      exact ha_uniq c hcX hca hcsum
    let S : Fin r → Finset (Fin r → G) := fun j =>
      (boxSlice V m t).filter fun z => z j - a j ∈ (m j - 1) • V j
    have hcount : ∑ j : Fin r, (S j).card ≤ (r - 1) * (boxSlice V m t).card := by
      have hswap : ∑ j : Fin r, (S j).card =
          ∑ z ∈ boxSlice V m t, (Finset.univ.filter fun j : Fin r => z ∈ S j).card := by
        simp only [S, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z hz => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [hz]
      rw [hswap]
      calc ∑ z ∈ boxSlice V m t, (Finset.univ.filter fun j : Fin r => z ∈ S j).card
          ≤ ∑ _z ∈ boxSlice V m t, (r - 1) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hlt : (Finset.univ.filter fun j : Fin r => z ∈ S j).card < r := by
              have hss : (Finset.univ.filter fun j : Fin r => z ∈ S j) ⊂ Finset.univ := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.subset_univ _, fun hall => hno_pred ?_⟩
                have hmem : ∀ j : Fin r, z j - a j ∈ (m j - 1) • V j := by
                  intro j
                  have : j ∈ Finset.univ.filter fun j : Fin r => z ∈ S j := by
                    rw [hall]; exact Finset.mem_univ j
                  exact (Finset.mem_filter.mp (Finset.mem_filter.mp this).2).2
                rw [mem_finset_sum_iff]
                refine ⟨fun j => z j - a j, fun j _ => hmem j, ?_⟩
                rw [Finset.sum_sub_distrib, (Finset.mem_filter.mp hz).2]
              simpa using Finset.card_lt_card hss
            omega
        _ = (r - 1) * (boxSlice V m t).card := by simp [mul_comm]
    have hstep_j : ∀ j : Fin r,
        r ^ minCoord hr0 (Function.update m j (m j - 1)) ≤
          (r - 1) ^ minCoord hr0 (Function.update m j (m j - 1)) * (S j).card := by
      intro j
      let m' := Function.update m j (m j - 1)
      have hsum_lt : ∑ i, m' i < M := by
        rw [← hsum]
        rw [← Finset.add_sum_erase _ m' (Finset.mem_univ j),
          ← Finset.add_sum_erase _ m (Finset.mem_univ j)]
        have heq : ∑ i ∈ Finset.univ.erase j, m' i = ∑ i ∈ Finset.univ.erase j, m i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        rw [heq]
        simp only [m', Function.update_self]
        have := hm_pos j
        omega
      have ht' : t - a j ∈ ∑ i, m' i • V i := by
        rw [← Finset.add_sum_erase Finset.univ (fun i => m' i • V i) (Finset.mem_univ j)]
        have heq : ∑ i ∈ Finset.univ.erase j, m' i • V i =
            ∑ i ∈ Finset.univ.erase j, m i • V i :=
          Finset.sum_congr rfl fun i hi => by
            simp only [m', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [heq]
        simp only [m', Function.update_self]
        exact (Finset.mem_filter.mp (haX j)).2
      have hmiss_j : m' i₀ = 0 ∨
          (t - a j) - u ∉ (m' i₀ - 1) • V i₀ +
            ∑ i ∈ Finset.univ.erase i₀, m' i • V i := by
        by_cases hzero : m' i₀ = 0
        · exact Or.inl hzero
        right
        intro hbad
        apply hmiss'
        have haV : a j ∈ V j := hX_sub j (haX j)
        have hadd := Finset.add_mem_add hbad haV
        have heq_t : (t - a j) - u + a j = t - u := by abel
        rw [heq_t] at hadd
        by_cases hji : j = i₀
        · have hm'_self : m' j = m j - 1 := Function.update_self _ _ _
          have hsum_er : ∑ i ∈ Finset.univ.erase j, m' i • V i =
              ∑ i ∈ Finset.univ.erase j, m i • V i :=
            Finset.sum_congr rfl fun i hi => by
              simp only [m', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          have hsub_set : (m' j - 1) • V j + ∑ i ∈ Finset.univ.erase j, m' i • V i + V j =
              (m j - 1) • V j + ∑ i ∈ Finset.univ.erase j, m i • V i := by
            have hm'_ne : m' j ≠ 0 := hji ▸ hzero
            rw [hsum_er, add_right_comm, ← succ_nsmul]
            congr 2
            omega
          rw [← hji] at hadd ⊢
          rwa [hsub_set] at hadd
        · have hm'_i0 : m' i₀ = m i₀ := Function.update_of_ne (Ne.symm hji) _ _
          have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji,
            Finset.mem_univ j⟩
          have hsub_set : (m' i₀ - 1) • V i₀ + ∑ i ∈ Finset.univ.erase i₀,
            m' i • V i + V j =
              (m i₀ - 1) • V i₀ + ∑ i ∈ Finset.univ.erase i₀, m i • V i := by
            rw [hm'_i0, add_assoc]
            congr 1
            rw [← Finset.add_sum_erase (Finset.univ.erase i₀) (fun i => m' i • V i) hj_mem,
              ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun i => m i • V i) hj_mem]
            have hm'_j : m' j = m j - 1 := Function.update_self _ _ _
            rw [hm'_j, add_right_comm, ← succ_nsmul, Nat.sub_add_cancel (hm_pos j)]
            congr 1
            refine Finset.sum_congr rfl fun i hi => by
              simp only [m', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rwa [hsub_set] at hadd
      have hIH := ih (∑ i, m' i) hsum_lt m' (t - a j) rfl ht' hmiss_j
      have hcard_le : (boxSlice V m' (t - a j)).card ≤ (S j).card := by
        let f : (Fin r → G) → (Fin r → G) := fun w => Function.update w j (w j + a j)
        have hf_inj : Function.Injective f := by
          intro w₁ w₂ heq
          funext i
          by_cases hi : i = j
          · subst hi
            have := congrFun heq i
            simpa [f] using this
          · have := congrFun heq i
            simpa [f, hi] using this
        have hf_img : (boxSlice V m' (t - a j)).image f ⊆ S j := by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hw_pi, hw_sum⟩ := Finset.mem_filter.mp hw
          have hw_mem := Fintype.mem_piFinset.mp hw_pi
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,
            ?_⟩, ?_⟩
          · intro i
            by_cases hi : i = j
            · subst hi
              dsimp only [f]
              rw [Function.update_self]
              have hwj := hw_mem i
              simp only [m', Function.update_self] at hwj
              have := Finset.add_mem_add (hX_sub i (haX i)) hwj
              rw [← succ_nsmul', Nat.sub_add_cancel (hm_pos i)] at this
              rwa [add_comm]
            · dsimp only [f]
              rw [Function.update_of_ne hi]
              simpa [m', hi] using hw_mem i
          · rw [← Finset.add_sum_erase _ (f w) (Finset.mem_univ j)]
            have heq_er : ∑ i ∈ Finset.univ.erase j,
              f w i = ∑ i ∈ Finset.univ.erase j, w i :=
              Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            have hfwj : f w j = w j + a j := Function.update_self _ _ _
            rw [hfwj, heq_er, add_right_comm, Finset.add_sum_erase _ w (Finset.mem_univ j), hw_sum]
            abel
          · have hfwj : f w j = w j + a j := Function.update_self _ _ _
            rw [hfwj, add_sub_cancel_right]
            simpa [m'] using hw_mem j
        calc (boxSlice V m' (t - a j)).card
            = ((boxSlice V m' (t - a j)).image f).card :=
                (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ (S j).card := Finset.card_le_card hf_img
      exact hIH.trans (Nat.mul_le_mul_left _ hcard_le)
    let C := Finset.univ.filter fun j : Fin r => m j = μ
    have hC_ne : C.Nonempty := by
      obtain ⟨j, hj⟩ := exists_eq_minCoord hr0 m
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hterm : ∀ j : Fin r,
        (if j ∈ C then (r - 1) * r ^ (μ - 1) else r ^ μ) ≤ (r - 1) ^ μ * (S j).card := by
      intro j
      have hmin_ge : ∀ b, b ≤ minCoord hr0 (Function.update m j (m j - 1)) →
          b ≤ μ → r ^ b * (r - 1) ^ (μ - b) ≤ (r - 1) ^ μ * (S j).card := by
        intro b hb hbu
        set d := minCoord hr0 (Function.update m j (m j - 1))
        have hstep := hstep_j j
        have hd_le : d ≤ μ := by
          obtain ⟨j₀, hj₀⟩ := exists_eq_minCoord hr0 m
          have hleft := minCoord_le hr0 (Function.update m j (m j - 1)) j₀
          by_cases hjj : j₀ = j
          · subst hjj; simp only [Function.update_self] at hleft; omega
          · rw [Function.update_of_ne hjj] at hleft; omega
        have hpow_cmp : r ^ b * (r - 1) ^ (d - b) ≤ r ^ d := by
          calc r ^ b * (r - 1) ^ (d - b)
              ≤ r ^ b * r ^ (d - b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
            _ = r ^ d := by rw [← pow_add, Nat.add_sub_cancel' hb]
        calc r ^ b * (r - 1) ^ (μ - b)
            = r ^ b * (r - 1) ^ (d - b) * (r - 1) ^ (μ - d) := by
              rw [mul_assoc, ← pow_add, show (d - b) + (μ - d) = μ - b by omega]
          _ ≤ r ^ d * (r - 1) ^ (μ - d) := Nat.mul_le_mul_right _ hpow_cmp
          _ ≤ ((r - 1) ^ d * (S j).card) * (r - 1) ^ (μ - d) := Nat.mul_le_mul_right _ hstep
          _ = (r - 1) ^ μ * (S j).card := by
              rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hd_le]
      split_ifs with hjC
      · have hge : μ - 1 ≤ minCoord hr0 (Function.update m j (m j - 1)) := by
          rw [le_minCoord_iff]
          intro i
          by_cases hi : i = j
          · subst hi; simp only [Function.update_self]; have := minCoord_le hr0 m i; omega
          · rw [Function.update_of_ne hi]; have := minCoord_le hr0 m i; omega
        have h := hmin_ge (μ - 1) hge (Nat.sub_le μ 1)
        have hsub1 : μ - (μ - 1) = 1 := by omega
        rw [hsub1, pow_one, mul_comm] at h
        exact h
      · have hge : μ ≤ minCoord hr0 (Function.update m j (m j - 1)) := by
          rw [le_minCoord_iff]
          intro i
          by_cases hi : i = j
          · subst hi
            simp only [Function.update_self]
            have hle := minCoord_le hr0 m i
            have hne : m i ≠ μ := fun he =>
              hjC (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩)
            omega
          · rw [Function.update_of_ne hi]; exact minCoord_le hr0 m i
        simpa using hmin_ge μ hge le_rfl
    have hsum_ineq :
        C.card * ((r - 1) * r ^ (μ - 1)) + (r - C.card) * r ^ μ ≤
          (r - 1) ^ μ * ((r - 1) * (boxSlice V m t).card) := by
      have hleft := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
      rw [← Finset.mul_sum] at hleft
      have hlhs : ∑ j : Fin r, (if j ∈ C then (r - 1) * r ^ (μ - 1) else r ^ μ) =
          C.card * ((r - 1) * r ^ (μ - 1)) + (r - C.card) * r ^ μ := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
        have hflt1 : Finset.univ.filter (fun j : Fin r => j ∈ C) = C := by
          ext j; simp
        have hflt2 : (Finset.univ.filter (fun j : Fin r => j ∉ C)).card = r - C.card := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
            (p := fun j => j ∈ C)
          rw [hflt1, Finset.card_univ, Fintype.card_fin] at this
          omega
        rw [hflt1, hflt2, smul_eq_mul, smul_eq_mul]
      rw [hlhs] at hleft
      exact hleft.trans (Nat.mul_le_mul_left _ hcount)
    have hC_le : C.card ≤ r := by
      simpa using Finset.card_le_univ C
    have harith : (r - 1) * r ^ μ ≤ C.card * ((r - 1) * r ^ (μ - 1)) +
      (r - C.card) * r ^ μ := by
      have hpow : r ^ μ = r * r ^ (μ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hμ_pos, pow_succ']
      rw [hpow]
      have hfactor : C.card * ((r - 1) * r ^ (μ - 1)) + (r - C.card) * (r * r ^ (μ - 1)) =
          (C.card * (r - 1) + (r - C.card) * r) * r ^ (μ - 1) := by ring
      rw [hfactor, ← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      have hident : C.card * (r - 1) + (r - C.card) * r + C.card = r * r := by
        calc C.card * (r - 1) + (r - C.card) * r + C.card
            = C.card * ((r - 1) + 1) + (r - C.card) * r := by ring
          _ = C.card * r + (r - C.card) * r := by rw [Nat.sub_add_cancel (by omega)]
          _ = (C.card + (r - C.card)) * r := by rw [← add_mul]
          _ = r * r := by rw [Nat.add_sub_cancel' hC_le]
      have hident2 : (r - 1) * r + r = r * r := by
        calc (r - 1) * r + r = ((r - 1) + 1) * r := by ring
          _ = r * r := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hmul : (r - 1) * r ^ μ ≤ (r - 1) * ((r - 1) ^ μ * (boxSlice V m t).card) := by
      have := harith.trans hsum_ineq
      simpa only [mul_left_comm] using this
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

end PascalDomination

/-- `h`-box Pascal domination: if `U : Fin h → Finset G` (`h ≥ 2`) consists of nonempty subsets
with `U i ⊆ {x i} + F` and `ClosedBox U`, then `(h - 1) ^ k * (k • F).card ^ (h - 1) < h ^ k`
for some `k ≥ 1` forces `(Nat.card G).minFac ≤ ((h * k) • F).card`. -/
theorem closedBox_minFac_le
    {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {h : ℕ} (hh : 2 ≤ h) (F : Finset G) (U : Fin h → Finset G) (x : Fin h → G)
    (hne : ∀ i, (U i).Nonempty)
    (hsub : ∀ i, U i ⊆ {x i} + F)
    (hclosed : ClosedBox U)
    {k : ℕ} (hk : 1 ≤ k)
    (hdom : (h - 1) ^ k * (k • F).card ^ (h - 1) < h ^ k) :
    (Nat.card G).minFac ≤ ((h * k) • F).card := by
  classical
  -- Extract a minimal nonempty sum-closed sub-box `U'`.
  let boxes : Finset (Fin h → Finset G) :=
    (Fintype.piFinset fun i => (U i).powerset).filter fun U' =>
      (∀ i, (U' i).Nonempty) ∧ ClosedBox U'
  have hU_mem : U ∈ boxes := Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_powerset.mpr Subset.rfl, hne, hclosed⟩
  obtain ⟨U', hU'_mem, hU'_min⟩ :=
    boxes.exists_min_image (fun W => ∑ i : Fin h, (W i).card) ⟨U, hU_mem⟩
  obtain ⟨hU'_pi, hU'_ne, hU'_closed⟩ := Finset.mem_filter.mp hU'_mem
  have hU'_sub : ∀ i, U' i ⊆ U i := fun i =>
    Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hU'_pi i)
  -- At least two coordinates have cardinality ≥ 2.
  let I : Finset (Fin h) := Finset.univ.filter fun i => 2 ≤ (U' i).card
  have hI_ge : 2 ≤ I.card := by
    by_contra hlt
    push Not at hlt
    let u₀ : Fin h → G := fun i => (hU'_ne i).choose
    have hu₀ : ∀ i, u₀ i ∈ U' i := fun i => (hU'_ne i).choose_spec
    obtain ⟨v₀, hv₀, hv_ne, hv_sum⟩ := hU'_closed u₀ hu₀
    have ⟨i₀, hi₀⟩ : ∃ i, v₀ i ≠ u₀ i := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    have hi₀_I : i₀ ∈ I := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ?_⟩
      exact Finset.one_lt_card.mpr ⟨v₀ i₀, hv₀ i₀, u₀ i₀, hu₀ i₀, hi₀⟩
    have hother : ∀ j : Fin h, j ≠ i₀ → v₀ j = u₀ j := by
      intro j hj
      have hj_not_I : j ∉ I := by
        intro hjI
        have hpair : ({i₀, j} : Finset (Fin h)) ⊆ I :=
          Finset.insert_subset hi₀_I (Finset.singleton_subset_iff.mpr hjI)
        have := Finset.card_le_card hpair
        rw [Finset.card_pair hj.symm] at this
        omega
      have hcard : (U' j).card ≤ 1 := by
        have := (Finset.mem_filter.not.mp hj_not_I)
        simp only [Finset.mem_univ, true_and, not_le] at this
        omega
      exact Finset.card_le_one.mp hcard (v₀ j) (hv₀ j) (u₀ j) (hu₀ j)
    have hsum_er : ∑ j ∈ Finset.univ.erase i₀,
      v₀ j = ∑ j ∈ Finset.univ.erase i₀, u₀ j :=
      Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj)
    rw [← Finset.add_sum_erase _ v₀ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ u₀ (Finset.mem_univ i₀), hsum_er] at hv_sum
    exact hi₀ (add_right_cancel hv_sum)
  -- Drop singleton coordinates to obtain a minimal closed `r`-box `V` with `2 ≤ r ≤ h`.
  let r := I.card
  have hr_ge : 2 ≤ r := hI_ge
  have hr_le : r ≤ h := by simpa [r] using Finset.card_le_univ I
  let e : Fin r ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let V : Fin r → Finset G := fun i => U' (e i).val
  let y : Fin r → G := fun i => x (e i).val
  have hV_ge2 : ∀ i, 2 ≤ (V i).card := fun i => (Finset.mem_filter.mp (e i).prop).2
  have hV_sub : ∀ i, V i ⊆ {y i} + F := fun i => (hU'_sub (e i).val).trans (hsub (e i).val)
  have hsingle : ∀ j : Fin h, j ∉ I → ∀ a ∈ U' j, ∀ b ∈ U' j, a = b := by
    intro j hj
    have hle1 : (U' j).card ≤ 1 := by
      have := Finset.mem_filter.not.mp hj
      simp only [Finset.mem_univ, true_and, not_le] at this
      omega
    exact Finset.card_le_one.mp hle1
  have hV_closed : ClosedBox V := by
    intro u hu
    let uFull : Fin h → G := fun j =>
      if hj : j ∈ I then u (e.symm ⟨j, hj⟩) else (hU'_ne j).choose
    have huFull : ∀ j, uFull j ∈ U' j := by
      intro j
      dsimp only [uFull]
      split_ifs with hj
      · simpa [V] using hu (e.symm ⟨j, hj⟩)
      · exact (hU'_ne j).choose_spec
    obtain ⟨vFull, hvFull, hneFull, hsumFull⟩ := hU'_closed uFull huFull
    let v : Fin r → G := fun i => vFull (e i).val
    have hv : ∀ i, v i ∈ V i := fun i => hvFull (e i).val
    have hne : v ≠ u := by
      intro heq
      apply hneFull
      funext j
      by_cases hj : j ∈ I
      · have heval := congrFun heq (e.symm ⟨j, hj⟩)
        simpa [v, uFull, hj] using heval
      · exact hsingle j hj (vFull j) (hvFull j) (uFull j) (huFull j)
    have hsum_eq : ∑ i : Fin r, v i = ∑ i : Fin r, u i := by
      have hsplit : ∀ f : Fin h → G,
          ∑ j : Fin h, f j =
              (∑ i : Fin r, f (e i).val) + ∑ j ∈ Finset.univ.filter (· ∉ I), f j := by
        intro f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I) f]
        congr 1
        have hflt : Finset.univ.filter (· ∈ I) = I := by ext j; simp
        rw [hflt, ← Finset.sum_attach I f]
        exact (Equiv.sum_comp e (fun a : I => f a.val)).symm
      rw [hsplit vFull, hsplit uFull] at hsumFull
      have hout : ∑ j ∈ Finset.univ.filter (· ∉ I), vFull j =
          ∑ j ∈ Finset.univ.filter (· ∉ I), uFull j :=
        Finset.sum_congr rfl fun j hj =>
          hsingle j (Finset.mem_filter.mp hj).2 _ (hvFull j) _ (huFull j)
      rw [hout] at hsumFull
      have hvu_rhs : ∑ i : Fin r, uFull (e i).val = ∑ i : Fin r, u i :=
        Finset.sum_congr rfl fun i _ => by simp [uFull, (e i).prop]
      rw [hvu_rhs] at hsumFull
      exact add_right_cancel hsumFull
    exact ⟨v, hv, hne, hsum_eq⟩
  have hV_min : ∀ W : Fin r → Finset G, (∀ i, W i ⊆ V i) → (∀ i, (W i).Nonempty) →
      ClosedBox W → (∀ i, W i = V i) := by
    intro W hW_sub hW_ne hW_closed
    let WFull : Fin h → Finset G := fun j =>
      if hj : j ∈ I then W (e.symm ⟨j, hj⟩) else U' j
    have hWFull_sub : ∀ j, WFull j ⊆ U' j := by
      intro j
      dsimp only [WFull]
      split_ifs with hj
      · simpa [V] using hW_sub (e.symm ⟨j, hj⟩)
      · exact Subset.rfl
    have hWFull_ne : ∀ j, (WFull j).Nonempty := by
      intro j
      dsimp only [WFull]
      split_ifs with hj
      · exact hW_ne _
      · exact hU'_ne j
    have hWFull_closed : ClosedBox WFull := by
      intro u hu
      let uR : Fin r → G := fun i => u (e i).val
      have huR : ∀ i, uR i ∈ W i := fun i => by simpa [WFull, (e i).prop] using hu (e i).val
      obtain ⟨vR, hvR, hneR, hsumR⟩ := hW_closed uR huR
      let v : Fin h → G := fun j =>
        if hj : j ∈ I then vR (e.symm ⟨j, hj⟩) else u j
      refine ⟨v, ?_, ?_, ?_⟩
      · intro j
        dsimp only [v, WFull]
        split_ifs with hj
        · exact hvR _
        · simpa [WFull, hj] using hu j
      · intro hvu
        apply hneR
        funext i
        have := congrFun hvu (e i).val
        simpa [v, uR, (e i).prop] using this
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I) v,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I) u]
        have hflt : Finset.univ.filter (· ∈ I) = I := by ext j; simp
        rw [hflt]
        congr 1
        · rw [← Finset.sum_coe_sort I v, ← Finset.sum_coe_sort I u,
            ← Equiv.sum_comp e (fun a : I => v a.val),
            ← Equiv.sum_comp e (fun a : I => u a.val)]
          simpa [v, uR, (e _).prop] using hsumR
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp [v, (Finset.mem_filter.mp hj).2]
    have hWFull_mem : WFull ∈ boxes := Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun j =>
        Finset.mem_powerset.mpr ((hWFull_sub j).trans (hU'_sub j)), hWFull_ne, hWFull_closed⟩
    have hcard_ge := hU'_min WFull hWFull_mem
    have hcard_le : ∀ j, (WFull j).card ≤ (U' j).card := fun j =>
      Finset.card_le_card (hWFull_sub j)
    have hcard_eq : ∀ j, (WFull j).card = (U' j).card := by
      intro j
      by_contra hne_c
      have hlt_c : (WFull j).card < (U' j).card := lt_of_le_of_ne (hcard_le j) hne_c
      have hlt_sum : ∑ l : Fin h, (WFull l).card < ∑ l : Fin h, (U' l).card :=
        Finset.sum_lt_sum (fun l _ => hcard_le l) ⟨j, Finset.mem_univ j, hlt_c⟩
      omega
    intro i
    have hce := hcard_eq (e i).val
    simp only [WFull, (e i).prop, ↓reduceDIte] at hce
    have he_id : e.symm ⟨(e i).val, (e i).prop⟩ = i := e.symm_apply_apply i
    rw [he_id] at hce
    exact Finset.eq_of_subset_of_card_le (hW_sub i) hce.ge
  -- Apply the slice induction at `(k, ..., k)`.
  let i₀ : Fin r := ⟨0, by omega⟩
  obtain ⟨u, hu, a, ha, hau⟩ := Finset.one_lt_card.mp
    (show 1 < (V i₀).card by have := hV_ge2 i₀; omega)
  have hF_ne : F.Nonempty := by
    obtain ⟨w, hw⟩ := hne ⟨0, by omega⟩
    obtain ⟨_, _, b, hb, _⟩ := Finset.mem_add.mp (hsub ⟨0, by omega⟩ hw)
    exact ⟨b, hb⟩
  have hkF_pos : 1 ≤ (k • F).card :=
    Finset.card_pos.mpr (by
      obtain ⟨b, hb⟩ := hF_ne
      exact ⟨k • b, Finset.nsmul_mem_nsmul hb⟩)
  let m : Fin r → ℕ := fun _ => k
  have hminM : minCoord (by omega) m = k := by
    apply le_antisymm
    · exact minCoord_le (by omega) m i₀
    · rw [le_minCoord_iff]; intro _; exact le_rfl
  let S : Finset G := ∑ i : Fin r, k • V i
  have hslice_upper : ∀ t : G, (boxSlice V m t).card ≤ (k • F).card ^ (r - 1) := by
    intro t
    let proj : (Fin r → G) → (↥(Finset.univ.erase i₀) → G) := fun z j => z j.val
    have hproj_inj : Set.InjOn proj (boxSlice V m t) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hs₁ := (Finset.mem_filter.mp hz₁).2
      have hs₂ := (Finset.mem_filter.mp hz₂).2
      have heq_er : ∀ i ∈ Finset.univ.erase i₀, z₁ i = z₂ i :=
        fun i hi => congrFun heq ⟨i, hi⟩
      funext i
      by_cases hi : i = i₀
      · rw [hi]
        have hsum_er : ∑ j ∈ Finset.univ.erase i₀,
          z₁ j = ∑ j ∈ Finset.univ.erase i₀, z₂ j :=
          Finset.sum_congr rfl heq_er
        rw [← Finset.add_sum_erase _ z₁ (Finset.mem_univ i₀), hsum_er] at hs₁
        rw [← Finset.add_sum_erase _ z₂ (Finset.mem_univ i₀)] at hs₂
        exact add_right_cancel (hs₁.trans hs₂.symm)
      · exact heq_er i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have hproj_sub : (boxSlice V m t).image proj ⊆
        Fintype.piFinset fun j : ↥(Finset.univ.erase i₀) => k • V j.val := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact Fintype.mem_piFinset.mpr fun j =>
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp hz).1 j.val
    calc (boxSlice V m t).card
        = ((boxSlice V m t).image proj).card := (Finset.card_image_of_injOn hproj_inj).symm
      _ ≤ (Fintype.piFinset fun j : ↥(Finset.univ.erase i₀) => k • V j.val).card :=
          Finset.card_le_card hproj_sub
      _ = ∏ j : ↥(Finset.univ.erase i₀), (k • V j.val).card := Fintype.card_piFinset _
      _ ≤ ∏ _j : ↥(Finset.univ.erase i₀), (k • F).card :=
          Finset.prod_le_prod fun j _ => card_nsmul_le_of_subset_translate (hV_sub j.val) k
      _ = (k • F).card ^ (r - 1) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  have hdom_r : (r - 1) ^ k * (k • F).card ^ (r - 1) < r ^ k := by
    have hcardk_le : (k • F).card ^ (r - 1) ≤ (k • F).card ^ (h - 1) :=
      Nat.pow_le_pow_right hkF_pos (by omega)
    have hr_le' : (r - 1) * h ≤ r * (h - 1) := by
      have : (r - 1) * h + h = r * h := by
        calc (r - 1) * h + h = ((r - 1) + 1) * h := by ring
          _ = r * h := by rw [Nat.sub_add_cancel (by omega)]
      have : r * (h - 1) + r = r * h := by
        calc r * (h - 1) + r = r * ((h - 1) + 1) := by ring
          _ = r * h := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hmul_lt : ((r - 1) ^ k * (k • F).card ^ (r - 1)) * h ^ k < r ^ k * h ^ k := by
      calc ((r - 1) ^ k * (k • F).card ^ (r - 1)) * h ^ k
          = ((r - 1) * h) ^ k * (k • F).card ^ (r - 1) := by rw [mul_pow]; ring
        _ ≤ (r * (h - 1)) ^ k * (k • F).card ^ (h - 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hr_le' k) hcardk_le
        _ = r ^ k * ((h - 1) ^ k * (k • F).card ^ (h - 1)) := by rw [mul_pow]; ring
        _ < r ^ k * h ^ k := Nat.mul_lt_mul_of_pos_left hdom (by positivity)
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  -- Every element of `S` is invariant under translation by `d = a - u ≠ 0`.
  have hshift : ∀ t ∈ S, t + (a - u) ∈ S := by
    intro t ht
    have hpred : t - u ∈ (k - 1) • V i₀ + ∑ i ∈ Finset.univ.erase i₀, k • V i := by
      by_contra hnot
      have hlow := slice_card_lower hr_ge V hV_closed hV_min u hu (∑ i, m i) m t rfl ht
        (Or.inr hnot)
      rw [hminM] at hlow
      have hup := Nat.mul_le_mul_left ((r - 1) ^ k) (hslice_upper t)
      omega
    have hadd := Finset.add_mem_add hpred ha
    have heq : t - u + a = t + (a - u) := by abel
    rw [heq] at hadd
    have hset : (k - 1) • V i₀ + ∑ i ∈ Finset.univ.erase i₀, k • V i + V i₀ = S := by
      rw [add_right_comm, ← succ_nsmul, Nat.sub_add_cancel hk,
        Finset.add_sum_erase _ (fun i => k • V i) (Finset.mem_univ i₀)]
    rwa [hset] at hadd
  -- `S` contains a coset of `⟨a - u⟩`, whose size is at least `(Nat.card G).minFac`.
  let d : G := a - u
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hau.symm
  have hV_ne : ∀ i : Fin r, (V i).Nonempty := fun i =>
    Finset.card_pos.mp (by have := hV_ge2 i; omega)
  have hS_ne : S.Nonempty := by
    refine ⟨∑ i : Fin r, k • (hV_ne i).choose, ?_⟩
    rw [mem_finset_sum_iff]
    exact ⟨fun i => k • (hV_ne i).choose,
      fun i _ => Finset.nsmul_mem_nsmul (hV_ne i).choose_spec, rfl⟩
  obtain ⟨t₀, ht₀⟩ := hS_ne
  have horb : ∀ n : ℕ, t₀ + n • d ∈ S := by
    intro n
    induction n with
    | zero => simpa using ht₀
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc]
      exact hshift _ ih
  have hfin : IsOfFinAddOrder d := isOfFinAddOrder_of_finite d
  have hord_pos : 0 < addOrderOf d := addOrderOf_pos_iff.mpr hfin
  have hord_ne1 : addOrderOf d ≠ 1 := by
    intro heval
    apply hd_ne
    rw [← one_nsmul d, ← heval]
    exact addOrderOf_nsmul_eq_zero d
  have hord_le_S : addOrderOf d ≤ S.card := by
    let f : Fin (addOrderOf d) → G := fun n => t₀ + n.val • d
    have hf_inj : Function.Injective f := by
      intro n₁ n₂ heq
      have hn₁_eq : n₁.val • d = n₂.val • d := add_left_cancel heq
      ext
      by_contra hne_n
      rcases lt_or_gt_of_ne hne_n with hlt | hlt
      · have hdiff : (n₂.val - n₁.val) • d = 0 := by
          have : n₁.val • d + (n₂.val - n₁.val) • d = n₁.val • d + 0 := by
            rw [← add_nsmul, Nat.add_sub_cancel' hlt.le, add_zero, hn₁_eq]
          exact add_left_cancel this
        have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hdiff
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hdiff : (n₁.val - n₂.val) • d = 0 := by
          have : n₂.val • d + (n₁.val - n₂.val) • d = n₂.val • d + 0 := by
            rw [← add_nsmul, Nat.add_sub_cancel' hlt.le, add_zero, hn₁_eq]
          exact add_left_cancel this
        have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hdiff
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    have hf_sub : Finset.univ.image f ⊆ S := by
      intro z hz
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
      exact horb n.val
    calc addOrderOf d = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj]; simp
      _ ≤ S.card := Finset.card_le_card hf_sub
  have hminFac_le : (Nat.card G).minFac ≤ addOrderOf d :=
    Nat.minFac_le_of_dvd (by omega) (addOrderOf_dvd_natCard d)
  have hS_le_rk : S.card ≤ ((r * k) • F).card := by
    have hS_sub : S ⊆ {∑ i : Fin r, k • y i} + (r * k) • F := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := (mem_finset_sum_iff Finset.univ (fun i => k • V i) t).mp ht
      have hz' : ∀ i : Fin r, z i - k • y i ∈ k • F := by
        intro i
        have hmem := Finset.nsmul_subset_nsmul_left (hV_sub i) (hz i (Finset.mem_univ i))
        rw [nsmul_singleton_add] at hmem
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hmem
        rw [Finset.mem_singleton.mp ha] at hab
        have : z i - k • y i = b := by rw [← hab]; abel
        rwa [this]
      refine Finset.mem_add.mpr ⟨∑ i : Fin r, k • y i, Finset.mem_singleton_self _,
        ∑ i : Fin r, (z i - k • y i), ?_, ?_⟩
      · have hsum_F : ∑ i : Fin r, (z i - k • y i) ∈ ∑ _i : Fin r, k • F :=
          (mem_finset_sum_iff Finset.univ (fun _ => k • F) _).mpr ⟨fun i => z i - k • y i,
            fun i _ => hz' i, rfl⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← mul_nsmul'] at hsum_F
        exact hsum_F
      · rw [Finset.sum_sub_distrib]; abel
    calc S.card ≤ ({∑ i : Fin r, k • y i} + (r * k) • F).card := Finset.card_le_card hS_sub
      _ = ((r * k) • F).card := by simp
  exact hminFac_le.trans (hord_le_S.trans (hS_le_rk.trans
    (card_nsmul_mono hF_ne (Nat.mul_le_mul_right k hr_le))))

/-! ### Immediate corollary: `|A| → ∞` for nonempty `(3, 2)`-uniform sets -/

/-- For every fixed threshold `M : ℕ`, eventually as `P = (Nat.card H).minFac → ∞`, every
nonempty `(3, 2)`-uniform subset `A ⊆ H` has cardinality at least `M`. -/
theorem card_atTop_of_uniform_three (M : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H],
      1 < Nat.card H → P = (Nat.card H).minFac →
      ∀ A : Finset H, A.Nonempty → Uniform A 3 2 → M ≤ A.card := by
  have hlim :
      Tendsto (fun k : ℕ => ((k + 1 : ℝ) ^ (2 * M)) / ((3 / 2 : ℝ) ^ k)) atTop (nhds 0) := by
    have hdiv := tendsto_pow_const_div_const_pow_of_one_lt (2 * M) (by norm_num : (1 : ℝ) < 3 / 2)
    have hadd := hdiv.comp (tendsto_add_atTop_nat 1)
    have hthird : (fun k : ℕ => ((k + 1 : ℝ) ^ (2 * M)) / ((3 / 2 : ℝ) ^ k)) =
        fun k => (3 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (2 * M) / ((3 / 2 : ℝ) ^ (k + 1))) := by
      funext k
      rw [pow_succ', Nat.cast_add, Nat.cast_one]
      field_simp
    rw [hthird]
    simpa using hadd.const_mul (3 / 2 : ℝ)
  obtain ⟨K, hK⟩ :=
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists_forall_of_atTop
  let k := max K 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hdomM : 2 ^ k * ((k + 1) ^ M) ^ 2 < 3 ^ k := by
    have hlt := hK k (le_max_left _ _)
    have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ k := by positivity
    rw [div_lt_one hpos] at hlt
    have hcast : ((2 ^ k * ((k + 1) ^ M) ^ 2 : ℕ) : ℝ) < ((3 ^ k : ℕ) : ℝ) := by
      push_cast
      rw [div_pow] at hlt
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hmul := (lt_div_iff₀ h2pos).mp hlt
      rw [← pow_mul, mul_comm M 2]
      linarith
    exact_mod_cast hcast
  filter_upwards [eventually_gt_atTop ((3 * k + 1) ^ M)] with P hP
  intro H _ _ _ _ hP_eq A hAne hunif
  by_contra hlt
  push Not at hlt
  have hA_le : A.card ≤ M := hlt.le
  have hkA_le : (k • A).card ≤ (k + 1) ^ M :=
    (card_nsmul_le_pow A k).trans (Nat.pow_le_pow_right (by omega) hA_le)
  have hdom : (3 - 1) ^ k * (k • A).card ^ (3 - 1) < 3 ^ k := by
    calc 2 ^ k * (k • A).card ^ 2
        ≤ 2 ^ k * ((k + 1) ^ M) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkA_le 2)
      _ < 3 ^ k := hdomM
  have hbox := closedBox_minFac_le (by omega : 2 ≤ 3) A (fun _ : Fin 3 => A) (fun _ => 0)
    (fun _ => hAne) (fun _ x hx => Finset.mem_add.mpr ⟨0, Finset.mem_singleton_self 0, x, hx,
      zero_add x⟩) (closedBox_of_uniform hunif) hk1 hdom
  have hup : ((3 * k) • A).card ≤ (3 * k + 1) ^ M :=
    (card_nsmul_le_pow A (3 * k)).trans (Nat.pow_le_pow_right (by omega) hA_le)
  rw [← hP_eq] at hbox
  omega

end TripleSums
