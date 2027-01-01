/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.SignedSums
public import TripleSums.Hitting

/-!
We cap the contribution of each slice and use a Bernoulli sample to meet the required sets at
two scales. (Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section

/-! ### Deterministic combinatorial lemmas for load capping -/

/-- Heavy-set cardinality bound: if total load across `C` is at most `dV * Mpow` and `2 * dV ≤
Λ`, then at most `2 * dV * Mpow / Λ` elements have load strictly above `Λ - dV`. -/
theorem load_cap_heavy_card {C : Type*} [Fintype C]
    (load : C → ℕ) (dV Λ Mpow : ℕ)
    (h_sum : ∑ v : C, load v ≤ dV * Mpow) (hΛ : 2 * dV ≤ Λ) :
    (univ.filter fun v : C => Λ - dV < load v).card * Λ ≤ 2 * dV * Mpow := by
  let H := univ.filter fun v : C => Λ - dV < load v
  have hload_mem : H.card * (Λ - dV) ≤ ∑ v ∈ H, load v := by
    calc
      H.card * (Λ - dV) = ∑ _v ∈ H, (Λ - dV) := by simp
      _ ≤ ∑ v ∈ H, load v := sum_le_sum fun v hv => Nat.le_of_lt (mem_filter.mp hv).2
  have hload_mem' : ∑ v ∈ H, load v ≤ ∑ v : C, load v :=
    sum_le_sum_of_subset (subset_univ H)
  have hΛ_le : Λ ≤ 2 * (Λ - dV) := by omega
  calc
    H.card * Λ ≤ H.card * (2 * (Λ - dV)) := Nat.mul_le_mul_left _ hΛ_le
    _ = 2 * (H.card * (Λ - dV)) := by ring
    _ ≤ 2 * (dV * Mpow) := Nat.mul_le_mul_left 2 (hload_mem.trans (hload_mem'.trans h_sum))
    _ = 2 * dV * Mpow := by ring

open scoped Classical in
/-- Every unassigned tuple must have at least `m_free - dV + 1` free coordinates landing in `⋃
a, V_heavy a` (even when `f` repeats values). -/
theorem load_cap_unassigned_heavy {C : Type*}
    (h' m_free dV Λ : ℕ) (hdVm : dV ≤ m_free) (hΛ : dV ≤ Λ)
    (load : Fin h' → C → ℕ) (hload_le : ∀ a v, load a v ≤ Λ) (f : Fin m_free → C)
    (h_unassigned : ∀ P : Finset (Fin m_free), P.card = dV →
      ∃ a : Fin h', ∃ v : C, Λ < load a v + (P.filter fun p => f p = v).card) :
    m_free - dV + 1 ≤
      (univ.filter fun p : Fin m_free => ∃ a : Fin h', Λ - dV < load a (f p)).card := by
  let heavy := univ.filter fun p : Fin m_free => ∃ a : Fin h', Λ - dV < load a (f p)
  let light := univ \ heavy
  have hpart : heavy.card + light.card = m_free := by
    have := card_sdiff_add_card_inter (univ : Finset (Fin m_free)) heavy
    rw [inter_eq_right.mpr (subset_univ _)] at this
    simpa [light, add_comm] using this
  by_contra hlt
  change ¬ (m_free - dV + 1 ≤ heavy.card) at hlt
  have hlight : dV ≤ light.card := by omega
  obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq hlight
  obtain ⟨a, v, hv⟩ := h_unassigned P hPcard
  have hPfilt : (P.filter fun p => f p = v).card ≤ dV :=
    (card_filter_le _ _).trans hPcard.le
  have hne : (P.filter fun p => f p = v).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, card_empty, add_zero] at hv
    exact Nat.not_lt.mpr (hload_le a v) hv
  obtain ⟨p, hp⟩ := hne
  have hfp : f p = v := (mem_filter.mp hp).2
  have hp_light : p ∈ light := hPsub (mem_filter.mp hp).1
  have hp_not_heavy : p ∉ heavy := (mem_sdiff.mp hp_light).2
  have hheavy : Λ - dV < load a (f p) := by
    rw [hfp]
    have hpos : 0 < (P.filter fun q => f q = v).card := card_pos.mpr ⟨p, hp⟩
    omega
  exact hp_not_heavy (mem_filter.mpr ⟨mem_univ _, ⟨a, hheavy⟩⟩)

/-- Ownership dichotomy for Branch 2 (unassigned tuples): either some coordinate `a` can be
fixed and deleted, or at least `2` coordinates outside `K` each own `1` heavy free letter and
can be adjoined to `K`. In both cases the invariant `|K| + m_free ≤ 2 * (h' - l)` and `l < h'`
are preserved and `h' + m_free` strictly decreases. -/
theorem load_cap_ownership_dichotomy (h' l m_free : ℕ) (K : Finset (Fin h'))
    (hl : l < h') (hinv : K.card + m_free ≤ 2 * (h' - l))
    (hnotbase : (K = ∅ ∧ 3 ≤ m_free) ∨ (K.Nonempty ∧ 2 ≤ m_free))
    (owners : Fin h' → ℕ)
    (h_owners_sum : ∑ a : Fin h', owners a = if K = ∅ then 3 else 2) :
    (∃ a : Fin h', ((a ∈ K ∧ 1 ≤ owners a) ∨ (a ∉ K ∧ 2 ≤ owners a)) ∧
      l < h' - 1 ∧
      (K.erase a).card + (m_free - owners a) ≤ 2 * ((h' - 1) - l) ∧
      (h' - 1) + (m_free - owners a) < h' + m_free) ∨
    ((∀ a ∈ K, owners a = 0) ∧ (∀ a ∉ K, owners a ≤ 1) ∧
      let K_add := univ.filter fun a : Fin h' => owners a = 1
      Disjoint K K_add ∧ 2 ≤ K_add.card ∧
      (K ∪ K_add).card + (m_free - K_add.card) ≤ 2 * (h' - l) ∧
      h' + (m_free - K_add.card) < h' + m_free) := by
  have hhl2 : l + 2 ≤ h' := by
    by_contra hlt
    have heq : h' - l = 1 := by omega
    rw [heq] at hinv
    rcases hnotbase with ⟨rfl, hm⟩ | ⟨hne, hm⟩
    · simp at hinv; omega
    · have := card_pos.mpr hne; omega
  by_cases hcase : ∃ a : Fin h', (a ∈ K ∧ 1 ≤ owners a) ∨ (a ∉ K ∧ 2 ≤ owners a)
  · left
    obtain ⟨a, ha⟩ := hcase
    have hown_le_sum : owners a ≤ ∑ b : Fin h', owners b :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
    refine ⟨a, ha, by omega, ?_, ?_⟩
    · rcases ha with ⟨haK, haKSpec⟩ | ⟨haK, hright⟩
      · have her : (K.erase a).card + 1 = K.card := card_erase_add_one haK
        have hown_le : owners a ≤ m_free := by
          rcases hnotbase with ⟨rfl, _⟩ | ⟨_, hm⟩
          · simp at haK
          · rw [ite_eq_right (by intro h; rw [h] at haK; simp at haK)] at h_owners_sum
            omega
        omega
      · have her : (K.erase a).card = K.card := by rw [Finset.erase_eq_of_notMem haK]
        have hown_le : owners a ≤ m_free := by
          rcases hnotbase with ⟨rfl, hm⟩ | ⟨hne, hm⟩
          · simp at h_owners_sum; omega
          · rw [ite_eq_right_iff.mpr (fun h => (hne.ne_empty h).elim)] at h_owners_sum; omega
        omega
    · omega
  · right
    push Not at hcase
    have hK0 : ∀ a ∈ K, owners a = 0 := fun a ha => by have := (hcase a).1 ha; omega
    have hnotK1 : ∀ a ∉ K, owners a ≤ 1 := fun a ha => by have := (hcase a).2 ha; omega
    let K_add := univ.filter fun a : Fin h' => owners a = 1
    have hdisj : Disjoint K K_add := by
      rw [disjoint_left]
      intro a haK haAdd
      have := hK0 a haK
      have := (mem_filter.mp haAdd).2
      omega
    have hsum_eq : ∑ a : Fin h', owners a = K_add.card := by
      have hall : ∀ a : Fin h', owners a = if a ∈ K_add then 1 else 0 := by
        intro a
        by_cases haK : a ∈ K
        · have hK0Spec := hK0 a haK
          simp [K_add, hK0Spec]
        · have hnotK1Spec := hnotK1 a haK
          by_cases he : owners a = 1
          · simp [K_add, he]
          · have howners_eq : owners a = 0 := by omega
            simp [K_add, howners_eq]
      simp_rw [hall]
      simp
    have hcard_ge2 : 2 ≤ K_add.card := by
      rw [← hsum_eq, h_owners_sum]
      split_ifs <;> omega
    have hcard_le_m : K_add.card ≤ m_free := by
      rcases hnotbase with ⟨rfl, hm⟩ | ⟨hne, hm⟩
      · rw [← hsum_eq, h_owners_sum]
        simp only [↓reduceIte]
        omega
      · rw [← hsum_eq, h_owners_sum, ite_eq_right_iff.mpr (fun h => (hne.ne_empty h).elim)]
        omega
    have h_inv_new : (K ∪ K_add).card + (m_free - K_add.card) ≤ 2 * (h' - l) := by
      rw [card_union_of_disjoint hdisj]
      omega
    have h_lt_new : h' + (m_free - K_add.card) < h' + m_free := by omega
    exact ⟨hK0, hnotK1, hdisj, hcard_ge2, h_inv_new, h_lt_new⟩

/-- Exact pairwise covariance sum bound for `dV` independent Bernoulli subsets on a slice with
load cap `Λ`. -/
theorem load_cap_variance_bound {W C : Type*} [DecidableEq C]
    (N : Finset W) (dV Λ : ℕ) (P : W → Fin dV → C) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcap : ∀ v : C, ∑ w ∈ N, (univ.filter fun q : Fin dV => P w q = v).card ≤ Λ) :
    ∑ w ∈ N, ∑ w' ∈ N,
      (r ^ (2 * dV - (univ.filter fun q : Fin dV => P w q = P w' q).card) - r ^ (2 * dV)) ≤
      (dV : ℝ) * (N.card : ℝ) * (Λ : ℝ) * r ^ dV := by
  have hterm (w w' : W) :
      r ^ (2 * dV - (univ.filter fun q : Fin dV => P w q = P w' q).card) - r ^ (2 * dV) ≤
        ((univ.filter fun q : Fin dV => P w q = P w' q).card : ℝ) * r ^ dV := by
    set k := (univ.filter fun q : Fin dV => P w q = P w' q).card
    have hk_le : k ≤ dV := (card_le_univ _).trans_eq (Fintype.card_fin dV)
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hpow : r ^ (2 * dV - k) ≤ r ^ dV :=
        pow_le_pow_of_le_one hr0.le hr1 (by omega)
      have hsub : r ^ (2 * dV - k) - r ^ (2 * dV) ≤ r ^ dV := by
        have : 0 ≤ r ^ (2 * dV) := by positivity
        linarith
      have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      calc
        r ^ (2 * dV - k) - r ^ (2 * dV) ≤ r ^ dV := hsub
        _ = 1 * r ^ dV := (one_mul _).symm
        _ ≤ (k : ℝ) * r ^ dV := mul_le_mul_of_nonneg_right h1k (by positivity)
  have hsum_k :
      (∑ w ∈ N, ∑ w' ∈ N, (univ.filter fun q : Fin dV => P w q = P w' q).card) ≤
        dV * N.card * Λ := by
    calc
      ∑ w ∈ N, ∑ w' ∈ N, (univ.filter fun q : Fin dV => P w q = P w' q).card
          = ∑ w ∈ N, ∑ q : Fin dV, (N.filter fun w' => P w q = P w' q).card := by
        refine sum_congr rfl fun w _ => ?_
        simp_rw [card_filter]
        exact Finset.sum_comm
      _ ≤ ∑ w ∈ N, ∑ q : Fin dV,
            ∑ w' ∈ N, (univ.filter fun q' : Fin dV => P w' q' = P w q).card := by
        refine sum_le_sum fun w _ => sum_le_sum fun q _ => ?_
        rw [card_filter]
        refine sum_le_sum fun w' _ => ?_
        split_ifs with he
        · exact card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, he.symm⟩⟩
        · exact Nat.zero_le _
      _ ≤ ∑ _w ∈ N, ∑ _q : Fin dV, Λ :=
        sum_le_sum fun w _ => sum_le_sum fun q _ => hcap (P w q)
      _ = dV * N.card * Λ := by simp [mul_comm, mul_left_comm]
  calc
    ∑ w ∈ N, ∑ w' ∈ N,
        (r ^ (2 * dV - (univ.filter fun q : Fin dV => P w q = P w' q).card) - r ^ (2 * dV))
        ≤ ∑ w ∈ N, ∑ w' ∈ N, ((univ.filter fun q : Fin dV =>
          P w q = P w' q).card : ℝ) * r ^ dV :=
      sum_le_sum fun w _ => sum_le_sum fun w' _ => hterm w w'
    _ = ((∑ w ∈ N, ∑ w' ∈ N, (univ.filter fun q : Fin dV =>
      P w q = P w' q).card : ℕ) : ℝ) *
          r ^ dV := by
      simp_rw [← sum_mul, Nat.cast_sum]
    _ ≤ ((dV * N.card * Λ : ℕ) : ℝ) * r ^ dV := by
      gcongr
    _ = (dV : ℝ) * (N.card : ℝ) * (Λ : ℝ) * r ^ dV := by push_cast; ring

/-! ### Greedy slice-wise load-capping sweep -/

/-- Existence of a greedy load-capped assignment partition `T = T_ass ⊔ T_un`. For every
assigned tuple `w ∈ T_ass`, `pick w ⊆ Fin m_free` has cardinality `dV`, total loads stay at
most `Λ` on every slice `(a, x, v)`, and every unassigned tuple `w ∈ T_un` fails the load cap
for every `dV`-subset `P ⊆ Fin m_free` against the final load table. -/
theorem greedy_load_cap_sweep {U C : Type*} [DecidableEq U] [DecidableEq C] [Fintype C]
    {h' m_free dV : ℕ}
    (T : Finset (Fin h' → U)) (f : (Fin h' → U) → Fin m_free → C) (Λ : ℕ) :
    ∃ (T_ass T_un : Finset (Fin h' → U)) (pick : (Fin h' → U) → Finset (Fin m_free))
      (load : Fin h' → U → C → ℕ),
      Disjoint T_ass T_un ∧ T_ass ∪ T_un = T ∧
      (∀ w ∈ T_ass, (pick w).card = dV) ∧
      (∀ a x v, load a x v ≤ Λ) ∧
      (∀ a x v,
        (∑ w ∈ T_ass.filter (fun w => w a = x),
          ((pick w).filter fun p => f w p = v).card) = load a x v) ∧
      (∀ a x, ∑ v : C, load a x v = dV * (T_ass.filter fun w => w a = x).card) ∧
      (∀ w ∈ T_un, ∀ P : Finset (Fin m_free), P.card = dV →
        ∃ a : Fin h', ∃ v : C, Λ < load a (w a) v + (P.filter fun p => f w p = v).card) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∅, ∅, fun _ => ∅, fun _ _ _ => 0,
      disjoint_empty_left _, empty_union _, by simp, fun _ _ _ => Nat.zero_le _,
      by simp, by simp, by simp⟩
  | @insert w S hwS ih =>
    obtain ⟨T_ass, T_un, pick, load, hdisj, hunion, hcard, hle, hload_eq, hsum_eq, hun⟩ := ih
    have hw_not_ass : w ∉ T_ass := fun h => hwS (hunion ▸ mem_union_left T_un h)
    have hw_not_un : w ∉ T_un := fun h => hwS (hunion ▸ mem_union_right T_ass h)
    by_cases hfit : ∃ P : Finset (Fin m_free), P.card = dV ∧
        ∀ (a : Fin h') (v : C), load a (w a) v + (P.filter fun p => f w p = v).card ≤ Λ
    · obtain ⟨P, hPcard, hPfit⟩ := hfit
      let load' (a : Fin h') (x : U) (v : C) : ℕ :=
        load a x v + if w a = x then (P.filter fun p => f w p = v).card else 0
      let pick' (z : Fin h' → U) : Finset (Fin m_free) := if z = w then P else pick z
      refine ⟨insert w T_ass, T_un, pick', load', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact disjoint_insert_left.mpr ⟨hw_not_un, hdisj⟩
      · rw [insert_union, hunion]
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · simp [pick', hPcard]
        · have hne : z ≠ w := fun h => hw_not_ass (h ▸ hz)
          simp [pick', hne, hcard z hz]
      · intro a x v
        dsimp [load']
        split_ifs with hwx
        · rw [← hwx]; exact hPfit a v
        · simpa using hle a x v
      · intro a x v
        have hfilt : (insert w T_ass).filter (fun z => z a = x) =
            if w a = x then insert w (T_ass.filter fun z => z a = x)
            else T_ass.filter fun z => z a = x := by
          ext z; by_cases hwx : w a = x <;> simp [hwx] <;> aesop
        rw [hfilt]
        have hcongr : ∀ z ∈ T_ass.filter (fun z => z a = x),
            ((pick' z).filter fun p => f z p = v).card =
              ((pick z).filter fun p => f z p = v).card := by
          intro z hz
          have hne : z ≠ w := fun h => hw_not_ass (h ▸ (mem_filter.mp hz).1)
          simp [pick', hne]
        dsimp [load']
        split_ifs with hwx
        · rw [sum_insert (fun h => hw_not_ass (mem_filter.mp h).1), sum_congr rfl hcongr,
            hload_eq a x v]
          simp [pick', add_comm]
        · rw [sum_congr rfl hcongr, hload_eq a x v, add_zero]
      · intro a x
        have hfilt : ((insert w T_ass).filter fun z => z a = x).card =
            (T_ass.filter fun z => z a = x).card + if w a = x then 1 else 0 := by
          have hinsert_eq : (insert w T_ass).filter (fun z => z a = x) =
              if w a = x then insert w (T_ass.filter fun z => z a = x)
              else T_ass.filter fun z => z a = x := by
            ext z; by_cases hwx : w a = x <;> simp [hwx] <;> aesop
          rw [hinsert_eq]
          split_ifs with hwx
          · rw [card_insert_of_notMem (fun h => hw_not_ass (mem_filter.mp h).1)]
          · simp
        dsimp [load']
        rw [sum_add_distrib, hsum_eq a x, hfilt, mul_add]
        congr 1
        split_ifs with hwx
        · rw [mul_one]
          have hfib : (∑ v : C, (P.filter fun p => f w p = v).card) = P.card :=
            (card_eq_sum_card_fiberwise (f := fun p => f w p) (fun _ _ => mem_univ _)).symm
          rw [hfib, hPcard]
        · simp
      · intro z hz Q hQ
        obtain ⟨a, v, hv⟩ := hun z hz Q hQ
        refine ⟨a, v, lt_of_lt_of_le hv ?_⟩
        dsimp [load']
        omega
    · push Not at hfit
      refine ⟨T_ass, insert w T_un, pick, load, ?_, ?_, hcard, hle, hload_eq, hsum_eq, ?_⟩
      · exact disjoint_insert_right.mpr ⟨hw_not_ass, hdisj⟩
      · rw [union_insert, hunion]
      · intro z hz Q hQ
        rcases mem_insert.mp hz with rfl | hz
        · exact hfit Q hQ
        · exact hun z hz Q hQ

/-! ### Finite Bernoulli product space and slice-wise concentration -/

/-- Single Bernoulli coin flip on `Bool` with `Pr[true] = r` (`0 < r < 1`). -/
def boolLaw (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : FinLaw Bool where
  p b := if b then r else 1 - r
  positive b := by cases b <;> dsimp <;> linarith
  total := by simp

/-- Product Bernoulli law on `C → Bool` (a random subset of `C` sampled independently at rate
`r`). -/
def subsetLaw (C : Type*) [Fintype C] [DecidableEq C] (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    FinLaw (C → Bool) where
  p s := ∏ v : C, (boolLaw r hr0 hr1).p (s v)
  positive s := prod_pos fun v _ => (boolLaw r hr0 hr1).positive (s v)
  total := by
    calc
      ∑ s : C → Bool, ∏ v : C, (boolLaw r hr0 hr1).p (s v)
          = ∏ _v : C, ∑ b : Bool, (boolLaw r hr0 hr1).p b :=
        (Fintype.prod_sum (fun (_ : C) (b : Bool) => (boolLaw r hr0 hr1).p b)).symm
      _ = 1 := Finset.prod_eq_one fun _ _ => (boolLaw r hr0 hr1).total

/-- Product law of `dV` independent random subsets `Fin dV → C → Bool`. -/
def multiSubsetLaw (C : Type*) [Fintype C] [DecidableEq C] (dV : ℕ) (r :
    ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    FinLaw (Fin dV → C → Bool) :=
  (subsetLaw C r hr0 hr1).iid dV

section Bernoulli

variable {C : Type*} [Fintype C] [DecidableEq C]

lemma subsetLaw_mean_prod (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (g : C → Bool → ℝ) :
    (subsetLaw C r hr0 hr1).mean (fun s => ∏ v : C, g v (s v)) =
      ∏ v : C, (boolLaw r hr0 hr1).mean (g v) := by
  simp only [FinLaw.mean, subsetLaw, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun v b => (boolLaw r hr0 hr1).p b * g v b)).symm

lemma subsetLaw_prob_single (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (v₀ : C) :
    (subsetLaw C r hr0 hr1).mean (fun s => if s v₀ = true then (1 : ℝ) else 0) = r := by
  have heq : ∀ s : C → Bool,
      (if s v₀ = true then (1 : ℝ) else 0) =
        ∏ v : C, (if v = v₀ then (if s v = true then (1 : ℝ) else 0) else 1) := by
    intro s
    rw [Finset.prod_eq_single v₀]
    · simp
    · intro v _ hne; simp [hne]
    · simp
  simp_rw [heq]
  rw [subsetLaw_mean_prod r hr0 hr1
    (fun v b => if v = v₀ then (if b = true then (1 : ℝ) else 0) else 1)]
  rw [Finset.prod_eq_single v₀]
  · simp [FinLaw.mean, boolLaw]
  · intro v _ hne
    have hconst : (fun b : Bool => if v = v₀ then (if b = true then (1 : ℝ) else 0) else 1) =
        fun _ => 1 := by funext b; simp [hne]
    rw [hconst, FinLaw.const]
  · simp

lemma subsetLaw_prob_pair (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (v₁ v₂ : C) :
    (subsetLaw C r hr0 hr1).mean
      (fun s => (if s v₁ = true then (1 : ℝ) else 0) * (if s v₂ =
        true then (1 : ℝ) else 0)) =
      if v₁ = v₂ then r else r ^ 2 := by
  by_cases hfirstPair : v₁ = v₂
  · subst hfirstPair
    simp only [↓reduceIte]
    have hsq : ∀ s : C → Bool,
        (if s v₁ = true then (1 : ℝ) else 0) * (if s v₁ = true then (1 : ℝ) else 0) =
          if s v₁ = true then (1 : ℝ) else 0 := by
      intro s; split_ifs <;> ring
    simp_rw [hsq]
    exact subsetLaw_prob_single r hr0 hr1 v₁
  · simp only [hfirstPair, ↓reduceIte]
    have heq : ∀ s : C → Bool,
        (if s v₁ = true then (1 : ℝ) else 0) * (if s v₂ = true then (1 : ℝ) else 0) =
          ∏ v : C, (if v = v₁ ∨ v = v₂ then (if s v = true then (1 :
            ℝ) else 0) else 1) := by
      intro s
      rw [← Finset.prod_subset (s₁ := ({v₁, v₂} : Finset C)) (subset_univ _)]
      · rw [prod_pair hfirstPair]
        simp
      · intro v _ hv
        simp only [mem_insert, mem_singleton, not_or] at hv
        simp [hv.1, hv.2]
    simp_rw [heq]
    rw [subsetLaw_mean_prod r hr0 hr1
      (fun v b => if v = v₁ ∨ v = v₂ then (if b = true then (1 : ℝ) else 0) else 1)]
    rw [← Finset.prod_subset (s₁ := ({v₁, v₂} : Finset C)) (subset_univ _)]
    · rw [prod_pair hfirstPair]
      have hleft : (boolLaw r hr0 hr1).mean
          (fun b => if v₁ = v₁ ∨ v₁ = v₂ then (if b = true then (1 :
            ℝ) else 0) else 1) = r := by
        simp [FinLaw.mean, boolLaw]
      have hright : (boolLaw r hr0 hr1).mean
          (fun b => if v₂ = v₁ ∨ v₂ = v₂ then (if b = true then (1 :
            ℝ) else 0) else 1) = r := by
        simp [FinLaw.mean, boolLaw]
      rw [hleft, hright, sq]
    · intro v _ hv
      simp only [mem_insert, mem_singleton, not_or] at hv
      have hconst : (fun b : Bool =>
          if v = v₁ ∨ v = v₂ then (if b = true then (1 :
            ℝ) else 0) else 1) = fun _ => 1 := by
        funext b; simp [hv.1, hv.2]
      rw [hconst, FinLaw.const]

/-- Universal AM-GM Chebyshev concentration for `|R| ~ Bin(|C|, r)`: for every `δ > 0`, `Pr[|R|
> 2 * r * |C| + 8 / δ] ≤ δ / 32`, with zero lower bound on `|C|`. -/
lemma subsetLaw_card_tail (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    let K : ℝ := 2 * r * (Fintype.card C : ℝ) + 8 / δ
    (subsetLaw C r hr0 hr1).mean
      (fun s => if K < ((univ.filter fun v : C => s v = true).card : ℝ) then (1 : ℝ) else 0) ≤
      δ / 32 := by
  intro K
  let P := subsetLaw C r hr0 hr1
  let X (s : C → Bool) : ℝ := ((univ.filter fun v : C => s v = true).card : ℝ)
  let μ : ℝ := r * (Fintype.card C : ℝ)
  have hXeq (s : C → Bool) : X s = ∑ v : C, if s v = true then (1 : ℝ) else 0 := by
    dsimp only [X]
    rw [Finset.card_filter, Nat.cast_sum]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp
  have hmean : P.mean X = μ := by
    unfold FinLaw.mean
    simp_rw [hXeq, mul_sum]
    rw [Finset.sum_comm]
    have hv_eq (v : C) : ∑ s : C → Bool, P.p s * (if s v = true then (1 : ℝ) else 0) = r :=
      subsetLaw_prob_single r hr0 hr1 v
    rw [sum_congr rfl fun v _ => hv_eq v]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsecond : P.mean (fun s => X s ^ 2) = μ ^ 2 + (Fintype.card C : ℝ) * r * (1 - r) := by
    have hsq (s : C → Bool) : X s ^ 2 =
        ∑ v₁ : C, ∑ v₂ : C,
          (if s v₁ = true then (1 : ℝ) else 0) * (if s v₂ = true then (1 : ℝ) else 0) := by
      rw [sq, hXeq, sum_mul_sum]
    simp_rw [hsq]
    unfold FinLaw.mean
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    have hinner (v₁ : C) :
        ∑ s : C → Bool, ∑ v₂ : C,
          P.p s * ((if s v₁ = true then (1 : ℝ) else 0) * (if s v₂ =
            true then (1 : ℝ) else 0)) =
          ∑ v₂ : C, if v₁ = v₂ then r else r ^ 2 := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun v₂ _ => subsetLaw_prob_pair r hr0 hr1 v₁ v₂
    simp_rw [hinner]
    have hsum_v (v₁ : C) :
        (∑ v₂ : C, if v₁ = v₂ then r else r ^ 2) =
          r + ((Fintype.card C : ℝ) - 1) * r ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ v₁)]
      simp only [↓reduceIte]
      have her : ∑ v₂ ∈ univ.erase v₁, (if v₁ = v₂ then r else r ^ 2) =
          ∑ _v₂ ∈ univ.erase v₁, r ^ 2 :=
        sum_congr rfl fun v₂ hv₂ => by simp [Ne.symm (mem_erase.mp hv₂).1]
      rw [her, sum_const, card_erase_of_mem (mem_univ v₁), card_univ, nsmul_eq_mul]
      have hpos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨v₁⟩
      rw [Nat.cast_sub hpos, Nat.cast_one]
    simp_rw [hsum_v]
    simp only [sum_const, card_univ, nsmul_eq_mul, μ]
    ring
  have hvar : P.mean (fun s => (X s - μ) ^ 2) ≤ μ := by
    have hexp : ∀ s : C → Bool, (X s - μ) ^ 2 = X s ^ 2 - 2 * μ * X s + μ ^ 2 :=
      fun s => by ring
    simp_rw [hexp]
    rw [FinLaw.add, show P.mean (fun s => X s ^ 2 - 2 * μ * X s) =
        P.mean (fun s => X s ^ 2) + P.mean (fun s => -(2 * μ) * X s) from by
          rw [← FinLaw.add]; apply FinLaw.eq; intro s; ring,
      FinLaw.mul_left, FinLaw.const, hsecond, hmean]
    have hcard0 : (0 : ℝ) ≤ (Fintype.card C : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hcard0 (show 0 ≤ r ^ 2 by positivity)]
  -- Chebyshev with `t = K - μ = μ + 8 / δ` and AM-GM `t^2 ≥ 32 * μ / δ`.
  let t : ℝ := μ + 8 / δ
  have ht_pos : 0 < t := by
    have hμ0 : 0 ≤ μ := by positivity
    positivity
  have ht_eq : K - μ = t := by dsimp [K, t, μ]; ring
  have hpt (s : C → Bool) :
      (if K < X s then (1 : ℝ) else 0) ≤ (X s - μ) ^ 2 / t ^ 2 := by
    split_ifs with hlt
    · rw [le_div_iff₀ (pow_pos ht_pos 2), one_mul]
      have hgt : t < X s - μ := by linarith
      exact pow_le_pow_left₀ ht_pos.le hgt.le 2
    · positivity
  have hamgm : 32 * μ / δ ≤ t ^ 2 := by
    have hsq : 0 ≤ (μ - 8 / δ) ^ 2 := sq_nonneg _
    dsimp [t]
    have : 4 * μ * (8 / δ) = 32 * μ / δ := by ring
    linarith [show (μ + 8 / δ) ^ 2 = (μ - 8 / δ) ^ 2 + 4 * μ * (8 / δ) by ring]
  calc
    P.mean (fun s => if K < X s then (1 : ℝ) else 0)
        ≤ P.mean (fun s => (X s - μ) ^ 2 / t ^ 2) := P.mono hpt
    _ = (t ^ 2)⁻¹ * P.mean (fun s => (X s - μ) ^ 2) := by
      simp_rw [div_eq_inv_mul]
      exact FinLaw.mul_left P (t ^ 2)⁻¹ _
    _ ≤ (t ^ 2)⁻¹ * μ := mul_le_mul_of_nonneg_left hvar (by positivity)
    _ ≤ δ / 32 := by
      rw [inv_mul_le_iff₀ (pow_pos ht_pos 2)]
      have hmul := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ δ / 32)
      have hδ_eq : δ / 32 * (32 * μ / δ) = μ := by field_simp [hδ.ne']
      linarith

lemma multiSubsetLaw_mean_prod (dV : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (g : Fin dV → (C → Bool) → ℝ) :
    (multiSubsetLaw C dV r hr0 hr1).mean (fun R => ∏ q : Fin dV, g q (R q)) =
      ∏ q : Fin dV, (subsetLaw C r hr0 hr1).mean (g q) := by
  simp only [FinLaw.mean, multiSubsetLaw, FinLaw.iid, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun q s => (subsetLaw C r hr0 hr1).p s * g q s)).symm

/-- Elementary tail bound (sharper and simpler than Chebyshev + Cauchy-Schwarz): if `0 < μ₀`
and `P.mean X ≤ μ₀`, then `𝔼[X * 1_{X > 2 μ₀}] ≤ 2 * Var(X) / μ₀`. -/
lemma tail_expectation_le_two_var_div {Ω : Type*} [Fintype Ω] (P : FinLaw Ω)
    (X : Ω → ℝ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hmean_le : P.mean X ≤ μ₀) :
    P.mean (fun ω => if 2 * μ₀ < X ω then X ω else 0) ≤
      2 * P.mean (fun ω => (X ω - P.mean X) ^ 2) / μ₀ := by
  have hpt (ω : Ω) :
      (if 2 * μ₀ < X ω then X ω else 0) ≤ 2 * (X ω - P.mean X) ^ 2 / μ₀ := by
    split_ifs with hlt
    · rw [le_div_iff₀ hμ₀]
      have hμ₀_lt : μ₀ < X ω - P.mean X := by linarith
      have hX_lt : X ω < 2 * (X ω - P.mean X) := by linarith
      nlinarith
    · positivity
  calc
    P.mean (fun ω => if 2 * μ₀ < X ω then X ω else 0)
        ≤ P.mean (fun ω => 2 * (X ω - P.mean X) ^ 2 / μ₀) := P.mono hpt
    _ = 2 * P.mean (fun ω => (X ω - P.mean X) ^ 2) / μ₀ := by
      have hμ₀_lt : (fun ω => 2 * (X ω - P.mean X) ^ 2 / μ₀) =
          fun ω => (2 / μ₀) * (X ω - P.mean X) ^ 2 := by funext ω; ring
      rw [hμ₀_lt, FinLaw.mul_left]
      ring

/-- Deterministic extraction of `dV` subsets `R₁, ..., R_{dV} ⊆ C` from an assigned tuple set
`T_ass ⊆ (Fin h' → U)` of density `≥ (c₀ / 2) * M ^ h'` satisfying the slice load cap `Λ`:
whenever `8 * h' * dV * Λ ≤ c₀ * r ^ dV * M ^ (h' - 1)`, there exist `R : Fin dV → Finset C`
whose union has size at most `dV * (2 * r * |C| + 128 * dV / c₀)` and a surviving hit subset
`W' ⊆ T_ass` with `|W'| ≥ (c₀ / 8) * r ^ dV * M ^ h'` and every slice of `W'` of size at most
`2 * r ^ dV * M ^ (h' - 1)`. -/
theorem bernoulli_slice_extract {U : Type*} [DecidableEq U] [Fintype U]
    {h' dV Λ : ℕ}
    (hh' : 0 < h') (hdV : 0 < dV) (hM : 0 < Fintype.card U)
    (T_ass : Finset (Fin h' → U)) (P_fn : (Fin h' → U) → Fin dV → C)
    {c₀ r : ℝ} (hc₀ : 0 < c₀) (hr0 : 0 < r) (hr1 : r < 1)
    (hdense : (c₀ / 2) * (Fintype.card U : ℝ) ^ h' ≤ (T_ass.card : ℝ))
    (hcap : ∀ (a : Fin h') (x : U) (v : C),
      ∑ w ∈ T_ass.filter (fun w => w a = x),
        (univ.filter fun q : Fin dV => P_fn w q = v).card ≤ Λ)
    (hΛ_small : 8 * (h' : ℝ) * (dV : ℝ) * (Λ : ℝ) ≤
      c₀ * r ^ dV * (Fintype.card U : ℝ) ^ (h' - 1)) :
    ∃ (R : Fin dV → Finset C) (W' : Finset (Fin h' → U)),
      ((univ.biUnion R).card : ℝ) ≤
        (dV : ℝ) * (2 * r * (Fintype.card C : ℝ) + 256 * (dV : ℝ) / c₀) ∧
      W' ⊆ T_ass ∧
      (∀ w ∈ W', ∀ q : Fin dV, P_fn w q ∈ R q) ∧
      (c₀ / 8) * r ^ dV * (Fintype.card U : ℝ) ^ h' ≤ (W'.card : ℝ) ∧
      (∀ (a : Fin h') (x : U),
        ((W'.filter fun w => w a = x).card : ℝ) ≤
          2 * r ^ dV * (Fintype.card U : ℝ) ^ (h' - 1)) := by
  let Ω := Fin dV → C → Bool
  let LawΩ := multiSubsetLaw C dV r hr0 hr1
  let M : ℝ := (Fintype.card U : ℝ)
  have hMpos : 0 < M := by dsimp only [M]; exact_mod_cast hM
  let μ₀ : ℝ := r ^ dV * M ^ (h' - 1)
  have hμ₀pos : 0 < μ₀ := by positivity
  let hit (R : Ω) (w : Fin h' → U) : Prop := ∀ q : Fin dV, R q (P_fn w q) = true
  let ind (R : Ω) (w : Fin h' → U) : ℝ := if hit R w then 1 else 0
  have hind_prod (R : Ω) (w : Fin h' → U) :
      ind R w = ∏ q : Fin dV, if R q (P_fn w q) = true then (1 : ℝ) else 0 := by
    by_cases h : hit R w
    · simp only [ind, h, ↓reduceIte]
      exact (prod_eq_one fun q _ => by simp [h q]).symm
    · simp only [ind, h, ↓reduceIte]
      dsimp only [hit] at h
      push Not at h
      obtain ⟨q, hq⟩ := h
      exact (prod_eq_zero (mem_univ q) (by simp [hq])).symm
  have hmean_hit (w : Fin h' → U) : LawΩ.mean (fun R => ind R w) = r ^ dV := by
    dsimp only [LawΩ]
    simp_rw [hind_prod]
    rw [multiSubsetLaw_mean_prod dV r hr0 hr1
      (fun q s => if s (P_fn w q) = true then (1 : ℝ) else 0)]
    simp_rw [subsetLaw_prob_single]
    simp
  have hmean_pair (w w' : Fin h' → U) :
      LawΩ.mean (fun R => ind R w * ind R w') =
        r ^ (2 * dV - (univ.filter fun q : Fin dV => P_fn w q = P_fn w' q).card) := by
    dsimp only [LawΩ]
    have hprod (R : Ω) : ind R w * ind R w' =
        ∏ q : Fin dV,
          (if R q (P_fn w q) = true then (1 : ℝ) else 0) *
            (if R q (P_fn w' q) = true then (1 : ℝ) else 0) := by
      rw [hind_prod, hind_prod, prod_mul_distrib]
    simp_rw [hprod]
    rw [multiSubsetLaw_mean_prod dV r hr0 hr1
      (fun q s => (if s (P_fn w q) = true then (1 : ℝ) else 0) *
        (if s (P_fn w' q) = true then (1 : ℝ) else 0))]
    simp_rw [subsetLaw_prob_pair]
    let S := univ.filter fun q : Fin dV => P_fn w q = P_fn w' q
    have hsplit : (∏ q : Fin dV, if P_fn w q = P_fn w' q then r else r ^ 2) =
        (∏ _q ∈ S, r) * (∏ _q ∈ univ \ S, r ^ 2) := by
      have hun : S ∪ (univ \ S) = univ := union_sdiff_of_subset (subset_univ S)
      conv_lhs => rw [← hun, Finset.prod_union disjoint_sdiff_self_right]
      congr 1
      · exact prod_congr rfl fun q hq => by simp [(mem_filter.mp hq).2]
      · exact prod_congr rfl fun q hq => by
          have hne : P_fn w q ≠ P_fn w' q := fun he =>
            (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨mem_univ _, he⟩)
          simp [hne]
    rw [hsplit, prod_const, prod_const, ← pow_mul, ← pow_add]
    congr 1
    have hScard : S.card + (univ \ S).card = dV := by
      have := card_sdiff_add_card_inter (univ : Finset (Fin dV)) S
      rw [inter_eq_right.mpr (subset_univ _)] at this
      simpa [add_comm] using this
    dsimp only [S] at hScard ⊢
    omega
  -- Slice counts `X a x R` and variance bound.
  let slice (a : Fin h') (x : U) : Finset (Fin h' → U) := T_ass.filter fun w => w a = x
  have hslice_card (a : Fin h') (x : U) : ((slice a x).card : ℝ) ≤ M ^ (h' - 1) := by
    let g (w : Fin h' → U) : ↥((univ : Finset (Fin h')).erase a) → U := fun j => w j.val
    have hinj : Set.InjOn g (slice a x) := by
      intro w₁ hw₁ w₂ hw₂ hge
      funext j
      by_cases hj : j = a
      · subst hj; exact (mem_filter.mp hw₁).2.trans (mem_filter.mp hw₂).2.symm
      · exact congrFun hge ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩⟩
    have hle := (card_image_of_injOn hinj).symm.le.trans (card_le_univ _)
    rw [Fintype.card_fun, Fintype.card_coe, card_erase_of_mem (mem_univ a), card_univ,
      Fintype.card_fin] at hle
    dsimp only [M]
    exact_mod_cast hle
  let X (a : Fin h') (x : U) (R : Ω) : ℝ := ∑ w ∈ slice a x, ind R w
  have hX_mean (a : Fin h') (x : U) : LawΩ.mean (X a x) = ((slice a x).card : ℝ) * r ^ dV := by
    unfold FinLaw.mean
    simp_rw [X, mul_sum]
    rw [Finset.sum_comm]
    have hw_eq (w : Fin h' → U) : ∑ R : Ω, LawΩ.p R * ind R w = r ^ dV := hmean_hit w
    rw [sum_congr rfl fun w _ => hw_eq w]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hX_var (a : Fin h') (x : U) :
      LawΩ.mean (fun R => (X a x R - LawΩ.mean (X a x)) ^ 2) ≤
        (dV : ℝ) * M ^ (h' - 1) * (Λ : ℝ) * r ^ dV := by
    have hcov : LawΩ.mean (fun R => (X a x R - LawΩ.mean (X a x)) ^ 2) =
        ∑ w ∈ slice a x, ∑ w' ∈ slice a x,
          (r ^ (2 * dV - (univ.filter fun q : Fin dV => P_fn w q = P_fn w' q).card) -
            r ^ (2 * dV)) := by
      have hexp (R : Ω) : (X a x R - LawΩ.mean (X a x)) ^ 2 =
          X a x R ^ 2 + (-2 * LawΩ.mean (X a x)) * X a x R + LawΩ.mean (X a x) ^ 2 := by ring
      simp_rw [hexp]
      rw [FinLaw.add, FinLaw.add, FinLaw.mul_left, FinLaw.const]
      have hsq_mean : LawΩ.mean (fun R => X a x R ^ 2) =
          ∑ w ∈ slice a x, ∑ w' ∈ slice a x,
            r ^ (2 * dV - (univ.filter fun q : Fin dV => P_fn w q = P_fn w' q).card) := by
        have hsq (R : Ω) : X a x R ^ 2 = ∑ w ∈ slice a x,
          ∑ w' ∈ slice a x, ind R w * ind R w' := by
          rw [sq, sum_mul_sum]
        simp_rw [hsq]
        unfold FinLaw.mean
        simp_rw [mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
        exact sum_congr rfl fun w' _ => hmean_pair w w'
      rw [hsq_mean, hX_mean]
      have hconst_sum : ∑ _w ∈ slice a x, ∑ _w' ∈ slice a x, r ^ (2 * dV) =
          (((slice a x).card : ℝ) * r ^ dV) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]
        rw [mul_pow, ← pow_mul, mul_comm dV 2]
        ring
      simp_rw [sum_sub_distrib]
      rw [hconst_sum]
      ring
    rw [hcov]
    have hcap' : ∀ v : C,
        ∑ w ∈ slice a x, (univ.filter fun q : Fin dV => P_fn w q = v).card ≤ Λ := fun v => by
      convert hcap a x v
    have hvb := load_cap_variance_bound (slice a x) dV Λ P_fn r hr0 hr1.le hcap'
    refine hvb.trans ?_
    have hsc := hslice_card a x
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (pow_nonneg hr0.le _)
  -- Surviving set `W_of R`: hit tuples with NO overloaded slice.
  let overloaded (R : Ω) (a : Fin h') (x : U) : Prop := 2 * μ₀ < X a x R
  let W_of (R : Ω) : Finset (Fin h' → U) :=
    T_ass.filter fun w => hit R w ∧ ∀ a : Fin h', ¬ overloaded R a (w a)
  have hW_slice_le (R : Ω) (a : Fin h') (x : U) :
      ((W_of R |>.filter fun w => w a = x).card : ℝ) ≤ 2 * μ₀ := by
    by_cases hov : overloaded R a x
    · have hempty : (W_of R).filter (fun w => w a = x) = ∅ := by
        ext w
        simp only [W_of, mem_filter, notMem_empty, iff_false, not_and]
        intro ⟨_, _, hok⟩ hwx
        exact hok a (hwx.symm ▸ hov)
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    · have hle : ((W_of R).filter fun w => w a = x).card ≤
          ((slice a x).filter fun w => hit R w).card := by
        apply card_le_card
        intro w hw
        obtain ⟨hwW, hwa⟩ := mem_filter.mp hw
        obtain ⟨hwT, hhit, _⟩ := mem_filter.mp hwW
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hwT, hwa⟩, hhit⟩
      have hX_eq : (((slice a x).filter fun w => hit R w).card : ℝ) = X a x R := by
        simp only [X, ind, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero]
      have hnot : X a x R ≤ 2 * μ₀ := le_of_not_gt hov
      exact (Nat.cast_le.mpr hle).trans (hX_eq.le.trans hnot)
  have hW_det_ub (R : Ω) : ((W_of R).card : ℝ) ≤ 2 * r ^ dV * M ^ h' := by
    let a0 : Fin h' := ⟨0, hh'⟩
    have hfib : (W_of R).card = ∑ x : U, ((W_of R).filter fun w => w a0 = x).card :=
      card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    have hpow : M * M ^ (h' - 1) = M ^ h' := by
      conv_rhs => rw [← Nat.sub_add_cancel hh', pow_succ']
    calc
      ((W_of R).card : ℝ) = ∑ x : U, (((W_of R).filter fun w => w a0 = x).card : ℝ) := by
        exact_mod_cast hfib
      _ ≤ ∑ _x : U, 2 * μ₀ := sum_le_sum fun x _ => hW_slice_le R a0 x
      _ = M * (2 * (r ^ dV * M ^ (h' - 1))) := by simp [M, μ₀]
      _ = 2 * r ^ dV * (M * M ^ (h' - 1)) := by ring
      _ = 2 * r ^ dV * M ^ h' := by rw [hpow]
  -- Lower bound `𝔼[|W_of|]` via `|hit| - ∑_{a,x} X_{a,x} 1_{overloaded}`.
  have hW_pt_lb (R : Ω) :
      (∑ w ∈ T_ass, ind R w) -
        ∑ a : Fin h', ∑ x : U, (if 2 * μ₀ < X a x R then X a x R else 0) ≤
        ((W_of R).card : ℝ) := by
    have hbad :
        (∑ w ∈ T_ass, ind R w) - ((W_of R).card : ℝ) ≤
          ∑ a : Fin h', ∑ x : U, (if 2 * μ₀ < X a x R then X a x R else 0) := by
      have hdiff : (∑ w ∈ T_ass, ind R w) - ((W_of R).card : ℝ) =
          ∑ w ∈ T_ass, if hit R w ∧ ∃ a : Fin h',
            overloaded R a (w a) then (1 : ℝ) else 0 := by
        have hWsum : ((W_of R).card : ℝ) =
            ∑ w ∈ T_ass, if hit R w ∧ ∀ a : Fin h',
              ¬ overloaded R a (w a) then (1 : ℝ) else 0 := by
          simp only [W_of, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
            Nat.cast_zero]
        rw [hWsum, ← sum_sub_distrib]
        refine sum_congr rfl fun w _ => ?_
        by_cases hhit : hit R w <;> by_cases hov : ∃ a : Fin h', overloaded R a (w a)
        · have hnot : ¬ ∀ a : Fin h', ¬ overloaded R a (w a) := by
            push Not; exact hov
          simp [ind, hhit, hov, hnot]
        · have hall : ∀ a : Fin h', ¬ overloaded R a (w a) := by
            intro a ha; exact hov ⟨a, ha⟩
          simp [ind, hhit, hall]
        · simp [ind, hhit]
        · simp [ind, hhit]
      rw [hdiff]
      calc
        ∑ w ∈ T_ass, (if hit R w ∧ ∃ a : Fin h', overloaded R a (w a) then (1 : ℝ) else 0)
            ≤ ∑ w ∈ T_ass, ∑ a : Fin h',
                if hit R w ∧ overloaded R a (w a) then (1 : ℝ) else 0 := by
          refine sum_le_sum fun w _ => ?_
          split_ifs with h
          · obtain ⟨hhit, a, ha⟩ := h
            calc
              (1 : ℝ) = if hit R w ∧ overloaded R a (w a) then 1 else 0 := by simp [hhit, ha]
              _ ≤ ∑ b : Fin h', if hit R w ∧ overloaded R b (w b) then (1 : ℝ) else 0 :=
                single_le_sum (f := fun b : Fin h' =>
                  if hit R w ∧ overloaded R b (w b) then (1 : ℝ) else 0)
                  (fun b _ => by split_ifs <;> norm_num) (mem_univ a)
          · exact sum_nonneg fun b _ => by split_ifs <;> norm_num
        _ = ∑ a : Fin h', ∑ w ∈ T_ass,
              if hit R w ∧ overloaded R a (w a) then (1 : ℝ) else 0 := Finset.sum_comm
        _ = ∑ a : Fin h', ∑ x : U, (if 2 * μ₀ < X a x R then X a x R else 0) := by
          refine sum_congr rfl fun a _ => ?_
          have hpart := Finset.sum_fiberwise_of_maps_to (s := T_ass) (t := (univ : Finset U))
            (g := fun w => w a) (fun _ _ => mem_univ _)
            (f := fun w => if hit R w ∧ overloaded R a (w a) then (1 : ℝ) else 0)
          rw [← hpart]
          refine sum_congr rfl fun x _ => ?_
          by_cases hov : 2 * μ₀ < X a x R
          · simp only [hov, ↓reduceIte, X, ind, slice]
            refine sum_congr rfl fun w hw => ?_
            have hwa : w a = x := (mem_filter.mp hw).2
            simp [overloaded, hwa, hov]
          · simp only [hov, ↓reduceIte]
            exact sum_eq_zero fun w hw => by
              have hwa : w a = x := (mem_filter.mp hw).2
              simp [overloaded, hwa, hov]
    linarith
  have hmean_W_lb : (c₀ / 4) * r ^ dV * M ^ h' ≤ LawΩ.mean (fun R =>
    ((W_of R).card : ℝ)) := by
    have hmean_hit_sum : LawΩ.mean (fun R => ∑ w ∈ T_ass,
      ind R w) = (T_ass.card : ℝ) * r ^ dV := by
      unfold FinLaw.mean
      simp_rw [mul_sum]
      rw [Finset.sum_comm]
      have hw_eq (w : Fin h' → U) : ∑ R : Ω, LawΩ.p R * ind R w = r ^ dV := hmean_hit w
      rw [sum_congr rfl fun w _ => hw_eq w]
      simp only [sum_const, nsmul_eq_mul]
    have hmean_bad_ub :
        LawΩ.mean (fun R => ∑ a : Fin h', ∑ x : U,
          if 2 * μ₀ < X a x R then X a x R else 0) ≤
          2 * (h' : ℝ) * (dV : ℝ) * M * (Λ : ℝ) := by
      have hlin :
          LawΩ.mean (fun R => ∑ a : Fin h', ∑ x : U,
            if 2 * μ₀ < X a x R then X a x R else 0) =
            ∑ a : Fin h', ∑ x : U, LawΩ.mean (fun R =>
              if 2 * μ₀ < X a x R then X a x R else 0) := by
        unfold FinLaw.mean
        simp_rw [mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun a _ => Finset.sum_comm
      rw [hlin]
      calc
        ∑ a : Fin h', ∑ x : U, LawΩ.mean (fun R => if 2 * μ₀ < X a x R then X a x R else 0)
            ≤ ∑ a : Fin h', ∑ x : U, 2 * ((dV : ℝ) * M ^ (h' - 1) *
              (Λ : ℝ) * r ^ dV) / μ₀ := by
          refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
          have hml : LawΩ.mean (X a x) ≤ μ₀ := by
            rw [hX_mean]
            dsimp only [μ₀]
            rw [mul_comm (r ^ dV)]
            exact mul_le_mul_of_nonneg_right (hslice_card a x) (by positivity)
          exact (tail_expectation_le_two_var_div LawΩ (X a x) hμ₀pos hml).trans
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hX_var a x) (by norm_num)) hμ₀pos.le)
        _ = (h' : ℝ) * M * (2 * ((dV : ℝ) * M ^ (h' - 1) * (Λ : ℝ) *
          r ^ dV) / (r ^ dV * M ^ (h' - 1))) := by
          simp [M, μ₀, mul_assoc]
        _ = 2 * (h' : ℝ) * (dV : ℝ) * M * (Λ : ℝ) := by
          have hne : r ^ dV * M ^ (h' - 1) ≠ 0 := by positivity
          field_simp [hne]
    have hmono := LawΩ.mono hW_pt_lb
    have hsub_mean :
        LawΩ.mean (fun R => (∑ w ∈ T_ass, ind R w) -
            ∑ a : Fin h', ∑ x : U, if 2 * μ₀ < X a x R then X a x R else 0) =
          LawΩ.mean (fun R => ∑ w ∈ T_ass, ind R w) -
            LawΩ.mean (fun R => ∑ a : Fin h', ∑ x : U,
              if 2 * μ₀ < X a x R then X a x R else 0) := by
      have heq_left := FinLaw.add LawΩ (fun R => ∑ w ∈ T_ass, ind R w)
        (fun R => (-1 : ℝ) * ∑ a : Fin h', ∑ x : U,
          if 2 * μ₀ < X a x R then X a x R else 0)
      rw [FinLaw.mul_left] at heq_left
      have hT_mem : (fun R => (∑ w ∈ T_ass, ind R w) -
            ∑ a : Fin h', ∑ x : U, if 2 * μ₀ < X a x R then X a x R else 0) =
          fun R => (∑ w ∈ T_ass, ind R w) +
            (-1 : ℝ) * ∑ a : Fin h', ∑ x : U, if 2 * μ₀ < X a x R then X a x R else 0 := by
        funext R; ring
      rw [hT_mem, heq_left]; ring
    rw [hsub_mean, hmean_hit_sum] at hmono
    have hpow : M * M ^ (h' - 1) = M ^ h' := by
      conv_rhs => rw [← Nat.sub_add_cancel hh', pow_succ']
    have hbad_small : 2 * (h' : ℝ) * (dV : ℝ) * M * (Λ : ℝ) ≤
      (c₀ / 4) * r ^ dV * M ^ h' := by
      have hmul := mul_le_mul_of_nonneg_right hΛ_small hMpos.le
      have hl : 8 * (h' : ℝ) * (dV : ℝ) * (Λ : ℝ) * M = 4 * (2 *
        (h' : ℝ) * (dV : ℝ) * M * (Λ : ℝ)) := by ring
      have hr : c₀ * r ^ dV * M ^ (h' - 1) * M = 4 * ((c₀ / 4) * r ^ dV * M ^ h') := by
        rw [← hpow]; ring
      linarith
    have hdense_r : (c₀ / 2) * r ^ dV * M ^ h' ≤ (T_ass.card : ℝ) * r ^ dV := by
      have := mul_le_mul_of_nonneg_right hdense (show 0 ≤ r ^ dV by positivity)
      linarith
    linarith
  -- Good-size event for all `R q` using universal AM-GM Chebyshev (`δ = c₀ / (32 * dV)`).
  let δ : ℝ := c₀ / (32 * (dV : ℝ))
  have hδpos : 0 < δ := by positivity
  let K_sz : ℝ := 2 * r * (Fintype.card C : ℝ) + 8 / δ
  have hK_eq : K_sz = 2 * r * (Fintype.card C : ℝ) + 256 * (dV : ℝ) / c₀ := by
    dsimp [K_sz, δ]; field_simp [hc₀.ne']; ring
  let goodR (R : Ω) : Prop :=
    ∀ q : Fin dV, ((univ.filter fun v : C => R q v = true).card : ℝ) ≤ K_sz
  have hbadR_prob : LawΩ.mean (fun R => if goodR R then (0 : ℝ) else 1) ≤ c₀ / 32 := by
    have hpt (R : Ω) :
        (if goodR R then (0 : ℝ) else (1 : ℝ)) ≤
          ∑ q : Fin dV,
            if K_sz < ((univ.filter fun v : C =>
              R q v = true).card : ℝ) then (1 : ℝ) else 0 := by
      split_ifs with hg
      · exact sum_nonneg fun q _ => by split_ifs <;> norm_num
      · simp only [goodR, not_forall, not_le] at hg
        obtain ⟨q, hq⟩ := hg
        calc
          (1 : ℝ) = if K_sz < ((univ.filter fun v : C =>
            R q v = true).card : ℝ) then 1 else 0 := by
            simp [hq]
          _ ≤ ∑ q' : Fin dV,
                if K_sz < ((univ.filter fun v : C =>
                  R q' v = true).card : ℝ) then (1 : ℝ) else 0 :=
            single_le_sum (f := fun q' : Fin dV =>
              if K_sz < ((univ.filter fun v : C => R q' v = true).card : ℝ) then (1 : ℝ) else 0)
              (fun q' _ => by split_ifs <;> norm_num) (mem_univ q)
    calc
      LawΩ.mean (fun R => if goodR R then (0 : ℝ) else 1)
          ≤ LawΩ.mean (fun R => ∑ q : Fin dV,
              if K_sz < ((univ.filter fun v : C =>
                R q v = true).card : ℝ) then (1 : ℝ) else 0) :=
        LawΩ.mono hpt
      _ = ∑ q : Fin dV, LawΩ.mean (fun R =>
            if K_sz < ((univ.filter fun v : C =>
              R q v = true).card : ℝ) then (1 : ℝ) else 0) := by
        unfold FinLaw.mean
        simp_rw [mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ _q : Fin dV, δ / 32 := by
        refine sum_le_sum fun q _ => ?_
        have hmarg : LawΩ.mean (fun R =>
            if K_sz < ((univ.filter fun v : C => R q v = true).card : ℝ) then (1 : ℝ) else 0) =
            (subsetLaw C r hr0 hr1).mean (fun s =>
              if K_sz < ((univ.filter fun v : C =>
                s v = true).card : ℝ) then (1 : ℝ) else 0) := by
          have hprod (R : Ω) :
              (if K_sz < ((univ.filter fun v : C =>
                R q v = true).card : ℝ) then (1 : ℝ) else 0) =
                ∏ q' : Fin dV,
                  if q' = q then
                    (if K_sz < ((univ.filter fun v : C =>
                      R q' v = true).card : ℝ) then (1 : ℝ) else 0)
                  else 1 := by
            rw [Finset.prod_eq_single q]
            · simp
            · intro q' _ hne; simp [hne]
            · simp
          simp_rw [hprod]
          dsimp only [LawΩ]
          rw [multiSubsetLaw_mean_prod dV r hr0 hr1
            (fun q' s => if q' = q then
              (if K_sz < ((univ.filter fun v : C => s v = true).card : ℝ) then (1 : ℝ) else 0)
            else 1), Finset.prod_eq_single q]
          · simp
          · intro q' _ hne
            have hconst : (fun s : C → Bool =>
                if q' = q then
                  (if K_sz < ((univ.filter fun v : C =>
                    s v = true).card : ℝ) then (1 : ℝ) else 0)
                else 1) = fun _ => 1 := by funext s; simp [hne]
            rw [hconst, FinLaw.const]
          · simp
        rw [hmarg]
        exact subsetLaw_card_tail r hr0 hr1 hδpos
      _ = (dV : ℝ) * (δ / 32) := by simp
      _ ≤ c₀ / 32 := by
        dsimp [δ]
        have hdVpos : (0 : ℝ) < (dV : ℝ) := by exact_mod_cast hdV
        have heq : (dV : ℝ) * (c₀ / (32 * (dV : ℝ)) / 32) = c₀ / 1024 := by
          field_simp [hdVpos.ne']; ring
        rw [heq]
        linarith
  -- Combine `𝔼[|W_of|]` and `𝔼[|W_of| * 1_{¬ goodR}]` to select deterministic `R`.
  have hgood_mean :
      (c₀ / 8) * r ^ dV * M ^ h' <
        LawΩ.mean (fun R => if goodR R then ((W_of R).card : ℝ) else 0) := by
    have hsplit (R : Ω) :
        ((W_of R).card : ℝ) ≤
          (if goodR R then ((W_of R).card : ℝ) else 0) +
            (2 * r ^ dV * M ^ h') * (if goodR R then (0 : ℝ) else 1) := by
      split_ifs with hg
      · simp
      · simp [hW_det_ub R]
    have heq_left := LawΩ.mono hsplit
    rw [FinLaw.add, FinLaw.mul_left] at heq_left
    have hr_le : (2 * r ^ dV * M ^ h') * LawΩ.mean (fun R => if goodR R then (0 : ℝ) else 1) ≤
        (c₀ / 16) * r ^ dV * M ^ h' := by
      have := mul_le_mul_of_nonneg_left hbadR_prob (show 0 ≤ 2 * r ^ dV * M ^ h' by positivity)
      linarith
    have hpos_term : 0 < (c₀ / 16) * r ^ dV * M ^ h' := by positivity
    linarith
  obtain ⟨R, hR⟩ : ∃ R : Ω, (c₀ / 8) * r ^ dV * M ^ h' <
      if goodR R then ((W_of R).card : ℝ) else 0 := by
    by_contra hall
    push Not at hall
    have hle := (LawΩ.mono hall).trans_eq (LawΩ.const _)
    linarith
  have hRgood : goodR R := by
    by_contra hbad
    rw [ite_eq_right hbad] at hR
    have : 0 < (c₀ / 8) * r ^ dV * M ^ h' := by positivity
    linarith
  rw [ite_eq_left hRgood] at hR
  let Rset (q : Fin dV) : Finset C := univ.filter fun v : C => R q v = true
  refine ⟨Rset, W_of R, ?_, filter_subset _ _, ?_, hR.le,
    fun a x => (hW_slice_le R a x).trans_eq (by dsimp only [μ₀, M]; ring)⟩
  · calc
      ((univ.biUnion Rset).card : ℝ)
          ≤ (∑ q : Fin dV, (Rset q).card : ℕ) := Nat.cast_le.mpr card_biUnion_le
      _ = ∑ q : Fin dV, ((Rset q).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _q : Fin dV, K_sz := sum_le_sum fun q _ => hRgood q
      _ = (dV : ℝ) * K_sz := by simp
      _ = (dV : ℝ) * (2 * r * (Fintype.card C : ℝ) + 256 * (dV : ℝ) / c₀) := by rw [hK_eq]
  · intro w hw q
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.1 q⟩

end Bernoulli

/-! ### Signed-ball and equivalence wrappers for recursive absorption -/

/-- Sum of `k` elements from a set `S` (with signs `±1`) lies in `signedBall k S`. -/
lemma sum_mem_signedBall_card {G ι : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset ι) (g : ι → G) (S : Finset G) (hg : ∀ i ∈ s, g i ∈ S) :
    (∑ i ∈ s, g i) ∈ signedBall s.card S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_signedBall 0 S
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, add_comm s.card 1]
    exact signedBall_add_mem (mem_signedBall_one (hg i (mem_insert_self i s)))
      (ih fun j hj => hg j (mem_insert_of_mem hj))

/-- If `x - c₁ - c₂ ∈ E` with `c₁, c₂ ∈ C`, then `x ∈ (2 : ℕ) • C + E`. -/
lemma mem_two_smul_add_of_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    {C E : Finset G} {x c₁ c₂ : G} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hsub : x - c₁ - c₂ ∈ E) : x ∈ (2 : ℕ) • C + E := by
  have hC_mem : c₁ + c₂ ∈ (2 : ℕ) • C := by
    rw [two_nsmul]; exact add_mem_add hc₁ hc₂
  refine mem_add.mpr ⟨c₁ + c₂, hC_mem, x - c₁ - c₂, hsub, ?_⟩
  abel

/-- If a sum of at most `2` elements of `C` (`0 ∈ C`) is subtracted from `x` and lands in `E`,
then `x ∈ (2 : ℕ) • C + E`. -/
lemma mem_two_smul_of_sum_le_two {G ι : Type*} [AddCommGroup G] [DecidableEq G]
    {C E : Finset G} (hcardC_mem : (0 : G) ∈ C) {s : Finset ι} (hs : s.card ≤ 2)
    {g : ι → G} (hg : ∀ i ∈ s, g i ∈ C) {x : G} (hsub : x - ∑ i ∈ s, g i ∈ E) :
    x ∈ (2 : ℕ) • C + E := by
  classical
  have hsum : (∑ i ∈ s, g i) ∈ (2 : ℕ) • C := by
    have hmem : ∀ n : ℕ, ∀ t : Finset ι, t.card = n → (∀ i ∈ t, g i ∈ C) →
        (∑ i ∈ t, g i) ∈ n • C := by
      intro n
      induction n with
      | zero =>
        intro t ht _
        rw [card_eq_zero.mp ht]
        simp
      | succ n ih =>
        intro t ht hgt
        obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < t.card)
        rw [← add_sum_erase _ _ ha, succ_nsmul, add_comm]
        exact add_mem_add (hgt a ha)
          (ih (t.erase a) (by rw [card_erase_of_mem ha, ht]; omega)
            fun i hi => hgt i (mem_of_mem_erase hi))
    exact nsmul_subset_nsmul Subset.rfl hcardC_mem hs (hmem s.card s rfl hg)
  exact mem_add.mpr ⟨∑ i ∈ s, g i, hsum, x - ∑ i ∈ s, g i, hsub, by abel⟩

open scoped Classical in
/-- Equivalence wrapper applying `two_scale_hit` to an arbitrary finite index set `A_act` and
output index type `I_out`. -/
theorem two_scale_hit_finset {I_in I_out U : Type} [Fintype I_out] [Fintype U]
    (A_act : Finset I_in) (hl : Fintype.card I_out < A_act.card)
    (W : Finset (A_act → U)) (aux : (A_act → U) → I_out → U)
    {ρ C₁ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hC₁ : 1 ≤ C₁)
    (hW_dense : ρ * (Fintype.card U : ℝ) ^ A_act.card ≤ (W.card : ℝ))
    (hW_slice : ∀ (a : A_act) (x : U),
      ((W.filter fun w => w a = x).card : ℝ) ≤ C₁ * ρ * (Fintype.card U :
        ℝ) ^ (A_act.card - 1)) :
    let h' := A_act.card
    let l := Fintype.card I_out
    let I := Fin h' ⊕ Fin l
    let typesI := Fintype.card (Finset I)
    let choicesI := Fintype.card (I × Finset (Finset I))
    ∃ a : A_act, ∃ M_hit Y : Finset U,
      (M_hit.card : ℝ) ≤
        max (2 * Real.sqrt (C₁ * (Fintype.card U : ℝ) / ρ))
          ((typesI : ℝ) * (Fintype.card I : ℝ) *
            ((1 + 4 * C₁) * (typesI : ℝ) * (16 * Real.sqrt ((Fintype.card U :
              ℝ) / ρ)) + 1)) ∧
      (Fintype.card U : ℝ) ≤
        max C₁ ((2 * (choicesI : ℝ) * C₁) *
          ((2 : ℝ) ^ typesI * (16 * (choicesI : ℝ) * C₁))) * (Y.card : ℝ) ∧
      ∀ x ∈ Y, ∃ w ∈ W, w a = x ∧ (∀ a' : A_act, a' ≠ a → w a' ∈ M_hit) ∧
        (∀ b : I_out, aux w b ∈ M_hit) := by
  classical
  intro h' l I typesI choicesI
  let eIn : A_act ≃ Fin h' := Fintype.equivFinOfCardEq (Fintype.card_coe A_act)
  let eOut : I_out ≃ Fin l := Fintype.equivFin I_out
  let toFin (w : A_act → U) : Fin h' → U := fun j => w (eIn.symm j)
  let fromFin (w : Fin h' → U) : A_act → U := fun a => w (eIn a)
  have hto_from : Function.LeftInverse fromFin toFin := fun w => by
    funext a; simp [fromFin, toFin]
  have hinj : Function.Injective toFin := hto_from.injective
  let Wfin : Finset (Fin h' → U) := W.image toFin
  let auxFin (w : Fin h' → U) : Fin l → U := fun j => aux (fromFin w) (eOut.symm j)
  have hWcard : Wfin.card = W.card := card_image_of_injective W hinj
  have hdense' : ρ * (Fintype.card U : ℝ) ^ h' ≤ (Wfin.card : ℝ) := by
    rw [hWcard]; exact hW_dense
  have hslice' (j : Fin h') (x : U) :
      ((Wfin.filter fun w => w j = x).card : ℝ) ≤ C₁ * ρ *
        (Fintype.card U : ℝ) ^ (h' - 1) := by
    have heq : (Wfin.filter fun w => w j = x) =
        (W.filter fun w => w (eIn.symm j) = x).image toFin := by
      ext u
      simp only [Wfin, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨w, hwW, rfl⟩, hux⟩
        exact ⟨w, ⟨hwW, hux⟩, rfl⟩
      · rintro ⟨w, ⟨hwW, hwx⟩, rfl⟩
        exact ⟨⟨w, hwW, rfl⟩, hwx⟩
    rw [heq, card_image_of_injective _ hinj]
    exact hW_slice (eIn.symm j) x
  obtain ⟨i, M_hit, Y, hM, hY, hhit⟩ :=
    two_scale_hit (U := U) (h' := h') (l := l) hl Wfin auxFin hρ0 hρ1 hC₁ hdense' hslice'
  have hdropC₁ : Real.sqrt ((Fintype.card U : ℝ) / (C₁ * ρ)) ≤
      Real.sqrt ((Fintype.card U : ℝ) / ρ) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) hρ0]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg (Fintype.card U))
  have hM' : (M_hit.card : ℝ) ≤
      max (2 * Real.sqrt (C₁ * (Fintype.card U : ℝ) / ρ))
        ((typesI : ℝ) * (Fintype.card I : ℝ) *
          ((1 + 4 * C₁) * (typesI : ℝ) * (16 * Real.sqrt ((Fintype.card U :
            ℝ) / ρ)) + 1)) := by
    refine hM.trans (max_le_max_left _ ?_)
    gcongr
  refine ⟨eIn.symm i, M_hit, Y, hM', hY, fun x hx => ?_⟩
  obtain ⟨wf, hwf, hwi, hrest, haux⟩ := hhit x hx
  obtain ⟨w, hwW, rfl⟩ := mem_image.mp hwf
  refine ⟨w, hwW, hwi, fun a' ha' => ?_, fun b => ?_⟩
  · have hne : eIn a' ≠ i := fun h => ha' (by simpa using congrArg eIn.symm h)
    simpa [toFin] using hrest (eIn a') hne
  · have hauxSpec := haux (eOut b)
    simpa [auxFin, hto_from w] using hauxSpec

end

end TripleSums
