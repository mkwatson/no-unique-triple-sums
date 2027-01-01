/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.SinglePoolMatching
public import TripleSums.Equivariance

/-!
We project the points to pairs and bound the number of letters left outside the absorbed set.
(Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section PointPairProjection

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

private lemma exists_stable_ball (A F : Finset H) (r : ℕ) (x : H) (hxA : x ∈ A) :
    ∃ j < A.card,
      let W (k : ℕ) : Finset H := A.filter fun a => a - x ∈ ballOn F (4 * k * r)
      W j = W (j + 1) := by
  let W (k : ℕ) : Finset H := A.filter fun a => a - x ∈ ballOn F (4 * k * r)
  have hmono : ∀ k, W k ⊆ W (k + 1) := fun k a ha => by
    obtain ⟨haA, haB⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haA, ballOn_mono Subset.rfl (by nlinarith) haB⟩
  by_contra hno
  push Not at hno
  have hlt : ∀ k < A.card, (W k).card < (W (k + 1)).card := fun k hk =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, hno k hk⟩)
  have hgrow : ∀ k ≤ A.card, k + 1 ≤ (W k).card := by
    intro k
    induction k with
    | zero =>
      intro _
      have hx0 : x ∈ W 0 := Finset.mem_filter.mpr ⟨hxA, by
        rw [sub_self]; exact zero_mem_ballOn _ _⟩
      exact Finset.card_pos.mpr ⟨x, hx0⟩
    | succ k ih =>
      intro hk
      have hsize' := ih (by omega)
      have hsize := hlt k (by omega)
      omega
  have htop := hgrow A.card le_rfl
  have hle : (W A.card).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

private lemma ofFn_perm_multiset {α : Type*} (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → α) :
    (↑(List.ofFn fun i => b (σ i)) : Multiset α) = ↑(List.ofFn b) := by
  have hfun (f : Fin 3 → α) :
      (↑(List.ofFn f) : Multiset α) = (Finset.univ : Finset (Fin 3)).val.map f := by
    have huniv :
        (Finset.univ : Finset (Fin 3)).val = (↑([(0 : Fin 3), 1, 2] : List (Fin 3))) := by
      decide
    rw [huniv]
    simp [List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [hfun, hfun]
  have hcomp : (fun i => b (σ i)) = b ∘ σ := rfl
  rw [hcomp, ← Multiset.map_map]
  have hmap : (Finset.univ : Finset (Fin 3)).val.map σ = (Finset.univ : Finset (Fin 3)).val := by
    have huniv_eq : (Finset.univ : Finset (Fin 3)).map σ.toEmbedding = Finset.univ := by
      ext i; simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and,
        iff_true]; exact ⟨σ.symm i, σ.apply_symm_apply i⟩
    have hcongr := congrArg Finset.val huniv_eq
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using hcongr
  rw [hmap]

private lemma exists_perm_of_pair_le_triple {α : Type*}
    (rep : Fin 3 → α) {y₁ y₂ : α}
    (hle : (y₁ ::ₘ {y₂} : Multiset α) ≤ (rep 0 ::ₘ rep 1 ::ₘ {rep 2} : Multiset α)) :
    ∃ σ : Equiv.Perm (Fin 3), rep (σ 1) = y₁ ∧ rep (σ 2) = y₂ := by
  classical
  have hmem₁ : y₁ ∈ (rep 0 ::ₘ rep 1 ::ₘ {rep 2} : Multiset α) :=
    Multiset.subset_of_le hle (Multiset.mem_cons_self _ _)
  have hcases : (rep 0 = y₁ ∧ (rep 1 = y₂ ∨ rep 2 = y₂)) ∨
      (rep 1 = y₁ ∧ (rep 0 = y₂ ∨ rep 2 = y₂)) ∨
      (rep 2 = y₁ ∧ (rep 0 = y₂ ∨ rep 1 = y₂)) := by
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem₁
    rcases hmem₁ with hzero | hleft | hright
    · left; refine ⟨hzero.symm, ?_⟩
      rw [← hzero] at hle
      have hle' := (Multiset.cons_le_cons_iff y₁).mp hle
      have hmem₂ := Multiset.subset_of_le hle' (Multiset.mem_singleton_self y₂)
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem₂
      exact hmem₂.imp Eq.symm Eq.symm
    · right; left; refine ⟨hleft.symm, ?_⟩
      rw [← hleft, Multiset.cons_swap] at hle
      have hle' := (Multiset.cons_le_cons_iff y₁).mp hle
      have hmem₂ := Multiset.subset_of_le hle' (Multiset.mem_singleton_self y₂)
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem₂
      exact hmem₂.imp Eq.symm Eq.symm
    · right; right; refine ⟨hright.symm, ?_⟩
      have hswap : (rep 0 ::ₘ rep 1 ::ₘ {rep 2} : Multiset α) =
          y₁ ::ₘ rep 0 ::ₘ {rep 1} := by
        rw [← hright]
        exact Multiset.ext.mpr fun z => by
          simp only [Multiset.count_cons, Multiset.count_singleton]; ring
      rw [hswap] at hle
      have hle' := (Multiset.cons_le_cons_iff y₁).mp hle
      have hmem₂ := Multiset.subset_of_le hle' (Multiset.mem_singleton_self y₂)
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem₂
      exact hmem₂.imp Eq.symm Eq.symm
  rcases hcases with ⟨hzero, hleft | hright⟩ | ⟨hleft, hzero | hright⟩ | ⟨hright,
    hzero | hleft⟩
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2), by
      have : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 2)) 1 = 0 := by decide
      rw [this]; exact hzero, by
      have : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 2)) 2 = 1 := by decide
      rw [this]; exact hleft⟩
  · exact ⟨Equiv.swap 0 1, by
      have : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
      rw [this]; exact hzero, by
      have : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
      rw [this]; exact hright⟩
  · exact ⟨Equiv.swap 0 2, by
      have : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
      rw [this]; exact hleft, by
      have : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
      rw [this]; exact hzero⟩
  · exact ⟨Equiv.refl _, hleft, hright⟩
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by
      have : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 2 := by decide
      rw [this]; exact hright, by
      have : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 2 = 0 := by decide
      rw [this]; exact hzero⟩
  · exact ⟨Equiv.swap 1 2, by
      have : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
      rw [this]; exact hright, by
      have : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
      rw [this]; exact hleft⟩

/-- Given `A ⊆ R + ballOn F r` and `x, y₁, y₂ ∈ A`, absent a closed triple box inside
translates of `ballOn F (4 * A.card * r)`, there exist three names `r₀,
  r₁, r₂ ∈ R` whose sum
lies within `(4 * A.card + 5) * r` of `x + y₁ + y₂` and whose multiset does not contain `{y₁,
y₂}` as a submultiset. -/
theorem proj_point_pair
    {A R F : Finset H} {r : ℕ}
    (hunif : Uniform A 3 2)
    (hcov : A ⊆ R + ballOn F r)
    (hnoBox : ∀ (U : Fin 3 → Finset H) (c : Fin 3 → H),
      (∀ i, (U i).Nonempty) →
      (∀ i, U i ⊆ {c i} + ballOn F (4 * A.card * r)) →
      ¬ ClosedBox U)
    {x y₁ y₂ : H} (hx : x ∈ A) (hy₁ : y₁ ∈ A) (hy₂ : y₂ ∈ A) :
    ∃ r₀ r₁ r₂ : H, r₀ ∈ R ∧ r₁ ∈ R ∧ r₂ ∈ R ∧
      ¬ (y₁ ::ₘ {y₂} : Multiset H) ≤ (r₀ ::ₘ r₁ ::ₘ {r₂} : Multiset H) ∧
      (x + y₁ + y₂) - (r₀ + r₁ + r₂) ∈ ballOn F ((4 * A.card + 5) * r) := by
  classical
  obtain ⟨j, hj, hstab⟩ := exists_stable_ball A F r x hx
  let U₀ : Finset H := A.filter fun a => a - x ∈ ballOn F (4 * j * r)
  let U₁ : Finset H := A.filter fun a => a - y₁ ∈ ballOn F r
  let U₂ : Finset H := A.filter fun a => a - y₂ ∈ ballOn F r
  let U : Fin 3 → Finset H := ![U₀, U₁, U₂]
  let c : Fin 3 → H := ![x, y₁, y₂]
  have hne : ∀ i : Fin 3, (U i).Nonempty := by
    intro i; fin_cases i
    · exact ⟨x,
        Finset.mem_filter.mpr ⟨hx, by rw [sub_self]; exact zero_mem_ballOn _ _⟩⟩
    · exact ⟨y₁,
        Finset.mem_filter.mpr ⟨hy₁, by rw [sub_self]; exact zero_mem_ballOn _ _⟩⟩
    · exact ⟨y₂,
        Finset.mem_filter.mpr ⟨hy₂, by rw [sub_self]; exact zero_mem_ballOn _ _⟩⟩
  have hsub : ∀ i : Fin 3, U i ⊆ {c i} + ballOn F (4 * A.card * r) := by
    intro i a ha
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hx⟩
    fin_cases i
    · have hd := (Finset.mem_filter.mp ha).2
      refine Finset.mem_add.mpr ⟨x, Finset.mem_singleton_self _, a - x,
        ballOn_mono Subset.rfl (by nlinarith) hd, by abel⟩
    · have hd := (Finset.mem_filter.mp ha).2
      refine Finset.mem_add.mpr ⟨y₁, Finset.mem_singleton_self _, a - y₁,
        ballOn_mono Subset.rfl (by nlinarith) hd, by abel⟩
    · have hd := (Finset.mem_filter.mp ha).2
      refine Finset.mem_add.mpr ⟨y₂, Finset.mem_singleton_self _, a - y₂,
        ballOn_mono Subset.rfl (by nlinarith) hd, by abel⟩
  have hnc := hnoBox U c hne hsub
  unfold ClosedBox at hnc
  push Not at hnc
  obtain ⟨a, haU, ha_uniq⟩ := hnc
  have haA : ∀ i : Fin 3, a i ∈ A := fun i => by
    fin_cases i <;> exact (Finset.mem_filter.mp (haU _)).1
  let ma : Multiset H := ↑(List.ofFn a)
  obtain ⟨W, hW_card, hW⟩ := hunif (∑ i, a i) (sum_mem_nsmul_of_mem haA)
  obtain ⟨m₁, hm₁, m₂, hm₂, hne12⟩ := Finset.one_lt_card.mp (show 1 < W.card by omega)
  obtain ⟨m', hm'_mem, hm'_ne⟩ : ∃ m' ∈ W, m' ≠ ma := by
    by_cases hleft : m₁ = ma
    · exact ⟨m₂, hm₂, fun hright => hne12 (hleft.trans hright.symm)⟩
    · exact ⟨m₁, hm₁, hleft⟩
  obtain ⟨hm'_card, hm'_sub, hm'_sum⟩ := hW m' hm'_mem
  obtain ⟨l, hl⟩ := Quot.exists_rep m'
  change (l : Multiset H) = m' at hl
  have hl_len : l.length = 3 := by simpa [← hl] using hm'_card
  let b : Fin 3 → H := fun i => l[i.val]'(hl_len.symm ▸ i.isLt)
  have hofFn_b : List.ofFn b = l := by
    apply List.ext_getElem
    · simp [hl_len]
    · intro i hleft _; rw [List.getElem_ofFn]
  have hbA : ∀ i : Fin 3, b i ∈ A := fun i =>
    hm'_sub (b i) (hl ▸ Multiset.mem_coe.mpr (List.getElem_mem _))
  have hbsum : ∑ i : Fin 3, b i = ∑ i : Fin 3, a i := by
    calc ∑ i : Fin 3, b i = (List.ofFn b).sum := List.sum_ofFn.symm
      _ = l.sum := by rw [hofFn_b]
      _ = m'.sum := by rw [← hl, Multiset.sum_coe]
      _ = ∑ i : Fin 3, a i := hm'_sum
  have hrep_ex : ∀ i : Fin 3, ∃ t ∈ R, b i - t ∈ ballOn F r := fun i => by
    obtain ⟨t, htR, e, he, hbe⟩ := Finset.mem_add.mp (hcov (hbA i))
    exact ⟨t, htR, by rw [← hbe, add_sub_cancel_left]; exact he⟩
  choose rep hrepR hrep_err using hrep_ex
  have hnot_le : ¬ (y₁ ::ₘ {y₂} : Multiset H) ≤
      (rep 0 ::ₘ rep 1 ::ₘ {rep 2} : Multiset H) := by
    intro hle
    obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_of_pair_le_triple rep hle
    let b' : Fin 3 → H := fun i => b (σ i)
    have hb'1 : b' 1 ∈ U₁ := Finset.mem_filter.mpr
      ⟨hbA (σ 1), by rw [← hσ1]; exact hrep_err (σ 1)⟩
    have hb'2 : b' 2 ∈ U₂ := Finset.mem_filter.mpr
      ⟨hbA (σ 2), by rw [← hσ2]; exact hrep_err (σ 2)⟩
    have hb'sum : ∑ i : Fin 3, b' i = ∑ i : Fin 3, a i := by
      rw [Equiv.sum_comp σ b, hbsum]
    have hb'0_diff : b' 0 - a 0 ∈ ballOn F (4 * r) := by
      have ha1 : a 1 - y₁ ∈ ballOn F r := (Finset.mem_filter.mp (haU 1)).2
      have ha2 : a 2 - y₂ ∈ ballOn F r := (Finset.mem_filter.mp (haU 2)).2
      have hb1 : b' 1 - y₁ ∈ ballOn F r := (Finset.mem_filter.mp hb'1).2
      have hb2 : b' 2 - y₂ ∈ ballOn F r := (Finset.mem_filter.mp hb'2).2
      have heq_sum : b' 0 + b' 1 + b' 2 = a 0 + a 1 + a 2 := by
        simpa [Fin.sum_univ_three, add_assoc] using hb'sum
      have hb_eq : (b' 0 + b' 1 + b' 2) - (a 0 + a 1 + a 2) = 0 := sub_eq_zero.mpr heq_sum
      have hd : b' 0 - a 0 = ((a 1 - y₁) - (b' 1 - y₁)) + ((a 2 - y₂) - (b' 2 - y₂)) := by
        rw [← sub_eq_zero, ← hb_eq]; abel
      rw [hd]
      have hsub' := add_mem_ballOn (sub_mem_ballOn ha1 hb1) (sub_mem_ballOn ha2 hb2)
      rwa [show r + r + (r + r) = 4 * r by ring] at hsub'
    have hb'0 : b' 0 ∈ U₀ := by
      have ha0 : a 0 - x ∈ ballOn F (4 * j * r) := (Finset.mem_filter.mp (haU 0)).2
      have hnext : b' 0 - x ∈ ballOn F (4 * (j + 1) * r) := by
        have hsum := add_mem_ballOn hb'0_diff ha0
        rw [show b' 0 - a 0 + (a 0 - x) = b' 0 - x by abel,
          show 4 * r + 4 * j * r = 4 * (j + 1) * r by ring] at hsum
        exact hsum
      have hmem_succ : b' 0 ∈ A.filter fun a => a - x ∈ ballOn F (4 * (j + 1) * r) :=
        Finset.mem_filter.mpr ⟨hbA (σ 0), hnext⟩
      dsimp only at hstab
      change b' 0 ∈ A.filter fun a => a - x ∈ ballOn F (4 * j * r)
      rw [hstab]
      exact hmem_succ
    have hb'U : ∀ i : Fin 3, b' i ∈ U i := fun i => by
      fin_cases i
      · exact hb'0
      · exact hb'1
      · exact hb'2
    have hb'_ne : b' ≠ a := by
      intro hba
      apply hm'_ne
      rw [← hl, ← hofFn_b, ← ofFn_perm_multiset σ b, show (fun i => b (σ i)) =
        b' from rfl, hba]
    exact ha_uniq b' hb'U hb'_ne hb'sum
  refine ⟨rep 0, rep 1, rep 2, hrepR 0, hrepR 1, hrepR 2, hnot_le, ?_⟩
  have hsum : b 0 + b 1 + b 2 = a 0 + a 1 + a 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using hbsum
  have ha_eq : (a 0 + a 1 + a 2) - (b 0 + b 1 + b 2) = 0 := sub_eq_zero.mpr hsum.symm
  have hdiff_eq : (x + y₁ + y₂) - (rep 0 + rep 1 + rep 2) =
      (-(a 0 - x)) + (-(a 1 - y₁)) + (-(a 2 - y₂)) +
      (b 0 - rep 0) + (b 1 - rep 1) + (b 2 - rep 2) := by
    rw [← sub_eq_zero, ← ha_eq]; abel
  rw [hdiff_eq]
  have he0 : -(a 0 - x) ∈ ballOn F (4 * A.card * r) :=
    ballOn_mono Subset.rfl (by nlinarith)
      (neg_mem_ballOn (Finset.mem_filter.mp (haU 0)).2)
  have he1 : -(a 1 - y₁) ∈ ballOn F r := neg_mem_ballOn (Finset.mem_filter.mp (haU 1)).2
  have he2 : -(a 2 - y₂) ∈ ballOn F r := neg_mem_ballOn (Finset.mem_filter.mp (haU 2)).2
  have hleft := add_mem_ballOn he0 he1
  have hright := add_mem_ballOn hleft he2
  have hadd'' := add_mem_ballOn hright (hrep_err 0)
  have hadd' := add_mem_ballOn hadd'' (hrep_err 1)
  have hadd := add_mem_ballOn hadd' (hrep_err 2)
  rwa [show 4 * A.card * r + r + r + r + r + r = (4 * A.card + 5) * r by ring] at hadd

end PointPairProjection

section

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

/-- Exhaustive combinatorial case split for a missed `y₂` in single-letter
absorption: either `L₁` has zero singles (`m_s = 0, r_L ≤ 4`), or `L₂` consists of two
`V`-letters (`k_s - m_s = 0, 6 - k_s - r_L = 2`), or `L₁` has one single and size at most `2`.
-/
lemma absorb_miss_split (k_s r_L m_s : ℕ)
    (hks : k_s ≤ 3) (hrL_le : r_L + 2 ≤ 6 - k_s)
    (hms_le_ks : m_s ≤ k_s) (hms_le_rL : m_s ≤ r_L)
    (hV_count : r_L - m_s ≤ 2 * (3 - k_s)) :
    (m_s = 0 ∧ r_L ≤ 4) ∨
    (k_s - m_s = 0 ∧ 6 - k_s - r_L = 2) ∨
    (m_s = 1 ∧ r_L ≤ 2) := by
  omega

/-- Any multiset `w` of size at most `2` whose elements lie in `V` (with `0 ∈ V`) sums into `V
+ V`. -/
lemma multiset_sum_mem_add_of_card_le_two {V : Finset H} (hV_mem : 0 ∈ V)
    {w : Multiset H} (hw_card : w.card ≤ 2) (hw_sub : ∀ a ∈ w, a ∈ V) :
    w.sum ∈ V + V := by
  have hcases : w.card = 0 ∨ w.card = 1 ∨ w.card = 2 := by omega
  rcases hcases with h0c | h1c | h2c
  · rw [Multiset.card_eq_zero.mp h0c, Multiset.sum_zero]
    exact Finset.mem_add.mpr ⟨0, hV_mem, 0, hV_mem, by simp⟩
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h1c
    rw [Multiset.sum_singleton]
    exact Finset.mem_add.mpr ⟨0, hV_mem, a, hw_sub a (Multiset.mem_singleton_self a), by simp⟩
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h2c
    rw [Multiset.sum_pair]
    exact Finset.mem_add.mpr ⟨a, hw_sub a (by simp), b, hw_sub b (by simp), rfl⟩

private lemma expand_name {V S : Finset H} {t : H} (ht : t ∈ (V + V) ∪ S) :
    ∃ (LV LS : Multiset H),
      (∀ a ∈ LV, a ∈ V) ∧ (∀ a ∈ LS, a ∈ S) ∧
      ((LV.card = 2 ∧ LS = 0) ∨ (LV = 0 ∧ LS = {t} ∧ t ∉ V + V)) ∧
      LV.sum + LS.sum = t := by
  by_cases hVV : t ∈ V + V
  · obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Finset.mem_add.mp hVV
    refine ⟨{v₁, v₂}, 0, ?_, by simp, Or.inl ⟨by simp, rfl⟩, by simp⟩
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha'
    · exact hv₁
    · rwa [Multiset.mem_singleton.mp ha']
  · have htS : t ∈ S := (Finset.mem_union.mp ht).resolve_left hVV
    refine ⟨0, {t}, by simp, fun a ha => by rwa [Multiset.mem_singleton.mp ha],
      Or.inr ⟨rfl, rfl, hVV⟩, by simp⟩

/-- Extracted single-point absorption contradiction for one `(x, y₁, y₂)` triple in `Z`. -/
private lemma unabsorbed_mem_exceptional
    {V S S' Q Q₁ Q₂ Bad1 Bad2 : Finset H} {r₁ r'₁ r'₂ : ℕ}
    (h0V : 0 ∈ V) (hQQ₁ : Q ⊆ Q₁) (hQ₁Q₂ : Q₁ ⊆ Q₂)
    (hr1 : r₁ ≤ r'₁) (hr'₂_eq : 2 * r'₁ + 5 + 1 ≤ r'₂)
    (hiso : ∀ x ∈ S', ∀ y ∈ S, x - y ∈ ballOn Q₂ (10 * r'₂) → x = y)
    {x y₁ y₂ : H}
    (hxZ : x ∈ S' \ (V + V + ballOn Q₂ (10 * r'₂)))
    (hy₁Z : y₁ ∈ S' \ (V + V + ballOn Q₂ (10 * r'₂)))
    (hy₂Z : y₂ ∈ S' \ (V + V + ballOn Q₂ (10 * r'₂)))
    (hy₁_noBad2 : ¬ ∃ a ∈ Bad2, y₁ - a ∈ ballOn Q₂ r'₂)
    (hproj_pt : ∃ r₀ r₁' r₂' : H, r₀ ∈ (V + V) ∪ S ∧ r₁' ∈ (V + V) ∪ S ∧
      r₂' ∈ (V + V) ∪ S ∧
      ¬ (y₁ ::ₘ {y₂} : Multiset H) ≤ (r₀ ::ₘ r₁' ::ₘ {r₂'} : Multiset H) ∧
      (x + y₁ + y₂) - (r₀ + r₁' + r₂') ∈ ballOn Q r₁)
    (hCall1 : ∀ s : Multiset H, s.card ≤ 6 → (∀ a ∈ s, a ∈ V ∪ S) →
      (x + y₁) + y₂ - s.sum ∈ ballOn Q r₁ →
      (∃ a ∈ Bad1, y₂ - a ∈ ballOn Q₁ r'₁) ∨
      (∃ a ∈ s, y₂ - a ∈ ballOn Q₁ r'₁) ∨
      (∃ w ≤ s, w.card + 2 ≤ s.card ∧ (x + y₁) - w.sum ∈ ballOn Q₁ r'₁))
    (hCall2 : ∀ s : Multiset H, s.card ≤ 5 → (∀ a ∈ s, a ∈ V ∪ S) →
      x + y₁ - s.sum ∈ ballOn Q₁ r'₁ →
      (∃ a ∈ Bad2, y₁ - a ∈ ballOn Q₂ r'₂) ∨
      (∃ a ∈ s, y₁ - a ∈ ballOn Q₂ r'₂) ∨
      (∃ w ≤ s, w.card + 2 ≤ s.card ∧ x - w.sum ∈ ballOn Q₂ r'₂)) :
    ∃ a ∈ Bad1, y₂ - a ∈ ballOn Q₁ r'₁ := by
  by_contra hy₂_noBad1
  let Z := S' \ (V + V + ballOn Q₂ (10 * r'₂))
  have hxS' : x ∈ S' := (Finset.mem_sdiff.mp hxZ).1
  have hy₁S' : y₁ ∈ S' := (Finset.mem_sdiff.mp hy₁Z).1
  have hy₂S' : y₂ ∈ S' := (Finset.mem_sdiff.mp hy₂Z).1
  have hcontraZ : ∀ z ∈ Z, ∀ k ≤ 10 * r'₂, z ∈ V + V + ballOn Q₂ k → False :=
    fun z hz k hk hmem => (Finset.mem_sdiff.mp hz).2
      (Finset.add_subset_add Subset.rfl (ballOn_mono Subset.rfl hk) hmem)
  have hcontraV1 : ∀ z ∈ Z, ∀ v ∈ V, z - v ∈ ballOn Q₂ r'₂ → False :=
      fun z hz v hv hd =>
    hcontraZ z hz r'₂ (by omega) (Finset.mem_add.mpr
      ⟨0 + v, Finset.add_mem_add h0V hv, z - v, hd, by abel⟩)
  have hcontraZero : ∀ z ∈ Z, z ∈ ballOn Q₂ r'₂ → False := fun z hz hd =>
    hcontraV1 z hz 0 h0V (by simpa using hd)
  obtain ⟨r₀, r₁', r₂', hr₀, hr₁', hr₂', hnot_le, hsum_err⟩ := hproj_pt
  obtain ⟨LV₀, LS₀, hLV₀, hLS₀, htag₀, hsum₀⟩ := expand_name hr₀
  obtain ⟨LV₁, LS₁, hLV₁, hLS₁, htag₁, hsum₁⟩ := expand_name hr₁'
  obtain ⟨LV₂, LS₂, hLV₂, hLS₂, htag₂, hsum₂⟩ := expand_name hr₂'
  let LV := LV₀ + LV₁ + LV₂
  let LS := LS₀ + LS₁ + LS₂
  let σ := LV + LS
  have hLV_sub : ∀ a ∈ LV, a ∈ V := fun a ha => by
    simp only [LV, Multiset.mem_add] at ha
    rcases ha with (h | h) | h
    · exact hLV₀ a h
    · exact hLV₁ a h
    · exact hLV₂ a h
  have hLS_sub : ∀ a ∈ LS, a ∈ S := fun a ha => by
    simp only [LS, Multiset.mem_add] at ha
    rcases ha with (h | h) | h
    · exact hLS₀ a h
    · exact hLS₁ a h
    · exact hLS₂ a h
  have hLS_notVV : ∀ a ∈ LS, a ∉ V + V := fun a haS => by
    simp only [LS, Multiset.mem_add] at haS
    have hnot_tag : ∀ (L₁' L₂' : Multiset H) (t : H),
        ((L₁'.card = 2 ∧ L₂' = 0) ∨ (L₁' = 0 ∧ L₂' = {t} ∧ t ∉ V + V)) →
        a ∈ L₂' → a ∉ V + V := by
      rintro _ _ t (⟨_, rfl⟩ | ⟨_, rfl, hnt⟩) ha
      · simp at ha
      · rwa [Multiset.mem_singleton.mp ha]
    rcases haS with (h | h) | h
    · exact hnot_tag LV₀ LS₀ r₀ htag₀ h
    · exact hnot_tag LV₁ LS₁ r₁' htag₁ h
    · exact hnot_tag LV₂ LS₂ r₂' htag₂ h
  have hσ_sub : ∀ a ∈ σ, a ∈ V ∪ S := fun a ha => by
    rcases Multiset.mem_add.mp ha with h | h
    · exact Finset.mem_union_left _ (hLV_sub a h)
    · exact Finset.mem_union_right _ (hLS_sub a h)
  have htag_cnt : ∀ (L₁ L₂ : Multiset H) (t : H),
      ((L₁.card = 2 ∧ L₂ = 0) ∨ (L₁ = 0 ∧ L₂ = {t} ∧ t ∉ V + V)) →
      L₂.card ≤ 1 ∧ L₁.card = 2 * (1 - L₂.card) ∧ L₂ ≤ {t} := by
    rintro L₁ L₂ t (⟨heq_left, rfl⟩ | ⟨rfl, rfl, _⟩) <;> simp_all
  obtain ⟨hk₀, hV₀, hle₀⟩ := htag_cnt LV₀ LS₀ r₀ htag₀
  obtain ⟨hk₁, hV₁, hle₁⟩ := htag_cnt LV₁ LS₁ r₁' htag₁
  obtain ⟨hk₂, hV₂, hle₂⟩ := htag_cnt LV₂ LS₂ r₂' htag₂
  let k_s := LS.card
  have hks_le : k_s ≤ 3 := by dsimp only [k_s, LS]; simp only [Multiset.card_add]; omega
  have hLV_card : LV.card = 2 * (3 - k_s) := by
    dsimp only [k_s, LV, LS]; simp only [Multiset.card_add]; omega
  have hσ_card : σ.card = 6 - k_s := by dsimp only [σ]; rw [Multiset.card_add, hLV_card]; omega
  have hLS_not_y : ¬ (y₁ ::ₘ {y₂} : Multiset H) ≤ LS := fun hle => by
    apply hnot_le
    have htot : LS ≤ r₀ ::ₘ r₁' ::ₘ {r₂'} := by
      dsimp only [LS]
      calc LS₀ + LS₁ + LS₂ ≤ {r₀} + {r₁'} + {r₂'} :=
            add_le_add (add_le_add hle₀ hle₁) hle₂
        _ = r₀ ::ₘ r₁' ::ₘ {r₂'} := Multiset.ext.mpr fun z => by
            simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]; ring
    exact hle.trans htot
  have hσ_sum : σ.sum = r₀ + r₁' + r₂' := by
    dsimp only [σ, LV, LS]; simp only [Multiset.sum_add]
    rw [← hsum₀, ← hsum₁, ← hsum₂]; abel
  have hcall1_err : (x + y₁) + y₂ - σ.sum ∈ ballOn Q r₁ := by
      rw [hσ_sum]; exact hsum_err
  have excludeMatch (a : H) (haσ : a ∈ σ) (hay' : y₂ - a ∈ ballOn Q₁ r'₁) : False := by
    rcases Multiset.mem_add.mp haσ with haV | haS
    · exact hcontraV1 y₂ hy₂Z a (hLV_sub a haV) (ballOn_mono hQ₁Q₂ (by omega) hay')
    · have ha_eq : a = y₂ := (hiso y₂ hy₂S' a (hLS_sub a haS)
        (ballOn_mono hQ₁Q₂ (by omega) hay')).symm
      subst a
      have hks_pos : 1 ≤ k_s := Multiset.card_pos_iff_exists_mem.mpr ⟨y₂, haS⟩
      let LS' := LS.erase y₂
      have hy₁_not_LS' : y₁ ∉ LS' := fun hmem => by
        apply hLS_not_y
        have hy₁_eq' : (y₁ ::ₘ {y₂} : Multiset H) = y₂ ::ₘ {y₁} :=
            (Multiset.cons_swap y₂ y₁ 0).symm
        rw [hy₁_eq']
        have hsingleton_le_third := Multiset.cons_le_cons y₂ (Multiset.singleton_le.mpr hmem)
        rwa [Multiset.cons_erase haS] at hsingleton_le_third
      let σ' := LV + LS'
      have hσ'_card : σ'.card = σ.card - 1 := by
        have hcardσ_eq' : σ'.card = LV.card + LS'.card := Multiset.card_add LV LS'
        have hcardσ_eq : σ.card = LV.card + LS.card := Multiset.card_add LV LS
        have hcardLS_eq : LS'.card = LS.card - 1 := Multiset.card_erase_of_mem haS
        have hpos : 1 ≤ LS.card := Multiset.card_pos_iff_exists_mem.mpr ⟨y₂, haS⟩
        omega
      have hσ'_sum : σ'.sum + y₂ = σ.sum := by
        have hσ_eq : σ'.sum = LV.sum + LS'.sum := Multiset.sum_add LV LS'
        have hσ_eq' : σ.sum = LV.sum + LS.sum := Multiset.sum_add LV LS
        have hy₂_eq : y₂ + LS'.sum = LS.sum := by
          rw [← Multiset.sum_cons, show y₂ ::ₘ LS' = LS from Multiset.cons_erase haS]
        rw [hσ_eq, hσ_eq', add_assoc, add_comm LS'.sum y₂, hy₂_eq]
      have hcall2_err : x + y₁ - σ'.sum ∈ ballOn Q₁ r'₁ := by
        have heq : x + y₁ - σ'.sum = (x + y₁ + y₂ - σ.sum) := by rw [← hσ'_sum]; abel
        rw [heq]; exact ballOn_mono hQQ₁ hr1 hcall1_err
      have hσ'_sub : ∀ b ∈ σ', b ∈ V ∪ S := fun b hb => by
        rcases Multiset.mem_add.mp hb with h | h
        · exact Finset.mem_union_left _ (hLV_sub b h)
        · exact Finset.mem_union_right _ (hLS_sub b (Multiset.mem_of_mem_erase h))
      rcases hCall2 σ' (by omega) hσ'_sub hcall2_err with
        hbad2 | ⟨b, hbσ', hby'⟩ | ⟨w, hwσ', hwcard, hwerr'⟩
      · exact hy₁_noBad2 hbad2
      · rcases Multiset.mem_add.mp hbσ' with hbV | hbS'
        · exact hcontraV1 y₁ hy₁Z b (hLV_sub b hbV) hby'
        · have hbeq : b = y₁ := (hiso y₁ hy₁S' b (hLS_sub b (Multiset.mem_of_mem_erase hbS'))
            (ballOn_mono Subset.rfl (by omega) hby')).symm
          exact hy₁_not_LS' (hbeq ▸ hbS')
      · by_cases hwV : ∀ b ∈ w, b ∈ V
        · exact hcontraZ x hxZ r'₂ (by omega) (Finset.mem_add.mpr
            ⟨w.sum, multiset_sum_mem_add_of_card_le_two h0V (by omega) hwV,
              x - w.sum, hwerr', by abel⟩)
        · push Not at hwV
          obtain ⟨s₀, hs₀w, hs₀nV⟩ := hwV
          have hs₀LS' : s₀ ∈ LS' :=
            (Multiset.mem_add.mp (Multiset.subset_of_le hwσ' hs₀w)).resolve_left
              fun h => hs₀nV (hLV_sub s₀ h)
          have hLS'_pos : 1 ≤ LS'.card :=
              Multiset.card_pos_iff_exists_mem.mpr ⟨s₀, hs₀LS'⟩
          have hLS'_card : LS'.card = k_s - 1 := by
            dsimp only [LS', k_s]; exact Multiset.card_erase_of_mem haS
          have hks_ge2 : 2 ≤ k_s := by omega
          have hw_pos : 1 ≤ w.card := Multiset.card_pos_iff_exists_mem.mpr ⟨s₀, hs₀w⟩
          have hw1 : w.card = 1 := by omega
          have hw_eq : w = {s₀} := by
            obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp hw1
            rw [hb] at hs₀w; rw [hb, Multiset.mem_singleton.mp hs₀w]
          rw [hw_eq, Multiset.sum_singleton] at hwerr'
          have hx_eq : x = s₀ :=
              hiso x hxS' s₀ (hLS_sub s₀ (Multiset.mem_of_mem_erase hs₀LS'))
            (ballOn_mono Subset.rfl (by omega) hwerr')
          have hks2 : k_s = 2 := by omega
          have hLS'_eq : LS' = {s₀} := by
            have hc1 : LS'.card = 1 := by omega
            obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp hc1
            rw [hb] at hs₀LS'; rw [hb, Multiset.mem_singleton.mp hs₀LS']
          have hLV2 : LV.card = 2 := by omega
          have hy₁_err : y₁ - LV.sum ∈ ballOn Q₁ r'₁ := by
            have heq : y₁ - LV.sum = x + y₁ - σ'.sum := by
              have hσ'_sum2 : σ'.sum = LV.sum + s₀ := by
                dsimp only [σ']
                rw [hLS'_eq, Multiset.sum_add, Multiset.sum_singleton]
              rw [hσ'_sum2, hx_eq]; abel
            rw [heq]; exact hcall2_err
          exact hcontraZ y₁ hy₁Z r'₂ (by omega) (Finset.mem_add.mpr
            ⟨LV.sum, multiset_sum_mem_add_of_card_le_two h0V (by omega) hLV_sub,
              y₁ - LV.sum, ballOn_mono hQ₁Q₂ (by omega) hy₁_err, by abel⟩)
  have excludeMiss (L₁ : Multiset H) (hL₁σ : L₁ ≤ σ)
      (hL₁card : L₁.card + 2 ≤ σ.card) (hL₁err' : (x + y₁) - L₁.sum ∈
        ballOn Q₁ r'₁) : False := by
    let L₁V' := L₁.filter (· ∈ V)
    let L₁S' := L₁.filter (· ∉ V)
    have hL₁_split : L₁ = L₁V' + L₁S' := (Multiset.filter_add_not (· ∈ V) L₁).symm
    have hL₁V'_le : L₁V' ≤ LV := by
      rw [Multiset.le_iff_count]; intro a
      by_cases haV : a ∈ V
      · have heq_left := Multiset.le_iff_count.mp hL₁σ a
        have hLS_eq' : LS.count a = 0 := Multiset.count_eq_zero.mpr fun haS =>
          hLS_notVV a haS (Finset.mem_add.mpr ⟨0, h0V, a, haV, by simp⟩)
        simp only [L₁V', Multiset.count_filter, haV, ↓reduceIte]
        simpa [σ, Multiset.count_add, hLS_eq'] using heq_left
      · simp only [L₁V', Multiset.count_filter, haV, ↓reduceIte]; exact Nat.zero_le _
    have hL₁S'_le : L₁S' ≤ LS := by
      rw [Multiset.le_iff_count]; intro a
      by_cases haV : a ∈ V
      · simp only [L₁S', Multiset.count_filter, haV, not_true_eq_false, ↓reduceIte]
        exact Nat.zero_le _
      · have heq_left := Multiset.le_iff_count.mp hL₁σ a
        have hLV_eq : LV.count a = 0 := Multiset.count_eq_zero.mpr fun ha => haV (hLV_sub a ha)
        simp only [L₁S', Multiset.count_filter, haV, not_false_eq_true, ↓reduceIte]
        simpa [σ, Multiset.count_add, hLV_eq] using heq_left
    have hL₁card_add : L₁V'.card + L₁S'.card = L₁.card := by
      rw [← Multiset.card_add, ← hL₁_split]
    have hm_le_ks : L₁S'.card ≤ k_s := Multiset.card_le_card hL₁S'_le
    have hV_le : L₁V'.card ≤ 2 * (3 - k_s) := by
      rw [← hLV_card]; exact Multiset.card_le_card hL₁V'_le
    rcases absorb_miss_split k_s L₁.card L₁S'.card hks_le (by omega)
        hm_le_ks (by omega) (by omega) with
      ⟨hm0, hrL4⟩ | ⟨hks_m, hL2_card⟩ | ⟨hm1, hrL2⟩
    · have hL₁V_all : ∀ a ∈ L₁, a ∈ V := fun a ha => by
        rw [hL₁_split] at ha
        rcases Multiset.mem_add.mp ha with h | h
        · exact (Multiset.mem_filter.mp h).2
        · rw [Multiset.card_eq_zero.mp hm0] at h; simp at h
      rcases hCall2 L₁ (by omega) (fun a ha => Finset.mem_union_left _ (hL₁V_all a ha))
          hL₁err' with hbad2 | ⟨b, hbL₁, hby⟩ | ⟨w, hwL₁, hwcard, hwerr⟩
      · exact hy₁_noBad2 hbad2
      · exact hcontraV1 y₁ hy₁Z b (hL₁V_all b hbL₁) hby
      · exact hcontraZ x hxZ r'₂ (by omega) (Finset.mem_add.mpr
          ⟨w.sum, multiset_sum_mem_add_of_card_le_two h0V (by omega)
            (fun a ha => hL₁V_all a (Multiset.subset_of_le hwL₁ ha)),
            x - w.sum, hwerr, by abel⟩)
    · let L₂ := σ - L₁
      have hLS_eq : L₁S' = LS := Multiset.eq_of_le_of_card_le hL₁S'_le (by omega)
      have hL₂_le_LV : L₂ ≤ LV := by
        rw [Multiset.le_iff_count]; intro a
        have heq : L₂ = LV + LS - (L₁V' + LS) := by
            dsimp only [L₂, σ]; rw [hL₁_split, hLS_eq]
        simp only [heq, Multiset.count_sub, Multiset.count_add]
        omega
      have hL₂_sub : ∀ a ∈ L₂, a ∈ V :=
          fun a ha => hLV_sub a (Multiset.subset_of_le hL₂_le_LV ha)
      have hL₂_c : L₂.card = 2 := by rw [Multiset.card_sub hL₁σ]; omega
      have hL₂_sum : L₁.sum + L₂.sum = σ.sum := by
        rw [← Multiset.sum_add, add_tsub_cancel_of_le hL₁σ]
      have hy₂_err : y₂ - L₂.sum ∈ ballOn Q₁ (2 * r'₁) := by
        have heq : y₂ - L₂.sum = (x + y₁ + y₂ - σ.sum) - (x + y₁ - L₁.sum) := by
          rw [← hL₂_sum]; abel
        rw [heq, two_mul]
        exact sub_mem_ballOn (ballOn_mono hQQ₁ hr1 hcall1_err) hL₁err'
      exact hcontraZ y₂ hy₂Z (2 * r'₁) (by omega) (Finset.mem_add.mpr
        ⟨L₂.sum, multiset_sum_mem_add_of_card_le_two h0V (by omega) hL₂_sub,
          y₂ - L₂.sum, ballOn_mono hQ₁Q₂ le_rfl hy₂_err, by abel⟩)
    · obtain ⟨s₀, hs₀_eq⟩ := Multiset.card_eq_one.mp hm1
      have hs₀S : s₀ ∈ S := hLS_sub s₀
        (Multiset.subset_of_le hL₁S'_le (hs₀_eq ▸ Multiset.mem_singleton_self s₀))
      have hL₁_sub : ∀ a ∈ L₁, a ∈ V ∪ S :=
          fun a ha => hσ_sub a (Multiset.subset_of_le hL₁σ ha)
      rcases hCall2 L₁ (by omega) hL₁_sub hL₁err' with
        hbad2 | ⟨b, hbL₁, hby'⟩ | ⟨w, hwL₁, hwcard, hwerr⟩
      · exact hy₁_noBad2 hbad2
      · rw [hL₁_split] at hbL₁
        rcases Multiset.mem_add.mp hbL₁ with hbV | hbS
        · exact hcontraV1 y₁ hy₁Z b (Multiset.mem_filter.mp hbV).2 hby'
        · rw [hs₀_eq, Multiset.mem_singleton] at hbS
          subst b
          have hy₁_eq : y₁ = s₀ :=
              hiso y₁ hy₁S' s₀ hs₀S (ballOn_mono Subset.rfl (by omega) hby')
          have hx_err : x - L₁V'.sum ∈ ballOn Q₁ r'₁ := by
            have heq : x - L₁V'.sum = x + y₁ - L₁.sum := by
              rw [hL₁_split, hs₀_eq, Multiset.sum_add, Multiset.sum_singleton, hy₁_eq]; abel
            rw [heq]; exact hL₁err'
          exact hcontraZ x hxZ r'₂ (by omega) (Finset.mem_add.mpr
            ⟨L₁V'.sum, multiset_sum_mem_add_of_card_le_two h0V (by omega)
              (fun a ha => (Multiset.mem_filter.mp ha).2),
              x - L₁V'.sum, ballOn_mono hQ₁Q₂ (by omega) hx_err, by abel⟩)
      · have hw0 : w = 0 := Multiset.card_eq_zero.mp (by omega)
        rw [hw0, Multiset.sum_zero, sub_zero] at hwerr
        exact hcontraZero x hxZ hwerr
  rcases hCall1 σ (by omega) hσ_sub hcall1_err with
    hbad1 | ⟨a, haσ, hay'⟩ | ⟨L₁, hL₁σ, hL₁card, hL₁err'⟩
  · exact hy₂_noBad1 hbad1
  · exact (excludeMatch a haσ hay').elim
  · exact (excludeMiss L₁ hL₁σ hL₁card hL₁err').elim

/-- Core single-letter absorption round: given `S' ⊆ S` isolated at `B_{10 r'₂}(Q₂)` and
two-stage `MatchesOn` on `V ∪ S`, the unabsorbed set `Z = S' \ (V + V + B_{10 r'₂}(Q₂))` has
size at most `7 * (2 * m₁ + 1) ^ 6 + 6 * (2 * m₂ + 1) ^ 5 + 1`. -/
theorem unabsorbed_card_le_of_matches
    {V S S' Q Q₁ Q₂ : Finset H} {r₁ r'₁ r'₂ m₁ m₂ : ℕ}
    (h0V : 0 ∈ V) (hS'S : S' ⊆ S) (hQQ₁ : Q ⊆ Q₁) (hQ₁Q₂ : Q₁ ⊆ Q₂)
    (hr1 : r₁ ≤
      r'₁) (hr'₁_eq : 2 * r₁ + 6 + 1 ≤ r'₁) (hr'₂_eq : 2 * r'₁ + 5 + 1 ≤ r'₂)
    (hiso : ∀ x ∈ S', ∀ y ∈ S, x - y ∈ ballOn Q₂ (10 * r'₂) → x = y)
    (hproj : ∀ x ∈ S', ∀ y₁ ∈ S', ∀ y₂ ∈ S',
      ∃ r₀ r₁' r₂' : H, r₀ ∈ (V + V) ∪ S ∧ r₁' ∈ (V + V) ∪ S ∧
        r₂' ∈ (V + V) ∪ S ∧
        ¬ (y₁ ::ₘ {y₂} : Multiset H) ≤ (r₀ ::ₘ r₁' ::ₘ {r₂'} : Multiset H) ∧
        (x + y₁ + y₂) - (r₀ + r₁' + r₂') ∈ ballOn Q r₁)
    (hM1 : ∀ x ∈ S', ∀ y₁ ∈ S', ∀ n ≤ 6,
      MatchesOn (V ∪ S) Q Q₁ 6 r₁ m₁ n (x + y₁))
    (hM2 : ∀ x ∈ S', ∀ n ≤ 5,
      MatchesOn (V ∪ S) Q₁ Q₂ 5 r'₁ m₂ n x) :
    (S' \ (V + V + ballOn Q₂ (10 * r'₂))).card ≤
      7 * (2 * m₁ + 1) ^ 6 + 6 * (2 * m₂ + 1) ^ 5 + 1 := by
  classical
  let Z := S' \ (V + V + ballOn Q₂ (10 * r'₂))
  by_cases hZ0 : Z = ∅
  · change Z.card ≤ _; rw [hZ0]; simp
  obtain ⟨x, hxZ⟩ := Finset.nonempty_iff_ne_empty.mpr hZ0
  have hxS' : x ∈ S' := (Finset.mem_sdiff.mp hxZ).1
  have hsep_r'₂ : ∀ a ∈ Z, ∀ b ∈ Z, a - b ∈ ballOn Q₂ (2 * r'₂) → a = b :=
      fun a ha b hb h =>
    hiso a (Finset.mem_sdiff.mp ha).1 b (hS'S (Finset.mem_sdiff.mp hb).1)
      (ballOn_mono Subset.rfl (by omega) h)
  have hsep_r'₁ : ∀ a ∈ Z, ∀ b ∈ Z, a - b ∈ ballOn Q₁ (2 * r'₁) → a = b :=
      fun a ha b hb h =>
    hiso a (Finset.mem_sdiff.mp ha).1 b (hS'S (Finset.mem_sdiff.mp hb).1)
      (ballOn_mono hQ₁Q₂ (by omega) h)
  have hM2x : ∀ n : Fin 6, ∃ X : Finset H, X.card ≤ (2 * m₂ + 1) ^ n.val ∧
      ∀ y ∈ V ∪ S, ∀ s : Multiset H, s.card = n.val → (∀ a ∈ s, a ∈ V ∪ S) →
        x + y - s.sum ∈ ballOn Q₁ r'₁ →
        (∃ a ∈ X, y - a ∈ ballOn Q₂ (2 * r'₁ + 5 + 1)) ∨
        (∃ a ∈ s, y - a ∈ ballOn Q₂ (2 * r'₁ + 5 + 1)) ∨
        (∃ w ≤ s, w.card + 2 ≤ n.val ∧ x - w.sum ∈ ballOn Q₂ (2 * r'₁ + 5 + 1)) :=
    fun n => hM2 x hxS' n.val (by omega)
  choose X2 hX2card hX2use using hM2x
  let Bad2 : Finset H := Finset.univ.biUnion X2
  have hBad2_card : Bad2.card ≤ 6 * (2 * m₂ + 1) ^ 5 := by
    calc Bad2.card ≤ ∑ n : Fin 6, (X2 n).card := Finset.card_biUnion_le
      _ ≤ ∑ _n : Fin 6, (2 * m₂ + 1) ^ 5 := Finset.sum_le_sum fun n _ =>
          (hX2card n).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ = 6 * (2 * m₂ + 1) ^ 5 := by simp
  by_cases hZg1 : ∀ y ∈ Z, ∃ a ∈ Bad2, y - a ∈ ballOn Q₂ r'₂
  · have hcov : Z ⊆ Z.filter fun y => ∃ a ∈ Bad2, y - a ∈ ballOn Q₂ r'₂ :=
      fun y hy => Finset.mem_filter.mpr ⟨hy, hZg1 y hy⟩
    have hle : Z.card ≤ Bad2.card :=
      (Finset.card_le_card hcov).trans (card_near_exceptional_le hsep_r'₂)
    change Z.card ≤ _
    omega
  obtain ⟨y₁, hy⟩ := not_forall.mp hZg1
  obtain ⟨hy₁Z, hy₁_noBad2⟩ := not_imp.mp hy
  have hy₁S' : y₁ ∈ S' := (Finset.mem_sdiff.mp hy₁Z).1
  have hM1xy : ∀ n : Fin 7, ∃ X : Finset H, X.card ≤ (2 * m₁ + 1) ^ n.val ∧
      ∀ y ∈ V ∪ S, ∀ s : Multiset H, s.card = n.val → (∀ a ∈ s, a ∈ V ∪ S) →
        (x + y₁) + y - s.sum ∈ ballOn Q r₁ →
        (∃ a ∈ X, y - a ∈ ballOn Q₁ (2 * r₁ + 6 + 1)) ∨
        (∃ a ∈ s, y - a ∈ ballOn Q₁ (2 * r₁ + 6 + 1)) ∨
        (∃ w ≤ s, w.card + 2 ≤ n.val ∧
          (x + y₁) - w.sum ∈ ballOn Q₁ (2 * r₁ + 6 + 1)) :=
    fun n => hM1 x hxS' y₁ hy₁S' n.val (by omega)
  choose X1 hX1card hX1use using hM1xy
  let Bad1 : Finset H := Finset.univ.biUnion X1
  have hBad1_card : Bad1.card ≤ 7 * (2 * m₁ + 1) ^ 6 := by
    calc Bad1.card ≤ ∑ n : Fin 7, (X1 n).card := Finset.card_biUnion_le
      _ ≤ ∑ _n : Fin 7, (2 * m₁ + 1) ^ 6 := Finset.sum_le_sum fun n _ =>
          (hX1card n).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ = 7 * (2 * m₁ + 1) ^ 6 := by simp
  have hall_bad1 : Z ⊆ Z.filter fun y₂ => ∃ a ∈ Bad1, y₂ - a ∈ ballOn Q₁ r'₁ :=
      by
    intro y₂ hy₂Z
    have hy₂S' : y₂ ∈ S' := (Finset.mem_sdiff.mp hy₂Z).1
    refine Finset.mem_filter.mpr ⟨hy₂Z, unabsorbed_mem_exceptional h0V hQQ₁ hQ₁Q₂ hr1
      hr'₂_eq hiso hxZ hy₁Z hy₂Z hy₁_noBad2
        (hproj x hxS' y₁ hy₁S' y₂ hy₂S')
      (fun s hs hsub herr => ?_) (fun s hs hsub herr => ?_)⟩
    · have hlt : s.card < 7 := by omega
      rcases hX1use ⟨s.card,
        hlt⟩ y₂ (Finset.mem_union_right _ (hS'S hy₂S')) s rfl hsub herr with
        ⟨a, haX, hay⟩ | ⟨a, haS, hay⟩ | ⟨w, hw, hwc, hwe⟩
      · exact Or.inl ⟨a, Finset.mem_biUnion.mpr ⟨⟨s.card, hlt⟩, Finset.mem_univ _, haX⟩,
          ballOn_mono Subset.rfl hr'₁_eq hay⟩
      · exact Or.inr (Or.inl ⟨a, haS, ballOn_mono Subset.rfl hr'₁_eq hay⟩)
      · exact Or.inr (Or.inr ⟨w, hw, hwc, ballOn_mono Subset.rfl hr'₁_eq hwe⟩)
    · have hlt : s.card < 6 := by omega
      rcases hX2use ⟨s.card,
        hlt⟩ y₁ (Finset.mem_union_right _ (hS'S hy₁S')) s rfl hsub herr with
        ⟨a, haX, hay⟩ | ⟨a, haS, hay⟩ | ⟨w, hw, hwc, hwe⟩
      · exact Or.inl ⟨a, Finset.mem_biUnion.mpr ⟨⟨s.card, hlt⟩, Finset.mem_univ _, haX⟩,
          ballOn_mono Subset.rfl hr'₂_eq hay⟩
      · exact Or.inr (Or.inl ⟨a, haS, ballOn_mono Subset.rfl hr'₂_eq hay⟩)
      · exact Or.inr (Or.inr ⟨w, hw, hwc, ballOn_mono Subset.rfl hr'₂_eq hwe⟩)
  change Z.card ≤ _
  calc Z.card ≤ (Z.filter fun y₂ => ∃ a ∈ Bad1, y₂ - a ∈ ballOn Q₁ r'₁).card :=
        Finset.card_le_card hall_bad1
    _ ≤ Bad1.card := card_near_exceptional_le hsep_r'₁
    _ ≤ 7 * (2 * m₁ + 1) ^ 6 := hBad1_card
    _ ≤ 7 * (2 * m₁ + 1) ^ 6 + 6 * (2 * m₂ + 1) ^ 5 + 1 := by omega

end

end TripleSums
