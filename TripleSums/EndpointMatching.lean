/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Relations
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
The split relations determine a matching between endpoints of separated input edges. (Section 3
of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped BigOperators
open Finset

noncomputable section

/-! ### Matching under hypotheses `(P1)` and `(P2)` -/

/-- Crossing matching lemma from `(P1)` and `(P2)`. Suppose `L_in` is a list of `2 * h` live
elements `inRep : Fin (2 * h) → G` belonging to live classes `inCls : Fin (2 * h) → Finset G`
that are pairwise distinct and pairwise non-adjacent in `Γ`. If a `4 * h`-occurrence bag
consisting of those `2 * h` positive input occurrences and `2 * h` negative output occurrences
`outRep : Fin (2 * h) → G` partitions into cancelling pairs `P_canc` plus pieces `P_pieces`
satisfying `(P1)` and `(P2)`, then every output `outRep j` belongs to some input class `inCls
i`, and the output classes form a bijection onto `Fin (2 * h)`. -/
theorem matching_of_split_relations {G : Type*} [DecidableEq G]
    {h : ℕ} {Live : Finset (Finset G)} {Pieces : Finset (SignedBag G)}
    {ΓAdj : Finset G → Finset G → Prop}
    (hLive_disj : ∀ K₁ ∈ Live, ∀ K₂ ∈ Live, K₁ ≠ K₂ → Disjoint K₁ K₂)
    (hP1 : ∀ p ∈ Pieces, ∀ K₁ ∈ Live, ∀ K₂ ∈ Live, ∀ u ∈ K₁, ∀ v ∈ K₂,
      u ∈ supp p → v ∈ supp p → K₁ = K₂ ∨ ΓAdj K₁ K₂)
    (hP2 : ∀ p ∈ Pieces, ∀ K ∈ Live, ∀ x ∈ K,
      p.filter (fun t => t.2 = true) = (x, true) ::ₘ 0 →
      (∃ y : G, (y, false) ∈ p) ∧
      (∀ y : G, p = (x, true) ::ₘ (y, false) ::ₘ 0 → y ∈ K))
    (inRep : Fin (2 * h) → G) (inCls : Fin (2 * h) → Finset G)
    (hin_Live : ∀ i, inCls i ∈ Live) (hin_mem : ∀ i, inRep i ∈ inCls i)
    (hin_far : ∀ i j, i ≠ j → inCls i ≠ inCls j ∧ ¬ ΓAdj (inCls i) (inCls j))
    (outRep : Fin (2 * h) → G)
    (P_canc P_pieces : Multiset (SignedBag G))
    (hPc : ∀ p ∈ P_canc, ∃ x : G, p = cancelPair x)
    (hPp : ∀ p ∈ P_pieces, p ∈ Pieces)
    (hjoin : P_canc.join + P_pieces.join =
      ((univ : Finset (Fin (2 * h))).val.map fun i => (inRep i, true)) +
      ((univ : Finset (Fin (2 * h))).val.map fun j => (outRep j, false))) :
    ∃ π : Equiv.Perm (Fin (2 * h)), ∀ j, outRep j ∈ inCls (π j) := by
  let Pos := ((univ : Finset (Fin (2 * h))).val.map fun i => (inRep i, true))
  let Neg := ((univ : Finset (Fin (2 * h))).val.map fun j => (outRep j, false))
  let AllP := P_canc + P_pieces
  have hAll_join : AllP.join = Pos + Neg := by
    simpa [AllP, Pos, Neg, Multiset.join_add] using hjoin
  -- Filter positive and negative halves of `AllP.join`.
  have hPos_filt : (AllP.join).filter (fun t => t.2 = true) = Pos := by
    rw [hAll_join, Multiset.filter_add]
    have hPos_eq : Pos.filter (fun t => t.2 = true) = Pos :=
      Multiset.filter_eq_self.mpr fun t ht => by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ht; rfl
    have hNeg_eq : Neg.filter (fun t => t.2 = true) = 0 :=
      Multiset.filter_eq_nil.mpr fun t ht => by
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp ht; simp
    rw [hPos_eq, hNeg_eq, add_zero]
  have hNeg_filt : (AllP.join).filter (fun t => t.2 = false) = Neg := by
    rw [hAll_join, Multiset.filter_add]
    have hPos_eq : Pos.filter (fun t => t.2 = false) = 0 :=
      Multiset.filter_eq_nil.mpr fun t ht => by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ht; simp
    have hNeg_eq : Neg.filter (fun t => t.2 = false) = Neg :=
      Multiset.filter_eq_self.mpr fun t ht => by
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp ht; rfl
    rw [hPos_eq, hNeg_eq, zero_add]
  -- `inRep` is injective because `inCls i` are pairwise disjoint.
  have hinRep_inj : Function.Injective inRep := by
    intro i j hij
    by_contra hne
    have hdisj := hLive_disj _ (hin_Live i) _ (hin_Live j) (hin_far i j hne).1
    exact (disjoint_left.mp hdisj (hin_mem i)) (hij ▸ hin_mem j)
  -- So `Pos` is nodup.
  have hPos_nd : Pos.Nodup :=
    Multiset.Nodup.map (fun a b hab => hinRep_inj (Prod.mk.inj hab).1) (univ :
      Finset (Fin (2 * h))).nodup
  -- `p ≤ AllP.join` for `p ∈ AllP`.
  have hle_join : ∀ {p : SignedBag G}, p ∈ AllP → p ≤ AllP.join := fun {p} hp => by
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hp
    rw [hs]; simp
  -- every positive occurrence in any `p ∈ AllP` has `(p.filter (·.2 = true)).card
  -- ≤ 1`.
  have hp_pos_le_one : ∀ p ∈ AllP, (p.filter (fun t => t.2 = true)).card ≤ 1 := by
    intro p hp
    have hp_sub : p ≤ AllP.join := hle_join hp
    have hp_pos_le : p.filter (fun t => t.2 = true) ≤ Pos :=
      hPos_filt ▸ Multiset.filter_le_filter _ hp_sub
    rcases Multiset.mem_add.mp hp with hpC | hpP
    · obtain ⟨x, rfl⟩ := hPc p hpC
      simp [cancelPair]
    · have hp_in : p ∈ Pieces := hPp p hpP
      by_contra hgt
      have hge2 : 2 ≤ (p.filter (fun t => t.2 = true)).card := by omega
      have hnd_p : (p.filter (fun t => t.2 = true)).Nodup := Multiset.nodup_of_le hp_pos_le hPos_nd
      obtain ⟨t₁, ht₁⟩ := Multiset.card_pos_iff_exists_mem.mp
        (by omega : 0 < (p.filter (fun t => t.2 = true)).card)
      let rest := (p.filter (fun t => t.2 = true)).erase t₁
      have hrest_pos : 0 < rest.card := by
        dsimp only [rest]
        rw [Multiset.card_erase_of_mem ht₁, Nat.pred_eq_sub_one]; omega
      obtain ⟨t₂, ht₂⟩ := Multiset.card_pos_iff_exists_mem.mp hrest_pos
      have ht₁_Pos : t₁ ∈ Pos := Multiset.mem_of_le hp_pos_le ht₁
      have ht₂_Pos : t₂ ∈ Pos :=
        Multiset.mem_of_le hp_pos_le (Multiset.mem_of_mem_erase ht₂)
      have hne_t : t₁ ≠ t₂ := by
        intro heq; subst heq
        have hcnt := Multiset.nodup_iff_count_le_one.mp hnd_p t₁
        have hp_eq' : 2 ≤ (p.filter (fun t => t.2 = true)).count t₁ := by
          have hPos_eq := Multiset.count_pos.mpr ht₂
          rw [Multiset.count_erase_self] at hPos_eq
          omega
        omega
      obtain ⟨i₁, _, rfl⟩ := Multiset.mem_map.mp ht₁_Pos
      obtain ⟨i₂, _, rfl⟩ := Multiset.mem_map.mp ht₂_Pos
      have hne_i : i₁ ≠ i₂ := fun h => hne_t (by rw [h])
      have hu₁ : inRep i₁ ∈ supp p := mem_supp_iff.mpr (.inl (Multiset.mem_filter.mp ht₁).1)
      have hu₂ : inRep i₂ ∈ supp p :=
        mem_supp_iff.mpr (.inl (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase ht₂)).1)
      rcases hP1 p hp_in _ (hin_Live i₁) _ (hin_Live i₂) _ (hin_mem i₁) _
        (hin_mem i₂) hu₁ hu₂ with
        heqC | hadjC
      · exact (hin_far i₁ i₂ hne_i).1 heqC
      · exact (hin_far i₁ i₂ hne_i).2 hadjC
  -- Every `p ∈ AllP` satisfies `(p.filter (·.2 = true)).card ≤ (p.filter (·.2 =
  -- false)).card`.
  have hp_pos_le_neg : ∀ p ∈ AllP,
      (p.filter (fun t => t.2 = true)).card ≤ (p.filter (fun t => t.2 = false)).card := by
    intro p hp
    have hle1 := hp_pos_le_one p hp
    by_cases hzero : (p.filter (fun t => t.2 = true)).card = 0
    · omega
    · have hp_eq' : (p.filter (fun t => t.2 = true)).card = 1 := by omega
      obtain ⟨⟨x, b⟩, hfilt_eq⟩ := Multiset.card_eq_one.mp hp_eq'
      have hxb_mem : (x, b) ∈ p.filter (fun t => t.2 = true) := by
        rw [hfilt_eq]; exact Multiset.mem_singleton_self _
      have hb : b = true := (Multiset.mem_filter.mp hxb_mem).2
      subst hb
      have hxPos : (x, true) ∈ Pos := by
        rw [← hPos_filt]
        exact Multiset.mem_of_le (Multiset.filter_le_filter _ (hle_join hp)) hxb_mem
      obtain ⟨i, _, hx_eq⟩ := Multiset.mem_map.mp hxPos
      have hx_in : x = inRep i := (Prod.mk.inj hx_eq).1.symm
      subst hx_in
      rcases Multiset.mem_add.mp hp with hpC | hpP
      · obtain ⟨z, rfl⟩ := hPc p hpC
        simp [cancelPair, Multiset.filter_singleton]
      · obtain ⟨⟨y, hy⟩, _⟩ := hP2 p (hPp p hpP) _ (hin_Live i) _ (hin_mem i) hfilt_eq
        have hy_mem : (y, false) ∈ p.filter (fun t => t.2 = false) :=
          Multiset.mem_filter.mpr ⟨hy, rfl⟩
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hy_mem⟩
        omega
  -- Sum over `p ∈ AllP`: total positive = `2 * h`, total negative = `2 * h`, forcing equality
  -- on every `p ∈ AllP`.
  have hsum_pos : (AllP.map fun p => (p.filter (fun t => t.2 = true)).card).sum = 2 * h := by
    have hAllP_eq : (AllP.map fun p => p.filter (fun t => t.2 = true)).join = Pos := by
      rw [← hPos_filt, Multiset.filter_join]
    have hcongr := congrArg Multiset.card hAllP_eq
    rw [Multiset.card_join, Multiset.map_map] at hcongr
    simpa [Pos, Function.comp_def] using hcongr
  have hsum_neg : (AllP.map fun p => (p.filter (fun t => t.2 = false)).card).sum = 2 * h := by
    have hAllP_eq : (AllP.map fun p => p.filter (fun t => t.2 = false)).join = Neg := by
      rw [← hNeg_filt, Multiset.filter_join]
    have hcongr := congrArg Multiset.card hAllP_eq
    rw [Multiset.card_join, Multiset.map_map] at hcongr
    simpa [Neg, Function.comp_def] using hcongr
  have hp_eq_pn : ∀ p ∈ AllP,
      (p.filter (fun t => t.2 = true)).card = (p.filter (fun t => t.2 = false)).card := by
    have hall : ∀ M : Multiset (SignedBag G),
        (∀ p ∈ M, (p.filter (fun t => t.2 = true)).card ≤ (p.filter (fun t =>
          t.2 = false)).card) →
        (M.map fun p => (p.filter (fun t => t.2 = true)).card).sum =
          (M.map fun p => (p.filter (fun t => t.2 = false)).card).sum →
        ∀ p ∈ M, (p.filter (fun t => t.2 = true)).card = (p.filter (fun t =>
          t.2 = false)).card := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | @cons p M ih =>
        intro hle hsum
        simp only [Multiset.map_cons, Multiset.sum_cons] at hsum
        have hp_eq' : (p.filter (fun t => t.2 = true)).card ≤ (p.filter (fun t =>
          t.2 = false)).card :=
          hle p (Multiset.mem_cons_self _ _)
        have hM_le : (M.map fun q => (q.filter (fun t => t.2 = true)).card).sum ≤
            (M.map fun q => (q.filter (fun t => t.2 = false)).card).sum := by
          have hleM : ∀ q ∈ M,
              (q.filter (fun t => t.2 = true)).card ≤ (q.filter (fun t => t.2 = false)).card :=
            fun q hq => hle q (Multiset.mem_cons_of_mem hq)
          clear hsum hp_eq' ih hle
          induction M using Multiset.induction_on with
          | empty => simp
          | @cons q M ihM =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            exact Nat.add_le_add (hleM q (Multiset.mem_cons_self _ _))
              (ihM fun r hr => hleM r (Multiset.mem_cons_of_mem hr))
        have hp_e : (p.filter (fun t => t.2 = true)).card = (p.filter (fun t =>
          t.2 = false)).card := by
          omega
        have hM_e := ih (fun q hq => hle q (Multiset.mem_cons_of_mem hq)) (by omega)
        intro q hq
        rcases Multiset.mem_cons.mp hq with rfl | hq
        · exact hp_e
        · exact hM_e q hq
    exact hall AllP hp_pos_le_neg (hsum_pos.trans hsum_neg.symm)
  -- Therefore every `p ∈ AllP` is either `0` or `(inRep i, true) ::ₘ (y, false) ::ₘ 0`
  -- with `y ∈ inCls i`.
  -- Define `clsMap : G → Finset G` sending `y ∈ K ∈ Live` to `K` (unique by disjointness).
  let clsOf (y : G) : Finset G :=
    if h : ∃ i : Fin (2 * h), y ∈ inCls i then inCls h.choose else ∅
  have hclsOf_in (i : Fin (2 * h)) {y : G} (hy : y ∈ inCls i) : clsOf y = inCls i := by
    have hex : ∃ k : Fin (2 * h), y ∈ inCls k := ⟨i, hy⟩
    simp only [clsOf, hex, ↓reduceDIte]
    have hmem_ch := hex.choose_spec
    by_contra hne
    have hdisj := hLive_disj _ (hin_Live hex.choose) _ (hin_Live i) hne
    exact (disjoint_left.mp hdisj hmem_ch) hy
  -- Show `(Neg.map fun t => clsOf t.1) = (Pos.map fun t => clsOf t.1)`.
  have hmap_eq : ∀ p ∈ AllP,
      (p.filter (fun t => t.2 = false)).map (fun t => clsOf t.1) =
        (p.filter (fun t => t.2 = true)).map (fun t => clsOf t.1) := by
    intro p hp
    have hle1 := hp_pos_le_one p hp
    have heq := hp_eq_pn p hp
    by_cases hzero : (p.filter (fun t => t.2 = true)).card = 0
    · have h0f : (p.filter (fun t => t.2 = false)).card = 0 := by omega
      rw [Multiset.card_eq_zero.mp hzero, Multiset.card_eq_zero.mp h0f]
    · have h1t : (p.filter (fun t => t.2 = true)).card = 1 := by omega
      have h1f : (p.filter (fun t => t.2 = false)).card = 1 := by omega
      obtain ⟨⟨x, bx⟩, hft⟩ := Multiset.card_eq_one.mp h1t
      obtain ⟨⟨y, by_⟩, hff⟩ := Multiset.card_eq_one.mp h1f
      have hxt_mem : (x, bx) ∈ p.filter (fun t => t.2 = true) := by
        rw [hft]; exact Multiset.mem_singleton_self _
      have hyf_mem : (y, by_) ∈ p.filter (fun t => t.2 = false) := by
        rw [hff]; exact Multiset.mem_singleton_self _
      have hbx : bx = true := (Multiset.mem_filter.mp hxt_mem).2
      have hby : by_ = false := (Multiset.mem_filter.mp hyf_mem).2
      subst hbx; subst hby
      have hp_eq : p = (x, true) ::ₘ (y, false) ::ₘ 0 := by
        have hpart := Multiset.filter_add_not (fun t : G × Bool => t.2 = true) p
        have hnot_eq : p.filter (fun t : G × Bool => ¬ (t.2 = true)) =
            p.filter (fun t : G × Bool => t.2 = false) := by
          congr 1; ext t; cases t.2 <;> simp
        rw [hnot_eq, hft, hff] at hpart
        simpa [Multiset.singleton_add] using hpart.symm
      have hxPos : (x, true) ∈ Pos := by
        rw [← hPos_filt]
        exact Multiset.mem_of_le (Multiset.filter_le_filter _ (hle_join hp)) hxt_mem
      obtain ⟨i, _, hx_eq⟩ := Multiset.mem_map.mp hxPos
      have hxi : x = inRep i := (Prod.mk.inj hx_eq).1.symm
      subst hxi
      have hy_cls : y ∈ inCls i := by
        rcases Multiset.mem_add.mp hp with hpC | hpP
        · obtain ⟨z, hz⟩ := hPc p hpC
          have hpair : (inRep i, true) ::ₘ (y, false) ::ₘ 0 = (z,
            true) ::ₘ (z, false) ::ₘ 0 :=
            hp_eq.symm.trans hz
          have hcongr := congrArg (Multiset.filter fun t : G × Bool => t.2 = true) hpair
          have hcongr' := congrArg (Multiset.filter fun t : G × Bool => t.2 = false) hpair
          simp only [Multiset.filter_cons, Multiset.filter_zero, ↓reduceIte, Bool.false_eq_true,
            Bool.true_eq_false] at hcongr hcongr'
          have hxz : inRep i = z := (Prod.mk.inj ((Multiset.cons_inj_left 0).mp hcongr)).1
          have hyz : y = z := (Prod.mk.inj ((Multiset.cons_inj_left 0).mp hcongr')).1
          rw [hyz, ← hxz]
          exact hin_mem i
        · exact (hP2 p (hPp p hpP) _ (hin_Live i) _ (hin_mem i) hft).2 y hp_eq
      rw [hft, hff, Multiset.map_singleton, Multiset.map_singleton,
        hclsOf_in i hy_cls, hclsOf_in i (hin_mem i)]
  -- Join the mapped multisets across `AllP`.
  have hNeg_Pos_cls : Neg.map (fun t => clsOf t.1) = Pos.map (fun t => clsOf t.1) := by
    have hAllP_eq : (AllP.map fun p => (p.filter (fun t => t.2 =
      false)).map (fun t => clsOf t.1)).join =
        Neg.map (fun t => clsOf t.1) := by
      rw [← hNeg_filt, Multiset.filter_join, Multiset.map_join, Multiset.map_map]
      rfl
    have hAllP_eq' : (AllP.map fun p => (p.filter (fun t => t.2 =
      true)).map (fun t => clsOf t.1)).join =
        Pos.map (fun t => clsOf t.1) := by
      rw [← hPos_filt, Multiset.filter_join, Multiset.map_join, Multiset.map_map]
      rfl
    rw [← hAllP_eq, ← hAllP_eq']
    congr 1
    exact Multiset.map_congr rfl hmap_eq
  -- Simplify `Pos.map (fun t => clsOf t.1)` to `univ.val.map inCls`.
  have hPos_cls : Pos.map (fun t => clsOf t.1) = (univ : Finset (Fin (2 * h))).val.map inCls := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => hclsOf_in i (hin_mem i)
  have hNeg_cls : Neg.map (fun t => clsOf t.1) =
      (univ : Finset (Fin (2 * h))).val.map (fun j => clsOf (outRep j)) := by
    rw [Multiset.map_map]; rfl
  rw [hPos_cls, hNeg_cls] at hNeg_Pos_cls
  -- Every `j` has `clsOf (outRep j) = inCls (f j)` for a unique `f j`, and `f` is bijective.
  have hout_ex : ∀ j : Fin (2 * h), ∃ i : Fin (2 * h), outRep j ∈ inCls i := by
    intro j
    have hmem : clsOf (outRep j) ∈ (univ : Finset (Fin (2 * h))).val.map inCls := by
      rw [← hNeg_Pos_cls]
      exact Multiset.mem_map_of_mem _ (mem_univ j)
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
    by_contra hnone
    have hempty : clsOf (outRep j) = ∅ := by simp [clsOf, hnone]
    rw [hempty] at hi
    -- `inCls i` is nonempty (`inRep i ∈ inCls i`), contradiction.
    have : inRep i ∈ (∅ : Finset G) := hi ▸ hin_mem i
    exact notMem_empty _ this
  choose f hf using hout_ex
  -- Show `f` is injective (using equal multiplicities in `hNeg_Pos_cls`).
  have hinCls_inj : Function.Injective inCls := fun i₁ i₂ h => by
    by_contra hne; exact (hin_far i₁ i₂ hne).1 h
  have hf_map : (univ : Finset (Fin (2 * h))).val.map (fun j => inCls (f j)) =
      (univ : Finset (Fin (2 * h))).val.map inCls := by
    rw [← hNeg_Pos_cls]
    exact Multiset.map_congr rfl fun j _ => (hclsOf_in (f j) (hf j)).symm
  have hf_surj : Function.Surjective f := by
    intro i
    have hmem : inCls i ∈ (univ : Finset (Fin (2 * h))).val.map (fun j => inCls (f j)) := by
      rw [hf_map]; exact Multiset.mem_map_of_mem _ (mem_univ i)
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
    exact ⟨j, hinCls_inj hj⟩
  have hf_bij : Function.Bijective f := (Finite.injective_iff_surjective.mpr hf_surj) |> fun hi =>
    ⟨hi, hf_surj⟩
  exact ⟨Equiv.ofBijective f hf_bij, hf⟩

/-! ### Walk-counting edge bounds for degree peeling and bipartite pruning -/

end

end TripleSums
