/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Equivariance
public import TripleSums.Stationarity

/-!
We deduce the two-alphabet estimate from the binary tree argument and record how the packing
condition behaves under restriction. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Maximal `2 * r`-separated cover of a heavy-degree subset `S_heavy ⊆ W`: every element of
`S_heavy` lies within `ballOn F (2 * r)` of `S'`, and `S'.card * (M + 1) ≤ W.card`. -/
lemma maximal_separated_cover {W S_heavy F : Finset G} {r M : ℕ}
    (hdeg : ∀ w ∈ S_heavy, M < (W.filter fun u => u - w ∈ ballOn F r).card) :
    ∃ S' ⊆ S_heavy,
      S_heavy ⊆ S' + ballOn F (2 * r) ∧ S'.card * (M + 1) ≤ W.card := by
  classical
  let P_sep (T : Finset G) : Prop :=
    T ⊆ S_heavy ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x - y ∉ ballOn F (2 * r)
  let cands := S_heavy.powerset.filter P_sep
  have hc_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _, by simp⟩⟩
  obtain ⟨S', hS'mem, hS'max⟩ := Finset.exists_max_image cands Finset.card hc_ne
  obtain ⟨hS'sub, hS'sep⟩ := (Finset.mem_filter.mp hS'mem).2
  refine ⟨S', hS'sub, ?_, ?_⟩
  · intro x hx
    by_cases hxS' : x ∈ S'
    · exact Finset.mem_add.mpr ⟨x, hxS', 0, zero_mem_ballOn F (2 * r), add_zero x⟩
    · by_contra hmiss
      have hsep_new : P_sep (insert x S') := by
        refine ⟨Finset.insert_subset hx hS'sub, ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · intro hdiff
          exact hmiss (Finset.mem_add.mpr ⟨b, hb', a - b, hdiff, by abel⟩)
        · intro hdiff
          have hneg : b - a ∈ ballOn F (2 * r) := by
            simpa [neg_sub] using neg_mem_ballOn hdiff
          exact hmiss (Finset.mem_add.mpr ⟨a, ha', b - a, hneg, by abel⟩)
        · exact hS'sep a ha' b hb' hab
      have hmem_ins : insert x S' ∈ cands :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsep_new.1, hsep_new⟩
      have hle := hS'max (insert x S') hmem_ins
      rw [Finset.card_insert_of_notMem hxS'] at hle; omega
  · let nb (x : G) : Finset G := W.filter fun u => u - x ∈ ballOn F r
    have hdisj : Set.PairwiseDisjoint (S' : Set G) nb := by
      intro x hx y hy hxy
      exact disjoint_left.mpr fun u hux huy => by
        have hfilter := (Finset.mem_filter.mp hux).2
        have hfilter' := (Finset.mem_filter.mp huy).2
        have hdiff : x - y ∈ ballOn F (2 * r) := by
          have hs := add_mem_ballOn hfilter' (neg_mem_ballOn hfilter)
          have h2r : r + r = 2 * r := by omega
          rw [h2r] at hs
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hs
        exact hS'sep x hx y hy hxy hdiff
    have hbi_sub : S'.biUnion nb ⊆ W := by
      intro u hu
      obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_filter.mp hmem).1
    have hcard_le : ∑ x ∈ S', (nb x).card ≤ W.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hbi_sub
    have hcard_ge : S'.card * (M + 1) ≤ ∑ x ∈ S', (nb x).card := by
      calc S'.card * (M + 1) = ∑ _x ∈ S', (M + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ S', (nb x).card := Finset.sum_le_sum fun x hx => hdeg x (hS'sub hx)
    exact hcard_ge.trans hcard_le

/-- Single-fibre greedy extraction of pairwise `D_set`-separated `k`-tuples. -/
private lemma extract_k_tuples_fibre {W₁ W₂ F_D F₀ : Finset G} {r_D r₀ k M₁ M₂ : ℕ}
    (hk : 1 ≤ k) (hball_sub : ballOn F₀ r₀ ⊆ ballOn F_D r_D)
    (hnb1 : ∀ w₁ ∈ W₁, (W₁.filter fun u => u - w₁ ∈ ballOn F_D r_D).card ≤ M₁)
    (hnb2 : ∀ w₂ ∈ W₂, (W₂.filter fun v => v - w₂ ∈ ballOn F_D (3 * r_D)).card ≤
      M₂)
    (z : G) (F_z : Finset (G × G))
    (hFz_sub : F_z ⊆ W₁ ×ˢ W₂)
    (hFz_sum : ∀ e ∈ F_z, e.1 + e.2 - z ∈ ballOn F₀ r₀) :
    ∃ L : List (Fin k → G × G),
      (∀ t ∈ L, Function.Injective t ∧ (∀ i, t i ∈ F_z) ∧
        ∀ i j, i ≠ j → (t i).1 - (t j).1 ∉ ballOn F_D r_D) ∧
      L.Pairwise (fun t₁ t₂ => ∀ i j, t₁ i ≠ t₂ j) ∧
      F_z.card ≤ L.length * k + (k - 1) * M₁ * M₂ := by
  classical
  -- Strong induction on `n = F_z.card`.
  suffices h : ∀ (n : ℕ) (S : Finset (G × G)), S.card ≤ n → S ⊆ F_z →
      ∃ L : List (Fin k → G × G),
        (∀ t ∈ L, Function.Injective t ∧ (∀ i, t i ∈ S) ∧
          ∀ i j, i ≠ j → (t i).1 - (t j).1 ∉ ballOn F_D r_D) ∧
        L.Pairwise (fun t₁ t₂ => ∀ i j, t₁ i ≠ t₂ j) ∧
        S.card ≤ L.length * k + (k - 1) * M₁ * M₂ by
    exact h F_z.card F_z le_rfl Subset.rfl
  intro n
  induction n with
  | zero =>
    intro S hS _
    refine ⟨[], by simp, List.Pairwise.nil, by omega⟩
  | succ n ih =>
    intro S hSn hSF
    by_cases hex : ∃ t : Fin k → G × G,
        (∀ i, t i ∈ S) ∧ ∀ i j, i ≠ j → (t i).1 - (t j).1 ∉ ballOn F_D r_D
    · obtain ⟨t, htS, htsep⟩ := hex
      have htinj : Function.Injective t := by
        intro i j hij; by_contra hne
        have := htsep i j hne
        rw [hij, sub_self] at this
        exact this (zero_mem_ballOn F_D r_D)
      let T : Finset (G × G) := Finset.univ.image t
      have hTsub : T ⊆ S := by
        intro e he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact htS i
      have hTcard : T.card = k := by
        rw [Finset.card_image_of_injective _ htinj, Finset.card_univ, Fintype.card_fin]
      let S' := S \ T
      have hS'card : S'.card = S.card - k := by
        rw [Finset.card_sdiff_of_subset hTsub, hTcard]
      have hS'le : S'.card ≤ n := by omega
      obtain ⟨L', hL'ok, hL'pw, hL'card⟩ := ih S' hS'le (Finset.sdiff_subset.trans hSF)
      refine ⟨t :: L', ?_, ?_, ?_⟩
      · intro t' ht'
        rcases List.mem_cons.mp ht' with rfl | ht'L
        · exact ⟨htinj, htS, htsep⟩
        · obtain ⟨hi, hmem, hsep⟩ := hL'ok t' ht'L
          exact ⟨hi, fun i => Finset.sdiff_subset (hmem i), hsep⟩
      · refine List.pairwise_cons.mpr ⟨?_, hL'pw⟩
        intro t' ht' i j heq
        have hmemS' : t' j ∈ S' := (hL'ok t' ht').2.1 j
        have hmemT : t i ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        exact (Finset.mem_sdiff.mp hmemS').2 (heq ▸ hmemT)
      · rw [List.length_cons, Nat.succ_mul]
        have hkle : k ≤ S.card := hTcard ▸ Finset.card_le_card hTsub
        omega
    -- No separated `k`-tuple exists in `S`, so any maximal separated subset `B ⊆ S` has `|B| ≤
    -- k - 1`.
    · let P_sep (B : Finset (G × G)) : Prop :=
        B ⊆ S ∧ ∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁ ≠ e₂ →
          e₁.1 - e₂.1 ∉ ballOn F_D r_D
      let cands := S.powerset.filter P_sep
      have hc_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _, by simp⟩⟩
      obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image cands Finset.card hc_ne
      obtain ⟨hBsub, hBsep⟩ := (Finset.mem_filter.mp hBmem).2
      have hBcard : B.card ≤ k - 1 := by
        by_contra hgt; push Not at hgt
        have hkB : k ≤ B.card := by omega
        obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hkB
        let eB : Fin k ≃ ↥B' := (Fintype.equivFinOfCardEq (by simpa using hB'card)).symm
        refine hex ⟨fun i => (eB i).val, fun i => hBsub (hB'sub (eB i).prop), fun i j hij => ?_⟩
        exact hBsep _ (hB'sub (eB i).prop) _ (hB'sub (eB j).prop)
          (fun heq => hij (eB.injective (Subtype.ext heq)))
      let nbEdge (e' : G × G) : Finset (G × G) :=
        (W₁.filter fun u => u - e'.1 ∈ ballOn F_D r_D) ×ˢ
        (W₂.filter fun v => v - e'.2 ∈ ballOn F_D (3 * r_D))
      have hcov : S ⊆ B.biUnion nbEdge := by
        intro e he
        by_cases heB : e ∈ B
        · have heW := Finset.mem_product.mp (hFz_sub (hSF he))
          refine Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨heW.1, by rw [sub_self]; exact zero_mem_ballOn _ _⟩,
             Finset.mem_filter.mpr ⟨heW.2,
               by rw [sub_self]; exact zero_mem_ballOn _ _⟩⟩⟩
        · have hex_near : ∃ e' ∈ B, e.1 - e'.1 ∈ ballOn F_D r_D := by
            by_contra hno; push Not at hno
            have hP_ins : P_sep (insert e B) := by
              refine ⟨Finset.insert_subset he hBsub, ?_⟩
              intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact absurd rfl hab
              · exact hno b hb'
              · intro hdiff
                exact hno a ha' (by simpa [neg_sub] using neg_mem_ballOn hdiff)
              · exact hBsep a ha' b hb' hab
            have hle := hBmax (insert e B) (Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr hP_ins.1, hP_ins⟩)
            rw [Finset.card_insert_of_notMem heB] at hle; omega
          obtain ⟨e', he'B, hdiff1⟩ := hex_near
          have heW := Finset.mem_product.mp (hFz_sub (hSF he))
          have hsum_e : e.1 + e.2 - z ∈ ballOn F_D r_D := hball_sub (hFz_sum e (hSF he))
          have hsum_e' : e'.1 + e'.2 - z ∈ ballOn F_D r_D :=
            hball_sub (hFz_sum e' (hSF (hBsub he'B)))
          have hdiff2 : e.2 - e'.2 ∈ ballOn F_D (3 * r_D) := by
            have hadd := add_mem_ballOn (add_mem_ballOn hsum_e (neg_mem_ballOn hsum_e'))
              (neg_mem_ballOn hdiff1)
            have hr_eq : r_D + r_D + r_D = 3 * r_D := by omega
            rw [hr_eq] at hadd
            have halg : (e.1 + e.2 - z) + -(e'.1 + e'.2 - z) + -(e.1 - e'.1) = e.2 - e'.2 := by abel
            rwa [halg] at hadd
          exact Finset.mem_biUnion.mpr ⟨e', he'B, Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨heW.1, hdiff1⟩,
              Finset.mem_filter.mpr ⟨heW.2, hdiff2⟩⟩⟩
      have hScard : S.card ≤ (k - 1) * M₁ * M₂ := by
        calc S.card ≤ (B.biUnion nbEdge).card := Finset.card_le_card hcov
          _ ≤ ∑ e' ∈ B, (nbEdge e').card := Finset.card_biUnion_le
          _ ≤ ∑ _e' ∈ B, (M₁ * M₂) := by
              refine Finset.sum_le_sum fun e' he' => ?_
              have he'W := Finset.mem_product.mp (hFz_sub (hSF (hBsub he')))
              dsimp only [nbEdge]; rw [Finset.card_product]
              exact Nat.mul_le_mul (hnb1 e'.1 he'W.1) (hnb2 e'.2 he'W.2)
          _ = B.card * (M₁ * M₂) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (k - 1) * (M₁ * M₂) := Nat.mul_le_mul_right _ hBcard
          _ = (k - 1) * M₁ * M₂ := by ring
      exact ⟨[], by simp, List.Pairwise.nil, by simpa using hScard⟩

/-- Greedy `k`-tuple extraction across fibres: extracts a subset `E'' ⊆ E` equipped with `k`
bijections `π : Fin k → Equiv.Perm ↥E''` preserving sums mod `ballOn F₀ (2 * r₀)` and
separating first coordinates by `ballOn F_D r_D`, discarding at most `(k - 1) * M₁ * M₂ *
|S|`
edges. -/
lemma greedy_k_tuple_extract {W₁ W₂ F_D F₀ S : Finset G} {E : Finset (G × G)}
    {r_D r₀ k M₁ M₂ : ℕ}
    (hk : 1 ≤ k) (hEsub : E ⊆ W₁ ×ˢ W₂)
    (hball_sub : ballOn F₀ r₀ ⊆ ballOn F_D r_D)
    (hcovS : ∀ e ∈ E, ∃ z ∈ S, e.1 + e.2 - z ∈ ballOn F₀ r₀)
    (hnb1 : ∀ w₁ ∈ W₁, (W₁.filter fun u => u - w₁ ∈ ballOn F_D r_D).card ≤ M₁)
    (hnb2 : ∀ w₂ ∈ W₂, (W₂.filter fun v => v - w₂ ∈ ballOn F_D (3 * r_D)).card ≤
      M₂) :
    ∃ (E'' : Finset (G × G)) (π : Fin k → Equiv.Perm ↥E''),
      E'' ⊆ E ∧
      E.card ≤ E''.card + (k - 1) * M₁ * M₂ * S.card ∧
      (∀ (i : Fin k) (e : ↥E''),
        (e.val.1 + e.val.2) - ((π i e).val.1 + (π i e).val.2) ∈ ballOn F₀ (2 * r₀)) ∧
      (∀ i j : Fin k, i ≠ j → ∀ e : ↥E'',
        (π i e).val.1 - (π j e).val.1 ∉ ballOn F_D r_D) := by
  classical
  -- Assign each edge `e ∈ E` one representative `zOf e ∈ S`.
  let zOf (e : G × G) : G := if h : e ∈ E then Classical.choose (hcovS e h) else 0
  have hzOf_mem : ∀ e ∈ E, zOf e ∈ S ∧ e.1 + e.2 - zOf e ∈ ballOn F₀ r₀ :=
      fun e he => by
    simp only [zOf, he, ↓reduceDIte]; exact Classical.choose_spec (hcovS e he)
  let fib (z : G) : Finset (G × G) := E.filter fun e => zOf e = z
  -- Extract tuples per fibre `z ∈ S`.
  have hper_z : ∀ z ∈ S, ∃ L : List (Fin k → G × G),
      (∀ t ∈ L, Function.Injective t ∧ (∀ i, t i ∈ fib z) ∧
        ∀ i j, i ≠ j → (t i).1 - (t j).1 ∉ ballOn F_D r_D) ∧
      L.Pairwise (fun t₁ t₂ => ∀ i j, t₁ i ≠ t₂ j) ∧
      (fib z).card ≤ L.length * k + (k - 1) * M₁ * M₂ := by
    intro z _
    exact extract_k_tuples_fibre hk hball_sub hnb1 hnb2 z (fib z)
      ((Finset.filter_subset _ _).trans hEsub)
      fun e he => by
        obtain ⟨heE, hez⟩ := Finset.mem_filter.mp he
        rw [← hez]; exact (hzOf_mem e heE).2
  choose L_of hLok hLpw hLcard using hper_z
  -- Concatenate all tuples over `z ∈ S.toList` (which is Nodup!).
  let S_list := S.toList
  have hS_nd : S_list.Nodup := Finset.nodup_toList S
  let allT : List (Fin k → G × G) :=
    S_list.attach.flatMap fun z => L_of z.val (Finset.mem_toList.mp z.prop)
  have hall_ok : ∀ t ∈ allT, Function.Injective t ∧ (∀ i, t i ∈ E) ∧
      (∃ z ∈ S, ∀ i, t i ∈ fib z) ∧
      ∀ i j, i ≠ j → (t i).1 - (t j).1 ∉ ballOn F_D r_D := by
    intro t ht
    obtain ⟨z, _, htz⟩ := List.mem_flatMap.mp ht
    have hzS : z.val ∈ S := Finset.mem_toList.mp z.prop
    obtain ⟨hinj, hfib, hsep⟩ := hLok z.val hzS t htz
    exact ⟨hinj, fun i => (Finset.mem_filter.mp (hfib i)).1, ⟨z.val, hzS, hfib⟩, hsep⟩
  have hall_pw : allT.Pairwise (fun t₁ t₂ => ∀ i j, t₁ i ≠ t₂ j) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun z _ => hLpw z.val (Finset.mem_toList.mp z.prop), ?_⟩
    have hnd_att : S_list.attach.Pairwise (fun z₁ z₂ => z₁.val ≠ z₂.val) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt
      have hbound := List.pairwise_iff_getElem.mp hS_nd i j (by simpa using hi) (by
        simpa using hj) hlt
      simpa using hbound
    refine hnd_att.imp fun {z₁ z₂} hne t₁ ht₁ t₂ ht₂ i j heq => ?_
    have hbound :=
        (Finset.mem_filter.mp ((hLok z₁.val (Finset.mem_toList.mp z₁.prop) t₁ ht₁).2.1 i)).2
    have hright :=
        (Finset.mem_filter.mp ((hLok z₂.val (Finset.mem_toList.mp z₂.prop) t₂ ht₂).2.1 j)).2
    exact hne (hbound.symm.trans ((congrArg zOf heq).trans hright))
  -- Define `E''` as the union of all tuple images in `allT`.
  let E'' : Finset (G × G) :=
    (Finset.range allT.length).biUnion fun m =>
      if hm : m < allT.length then Finset.univ.image (allT.get ⟨m, hm⟩) else ∅
  have hE''_sub : E'' ⊆ E := by
    intro e he
    obtain ⟨m, _, hem⟩ := Finset.mem_biUnion.mp he
    split_ifs at hem with hm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hem
      exact (hall_ok _ (List.get_mem allT ⟨m, hm⟩)).2.1 i
    · exact absurd hem (Finset.notMem_empty _)
  have hE''_card : E''.card = allT.length * k := by
    have hdisj : Set.PairwiseDisjoint (Finset.range allT.length : Set ℕ)
        (fun m => if hm : m < allT.length then Finset.univ.image (allT.get ⟨m, hm⟩) else ∅) :=
          by
      intro m₁ hm₁ m₂ hm₂ hne
      have hm₁_lt : m₁ < allT.length := Finset.mem_range.mp hm₁
      have hright : m₂ < allT.length := Finset.mem_range.mp hm₂
      change Disjoint (if hm : m₁ <
        allT.length then Finset.univ.image (allT.get ⟨m₁, hm⟩) else ∅)
        (if hm : m₂ < allT.length then Finset.univ.image (allT.get ⟨m₂, hm⟩) else ∅)
      rw [dite_eq_left hm₁_lt, dite_eq_left hright]
      refine disjoint_left.mpr fun e he1 he2 => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp he2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_get.mp hall_pw ⟨m₁, hm₁_lt⟩ ⟨m₂,
          hright⟩ hlt i j heq.symm
      · exact List.pairwise_iff_get.mp hall_pw ⟨m₂, hright⟩ ⟨m₁, hm₁_lt⟩ hgt j i heq
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ m ∈ Finset.range allT.length,
        (if hm : m < allT.length then Finset.univ.image (allT.get ⟨m, hm⟩) else ∅).card = k :=
          by
      intro m hm
      have hlt : m < allT.length := Finset.mem_range.mp hm
      rw [dite_eq_left hlt,
        Finset.card_image_of_injective _ (hall_ok _ (List.get_mem allT ⟨m, hlt⟩)).1,
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hE_card_le : E.card ≤ E''.card + (k - 1) * M₁ * M₂ * S.card := by
    have hpart : E.card = ∑ z ∈ S, (fib z).card :=
      Finset.card_eq_sum_card_fiberwise fun e he => (hzOf_mem e he).1
    let gLen (z : G) : ℕ := if h : z ∈ S then (L_of z h).length else 0
    have hlen : allT.length = ∑ z ∈ S, gLen z := by
      dsimp only [allT]
      rw [List.length_flatMap]
      have hmap : S_list.attach.map (fun z => (L_of z.val (Finset.mem_toList.mp z.prop)).length) =
          S_list.map gLen := by
        have hS_eq : S_list.attach.map (fun z => gLen z.val) = S_list.map gLen := by
          have hgen : ∀ l : List G, l.attach.map (fun z => gLen z.val) = l.map gLen := by
            intro l; induction l with
            | nil => rfl
            | cons a tl ih =>
              simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, ih]
          exact hgen S_list
        rw [← hS_eq]
        refine List.map_congr_left fun z _ => ?_
        simp [gLen, Finset.mem_toList.mp z.prop]
      have hsum_tl : (S_list.map gLen).sum = ∑ z ∈ S, gLen z := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe]
        change (Multiset.map gLen (S.toList : Multiset G)).sum = _
        rw [Finset.coe_toList]; rfl
      rw [hmap, hsum_tl]
    rw [hpart, hE''_card, hlen, Finset.sum_mul]
    have hsum_c : ∑ z ∈ S, (fib z).card ≤ ∑ z ∈ S, (gLen z * k + (k - 1) * M₁ * M₂) :=
        by
      refine Finset.sum_le_sum fun z hz => ?_
      simp only [gLen, hz, ↓reduceDIte]
      exact hLcard z hz
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm S.card] at hsum_c
    exact hsum_c
  -- Build exact equivalence `Fin allT.length × Fin k ≃ ↥E''` and cyclic shifts.
  let toE'' (p : Fin allT.length × Fin k) : ↥E'' :=
    ⟨allT.get p.1 p.2, Finset.mem_biUnion.mpr ⟨p.1.val, Finset.mem_range.mpr p.1.isLt, by
      simp only [p.1.isLt, ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩⟩⟩
  have hbij : Function.Bijective toE'' := by
    constructor
    · rintro ⟨m₁, i₁⟩ ⟨m₂, i₂⟩ heq
      have hval : allT.get m₁ i₁ = allT.get m₂ i₂ := congrArg Subtype.val heq
      have hm : m₁ = m₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact List.pairwise_iff_get.mp hall_pw m₁ m₂ hlt i₁ i₂ hval
        · exact List.pairwise_iff_get.mp hall_pw m₂ m₁ hgt i₂ i₁ hval.symm
      subst hm
      exact Prod.ext rfl ((hall_ok _ (List.get_mem allT m₁)).1 hval)
    · rintro ⟨e, he⟩
      obtain ⟨m, hm, hem⟩ := Finset.mem_biUnion.mp he
      have hlt : m < allT.length := Finset.mem_range.mp hm
      simp only [hlt, ↓reduceDIte] at hem
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hem
      exact ⟨(⟨m, hlt⟩, i), rfl⟩
  let eE'' : Fin allT.length × Fin k ≃ ↥E'' := Equiv.ofBijective toE'' hbij
  have : NeZero k := ⟨by omega⟩
  let π (s : Fin k) : Equiv.Perm ↥E'' :=
    eE''.symm.trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.addRight s)).trans eE'')
  refine ⟨E'', π, hE''_sub, hE_card_le, ?_, ?_⟩
  · intro s e
    obtain ⟨⟨m, i₀⟩, rfl⟩ := eE''.surjective e
    have hπ : π s (eE'' (m, i₀)) = eE'' (m, i₀ + s) := by
      simp [π, Equiv.prodCongr_apply]
    rw [hπ]
    obtain ⟨z, _, hfib⟩ := (hall_ok _ (List.get_mem allT m)).2.2.1
    have hfilter := (hzOf_mem _ (Finset.mem_filter.mp (hfib i₀)).1).2
    have hright := (hzOf_mem _ (Finset.mem_filter.mp (hfib (i₀ + s))).1).2
    rw [(Finset.mem_filter.mp (hfib i₀)).2] at hfilter
    rw [(Finset.mem_filter.mp (hfib (i₀ + s))).2] at hright
    have hsum := add_mem_ballOn hfilter (neg_mem_ballOn hright)
    have h2r : r₀ + r₀ = 2 * r₀ := by omega
    rw [h2r] at hsum
    have halg : (((eE'' (m, i₀)).val.1 + (eE'' (m, i₀)).val.2) -
        ((eE'' (m, i₀ + s)).val.1 + (eE'' (m, i₀ + s)).val.2)) =
        ((allT.get m i₀).1 + (allT.get m i₀).2 - z) +
          -((allT.get m (i₀ + s)).1 + (allT.get m (i₀ + s)).2 - z) := by
      dsimp only [eE'', Equiv.ofBijective_apply, toE'']; abel
    rwa [halg]
  · intro s₁ s₂ hne e
    obtain ⟨⟨m, i₀⟩, rfl⟩ := eE''.surjective e
    have hπ_eq : π s₁ (eE'' (m, i₀)) = eE'' (m, i₀ + s₁) := by
        simp [π, Equiv.prodCongr_apply]
    have hright : π s₂ (eE'' (m, i₀)) = eE'' (m, i₀ + s₂) := by
        simp [π, Equiv.prodCongr_apply]
    rw [hπ_eq, hright]
    have hne' : i₀ + s₁ ≠ i₀ + s₂ := fun h => hne (add_left_cancel h)
    exact (hall_ok _ (List.get_mem allT m)).2.2.2 (i₀ + s₁) (i₀ + s₂) hne'

end

section OrbitEstimate

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Enlarging the error ball by at most `s ^ 0.96` marks rules out a small cover of
the sums on any dense set of pairs whose two alphabets satisfy the neighbourhood bounds. -/
theorem exists_ball_excluding_dense_pair_cover (a₁ a₂ τ : ℝ)
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hτ : 0 < τ) :
    ∃ (ε S₀ : ℝ), 0 < ε ∧ 2 ≤ S₀ ∧ ε ≤ τ / 20 ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {W₁ W₂ F₀ : Finset G} {r₀ : ℕ} {s : ℝ},
        S₀ ≤ s → W₁.Nonempty → W₂.Nonempty → 1 ≤ r₀ →
        (W₁.card : ℝ) ≤ s ^ a₁ → (W₂.card : ℝ) ≤ s ^ a₂ →
        ∃ (F_D : Finset G) (r_D : ℕ),
          F₀ ⊆ F_D ∧ r₀ ≤ r_D ∧
          ((F_D \ F₀).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
          (r_D : ℝ) ≤ (F₀.card : ℝ) + s ^ (2 * a₁ + 2) * (r₀ : ℝ) ∧
          ∀ {W₁' W₂' S : Finset G} {E : Finset (G × G)},
            W₁' ⊆ W₁ → W₂' ⊆ W₂ → E ⊆ W₁' ×ˢ W₂' →
            (∀ w₁ ∈ W₁', (W₁'.filter fun u =>
              u - w₁ ∈ ballOn F_D (10 * r_D)).card ≤
              Nat.floor (s ^ (3 * ε))) →
            (∀ w₂ ∈ W₂', (W₂'.filter fun v =>
              v - w₂ ∈ ballOn F_D (10 * r_D)).card ≤
              Nat.floor (s ^ (3 * ε))) →
            s ^ (-ε) * (W₁.card : ℝ) * (W₂.card : ℝ) ≤ (E.card : ℝ) →
            (S.card : ℝ) ≤ s ^ (-τ) * (W₁.card : ℝ) * (W₂.card : ℝ) →
            ¬ (∀ e ∈ E, ∃ z ∈ S, e.1 + e.2 - z ∈ ballOn F₀ r₀) := by
  let a₁' : ℝ := a₁ / 0.95
  let a₂' : ℝ := a₂ / 0.95
  have ha₁' : 1 ≤ a₁' := by dsimp only [a₁']; rw [one_le_div (by norm_num)]; linarith
  have ha₂' : 1 ≤ a₂' := by dsimp only [a₂']; rw [one_le_div (by norm_num)]; linarith
  obtain ⟨K₀, hK₀2, hthm43⟩ := two_ary_stationary_contradiction a₁' a₂' ha₁' ha₂'
  let k := tree2K a₁' a₂'
  let L := tree2Height a₁' a₂'
  let εL := tree2Eps a₁' a₂'
  let C₀ := tree2C0 a₁' a₂'
  let R_max : ℕ := 4 * 2 ^ L
  have hk2 : 2 ≤ k := tree2K_ge_two a₁' a₂'
  have hεL_pos : 0 < εL := tree2Eps_pos a₁' a₂'
  have hC₀_ge1 : 1 ≤ C₀ := tree2C0_ge_one a₁' a₂'
  let ε : ℝ := min (τ / 20) (0.95 * εL / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le_τ : ε ≤ τ / 20 := min_le_left _ _
  have hε_le_L : ε ≤ 0.95 * εL / 4 := min_le_right _ _
  -- Mark constant for `exists_two_alphabet_insertion_ball`.
  let C_ball : ℝ :=
    ((R_max +
      1 : ℕ) : ℝ) ^ 4 *
      (64 * (3 : ℝ) ^ R_max * C₀ * (3 + 4 * (R_max : ℝ) * (max a₁ a₂ + 2) / Real.log 2))
  have hCball_pos : 0 < C_ball := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [C_ball]; positivity
  -- Choose `S₀` large enough for all polynomial/rpow comparisons.
  let B_big : ℝ := max (max (K₀ : ℝ) 4)
    (max (200 * C_ball) (max (16 * (R_max : ℝ) + 4) (4 * (k : ℝ))))
  let exp_min : ℝ := min (0.005 : ℝ) (min (0.95 * εL / 4) (τ / 2))
  have hexp_pos : 0 < exp_min := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let S₀ : ℝ := max (Real.exp 2) (Real.exp ((Real.log (B_big + 2) + 2) / exp_min) + 2)
  have hS₀_ge2 : 2 ≤ S₀ := by
    have hconst_le : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact hconst_le.trans (le_max_left _ _)
  refine ⟨ε, S₀, hε_pos, hS₀_ge2, hε_le_τ, ?_⟩
  intro G _ _ W₁ W₂ F₀ r₀ s hs hW₁ hW₂ hr₀ hW₁_le hW₂_le
  classical
  have hs_exp2 : Real.exp 2 ≤ s := (le_max_left _ _).trans hs
  have hs_pos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs_exp2
  have hs_ge2 : 2 ≤ s := hS₀_ge2.trans hs
  have hs_ge1 : 1 ≤ s := by linarith
  have hlog_s_ge2 : 2 ≤ Real.log s := by
    have h := Real.log_le_log (Real.exp_pos 2) hs_exp2
    rwa [Real.log_exp] at h
  have hlog_s_pos : 0 < Real.log s := by linarith
  have hrpow_big : ∀ α : ℝ, exp_min ≤ α → B_big + 2 ≤ s ^ α := by
    intro α hα
    have hexplog_le : Real.exp ((Real.log (B_big + 2) + 2) / exp_min) ≤ s := by
      have := (le_max_right (Real.exp 2) _).trans hs; linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hexplog_le
    rw [Real.log_exp] at hlog
    have hBpos : 0 < B_big + 2 := by dsimp only [B_big]; positivity
    have hmul : Real.log (B_big + 2) + 2 ≤ α * Real.log s := by
      have hexp' := mul_le_mul_of_nonneg_left hlog hexp_pos.le
      rw [mul_div_cancel₀ _ hexp_pos.ne'] at hexp'
      exact hexp'.trans (mul_le_mul_of_nonneg_right hα hlog_s_pos.le)
    rw [Real.rpow_def_of_pos hs_pos]
    calc B_big + 2 = Real.exp (Real.log (B_big + 2)) := (Real.exp_log hBpos).symm
      _ ≤ Real.exp (Real.log s * α) := Real.exp_le_exp.mpr (by linarith)
  let K : ℕ := Nat.ceil (s ^ (0.95 : ℝ))
  have hK_ge_rpow : s ^ (0.95 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * s ^ (0.95 : ℝ) := by
    have hpow' := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs_pos (0.95 : ℝ)).le
    have hs_one : (1 : ℝ) ≤ s ^ (0.95 : ℝ) := Real.one_le_rpow hs_ge1 (by norm_num)
    dsimp only [K]; linarith
  have hK_ge_K0 : K₀ ≤ K := by
    have hK₀_le : (K₀ : ℝ) ≤ s ^ (0.95 : ℝ) :=
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (by linarith : B_big ≤
        B_big + 2)).trans
        (hrpow_big 0.95 (by dsimp only [exp_min]; exact (min_le_left _ _).trans (by norm_num)))
    exact_mod_cast hK₀_le.trans hK_ge_rpow
  have hK1 : 1 ≤ K := by omega
  -- Build the single universal ball `(F_D, r_D)` via `exists_two_alphabet_insertion_ball`.
  obtain ⟨F_D, r_D, hFsub, hr_le_2, hFD_card, hrD_le, hD_cap⟩ :=
    exists_two_alphabet_insertion_ball (W₁ - W₁) W₁ W₂ F₀ (r₀ := 2 * r₀) (K := K)
      (R_max := R_max) (rad_mult := R_max) (C₀ := C₀) hW₁ hW₂ (by omega) hK1 hC₀_ge1
  have hr₀_le_rD : r₀ ≤ r_D := by omega
  -- Verify mark bound `(F_D \ F₀).card ≤ s^0.96` and radius bound `r_D ≤ F₀.card + s^(2
  -- a₁ + 2) * r₀`.
  have hmax_W : max (W₁.card : ℝ) (W₂.card : ℝ) ≤ s ^ (max a₁ a₂) :=
    max_le
      (hW₁_le.trans (Real.rpow_le_rpow_of_exponent_le hs_ge1 (le_max_left _ _)))
      (hW₂_le.trans (Real.rpow_le_rpow_of_exponent_le hs_ge1 (le_max_right _ _)))
  have hlogW : Real.log (2 * max (W₁.card : ℝ) (W₂.card : ℝ)) ≤
      (max a₁ a₂ + 2) * Real.log s := by
    have hmax_pos : (0 : ℝ) < max (W₁.card : ℝ) (W₂.card : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)) (le_max_left _ _)
    have hlog' := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hmax_pos)
      (mul_le_mul_of_nonneg_left hmax_W (by norm_num : (0 : ℝ) ≤ 2))
    have hlog2 : Real.log 2 ≤ 2 * Real.log s := by
      have hlog'' := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hs_ge2
      linarith only [hlog'', hlog_s_pos]
    calc Real.log (2 * max (W₁.card : ℝ) (W₂.card : ℝ))
        ≤ Real.log (2 * s ^ (max a₁ a₂)) := hlog'
      _ = Real.log 2 + Real.log (s ^ (max a₁ a₂)) :=
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hs_pos _).ne'
      _ = Real.log 2 + max a₁ a₂ * Real.log s := by rw [Real.log_rpow hs_pos]
      _ ≤ (max a₁ a₂ + 2) * Real.log s := by linarith only [hlog2]
  have hFD_le : ((F_D \ F₀).card : ℝ) ≤ s ^ (0.96 : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogs_le : Real.log s ≤ 200 * s ^ (0.005 : ℝ) := by
      have hlog' := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs_pos (0.005 : ℝ))
      rw [Real.log_rpow hs_pos] at hlog'; linarith only [hlog']
    have hconst_le : 3 + 2 * (K : ℝ) * (R_max : ℝ) *
        Real.log (2 * max (W₁.card : ℝ) (W₂.card : ℝ)) / Real.log 2 ≤
        (3 + 4 * (R_max : ℝ) * (max a₁ a₂ + 2) / Real.log 2) *
          (s ^ (0.95 : ℝ) * Real.log s) := by
      have hks : (1 : ℝ) ≤ s ^ (0.95 : ℝ) * Real.log s := by
        have hs_one : (1 : ℝ) ≤ s ^ (0.95 : ℝ) := Real.one_le_rpow hs_ge1 (by norm_num)
        nlinarith only [hs_one, hlog_s_ge2]
      have hnum : 2 * (K : ℝ) * (R_max : ℝ) *
          Real.log (2 * max (W₁.card : ℝ) (W₂.card : ℝ)) ≤
          4 * (R_max : ℝ) * (max a₁ a₂ + 2) * (s ^ (0.95 : ℝ) * Real.log s) := by
        have hrm_nn : (0 : ℝ) ≤ (R_max : ℝ) := Nat.cast_nonneg _
        have hmax1 : (1 : ℝ) ≤ max (W₁.card : ℝ) (W₂.card : ℝ) :=
          le_trans (by exact_mod_cast Finset.card_pos.mpr hW₁) (le_max_left _ _)
        calc 2 * (K : ℝ) * (R_max : ℝ) * Real.log (2 * max (W₁.card : ℝ) (W₂.card : ℝ))
            ≤ 2 * (2 * s ^ (0.95 : ℝ)) * (R_max : ℝ) * ((max a₁ a₂ + 2) * Real.log s) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hrm_nn)
                hlogW (Real.log_nonneg (by linarith only [hmax1])) (by positivity)
          _ = 4 * (R_max : ℝ) * (max a₁ a₂ + 2) * (s ^ (0.95 : ℝ) * Real.log s) := by ring
      have hdiv := div_le_div_of_nonneg_right hnum hlog2_pos.le
      have hring : 4 * (R_max : ℝ) * (max a₁ a₂ + 2) * (s ^ (0.95 : ℝ) * Real.log s) /
          Real.log 2 =
          (4 * (R_max : ℝ) * (max a₁ a₂ + 2) / Real.log 2) *
            (s ^ (0.95 : ℝ) * Real.log s) := by ring
      rw [hring] at hdiv
      linarith only [hks, hdiv]
    have hC_step : ((F_D \ F₀).card : ℝ) ≤ C_ball * (s ^ (0.95 : ℝ) * Real.log s) := by
      refine hFD_card.trans ?_
      have hfac_nn : 0 ≤ ((R_max + 1 : ℕ) : ℝ) ^ 4 * (64 * (3 : ℝ) ^ R_max * C₀) := by
          positivity
      calc ((R_max + 1 : ℕ) : ℝ) ^ 4 * (64 * (3 : ℝ) ^ R_max * C₀ * _)
          = (((R_max + 1 : ℕ) : ℝ) ^ 4 * (64 * (3 : ℝ) ^ R_max * C₀)) * _ := by ring
        _ ≤ (((R_max + 1 : ℕ) : ℝ) ^ 4 * (64 * (3 : ℝ) ^ R_max * C₀)) *
              ((3 + 4 * (R_max : ℝ) * (max a₁ a₂ + 2) / Real.log 2) *
                (s ^ (0.95 : ℝ) * Real.log s)) :=
            mul_le_mul_of_nonneg_left hconst_le hfac_nn
        _ = C_ball * (s ^ (0.95 : ℝ) * Real.log s) := by dsimp only [C_ball]; ring
    have hC_big : 200 * C_ball ≤ s ^ (0.005 : ℝ) := by
      have hC_le : 200 * C_ball ≤ B_big :=
        (le_max_left _ _).trans (le_max_right _ _)
      exact hC_le.trans ((by linarith only : B_big ≤ B_big + 2).trans
        (hrpow_big 0.005 (min_le_left _ _)))
    calc ((F_D \ F₀).card : ℝ) ≤ C_ball * (s ^ (0.95 : ℝ) * (200 * s ^ (0.005 : ℝ))) :=
          hC_step.trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogs_le (by positivity))
            hCball_pos.le)
      _ = (200 * C_ball) * (s ^ (0.95 : ℝ) * s ^ (0.005 : ℝ)) := by ring
      _ ≤ s ^ (0.005 : ℝ) * (s ^ (0.95 : ℝ) * s ^ (0.005 : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_big (by positivity)
      _ = s ^ (0.96 : ℝ) := by rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]; norm_num
  have hrD_bound : (r_D : ℝ) ≤ (F₀.card : ℝ) + s ^ (2 * a₁ + 2) * (r₀ : ℝ) := by
    have hFD_tot : (F_D.card : ℝ) ≤ (F₀.card : ℝ) + s ^ (0.96 : ℝ) := by
      have hcardF_eq : F_D.card = F₀.card + (F_D \ F₀).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hFsub]
      have h1R : (F_D.card : ℝ) = (F₀.card : ℝ) + ((F_D \ F₀).card : ℝ) := by
          exact_mod_cast hcardF_eq
      linarith only [h1R, hFD_le]
    have hdiff_card : ((W₁ - W₁).card : ℝ) ≤ s ^ (2 * a₁) := by
      have hcardW₁_le : ((W₁ - W₁).card : ℝ) ≤ (W₁.card : ℝ) * (W₁.card : ℝ) := by
        exact_mod_cast Finset.card_sub_le
      calc ((W₁ - W₁).card : ℝ) ≤ (W₁.card : ℝ) * (W₁.card : ℝ) := hcardW₁_le
        _ ≤ s ^ a₁ * s ^ a₁ :=
            mul_le_mul hW₁_le hW₁_le (Nat.cast_nonneg _) (by positivity)
        _ = s ^ (2 * a₁) := by rw [← Real.rpow_add hs_pos]; congr 1; ring
    have hrD_R : (r_D : ℝ) ≤
        (F_D.card : ℝ) + 4 * ((W₁ - W₁).card : ℝ) * (R_max : ℝ) * (r₀ : ℝ) +
        2 * (r₀ : ℝ) := by
      have h : (r_D : ℝ) ≤
          ((F_D.card + 2 * (W₁ - W₁).card * R_max * (2 * r₀) + 2 * r₀ : ℕ) : ℝ) := by
        exact_mod_cast hrD_le
      push_cast at h; linarith only [h]
    have hRmax_le : 4 * (R_max : ℝ) + 3 ≤ s ^ (2 : ℝ) := by
      have hB_le : B_big + 2 ≤ s ^ (2 : ℝ) :=
        hrpow_big 2 (by dsimp only [exp_min]; exact (min_le_left _ _).trans (by norm_num))
      have hR_le : 16 * (R_max : ℝ) + 4 ≤ B_big :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hrm_nn : (0 : ℝ) ≤ (R_max : ℝ) := Nat.cast_nonneg _
      linarith only [hB_le, hR_le, hrm_nn]
    have hr0_ge1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
    have hs096 : s ^ (0.96 : ℝ) ≤ s ^ (2 * a₁) * (r₀ : ℝ) := by
      have hs_le : s ^ (0.96 : ℝ) ≤ s ^ (2 * a₁) :=
        Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith only [ha₁])
      nlinarith only [hs_le, hr0_ge1, Real.rpow_pos_of_pos hs_pos (2 * a₁)]
    have hs2a1 : (1 : ℝ) ≤ s ^ (2 * a₁) := Real.one_le_rpow hs_ge1 (by linarith only [ha₁])
    have h4mul : 4 * ((W₁ - W₁).card : ℝ) * (R_max : ℝ) * (r₀ : ℝ) ≤
        4 * s ^ (2 * a₁) * (R_max : ℝ) * (r₀ : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff_card (by norm_num)) (Nat.cast_nonneg R_max))
        (Nat.cast_nonneg r₀)
    have h2r0 : 2 * (r₀ : ℝ) ≤ 2 * (s ^ (2 * a₁) * (r₀ : ℝ)) := by
      nlinarith only [hs2a1, hr0_ge1]
    have hmul_R : (4 * (R_max : ℝ) + 3) * (s ^ (2 * a₁) * (r₀ : ℝ)) ≤
        s ^ (2 : ℝ) * (s ^ (2 * a₁) * (r₀ : ℝ)) :=
      mul_le_mul_of_nonneg_right hRmax_le (by positivity)
    calc (r_D : ℝ) ≤
        (F₀.card : ℝ) + s ^ (0.96 : ℝ) + 4 * s ^ (2 * a₁) * (R_max : ℝ) * (r₀ : ℝ) +
            2 * (r₀ : ℝ) := by linarith only [hrD_R, hFD_tot, h4mul]
      _ ≤ (F₀.card : ℝ) + (4 * (R_max : ℝ) + 3) * (s ^ (2 * a₁) * (r₀ : ℝ)) := by
          linarith only [hs096, h2r0]
      _ ≤ (F₀.card : ℝ) + s ^ (2 : ℝ) * (s ^ (2 * a₁) * (r₀ : ℝ)) := by
          linarith only [hmul_R]
      _ = (F₀.card : ℝ) + s ^ (2 * a₁ + 2) * (r₀ : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add hs_pos]; congr 3; ring
  refine ⟨F_D, r_D, hFsub, hr₀_le_rD, hFD_le, hrD_bound, ?_⟩
  intro W₁' W₂' S E hW1' hW2' hEsub hnb1 hnb2 hE_ge hS_le hcovS
  -- Apply `greedy_k_tuple_extract` on `(W₁', W₂', E)` with `ballOn F_D r_D`.
  have hball_sub : ballOn F₀ r₀ ⊆ ballOn F_D r_D := ballOn_mono hFsub hr₀_le_rD
  have hnb1' : ∀ w₁ ∈ W₁', (W₁'.filter fun u => u - w₁ ∈ ballOn F_D r_D).card ≤
      Nat.floor (s ^ (3 * ε)) := fun w₁ hw₁ =>
    (Finset.card_le_card fun u hu => by
      obtain ⟨huW, hdiff⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨huW, ballOn_mono Subset.rfl (by omega) hdiff⟩).trans
      (hnb1 w₁ hw₁)
  have hnb2' : ∀ w₂ ∈ W₂', (W₂'.filter fun v =>
      v - w₂ ∈ ballOn F_D (3 * r_D)).card ≤
      Nat.floor (s ^ (3 * ε)) := fun w₂ hw₂ =>
    (Finset.card_le_card fun v hv => by
      obtain ⟨hvW, hdiff⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvW, ballOn_mono Subset.rfl (by omega) hdiff⟩).trans
      (hnb2 w₂ hw₂)
  obtain ⟨E'', π, hE''_sub, hE_card_le, hπerr, hπsep⟩ :=
    greedy_k_tuple_extract (by omega : 1 ≤ k) hEsub hball_sub hcovS hnb1' hnb2'
  -- Bound the discarded edges `≤ (1/2) * s^(-ε) * |W₁| * |W₂|`.
  have hdisc_le :
      (((k - 1) * Nat.floor (s ^ (3 * ε)) * Nat.floor (s ^ (3 * ε)) * S.card : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * s ^ (-ε) * (W₁.card : ℝ) * (W₂.card : ℝ) := by
    have hfl : (Nat.floor (s ^ (3 * ε)) : ℝ) ≤ s ^ (3 * ε) := Nat.floor_le (by positivity)
    have hWprod_nn : (0 : ℝ) ≤ (W₁.card : ℝ) * (W₂.card : ℝ) := by positivity
    have htau : (k : ℝ) * s ^ (6 * ε - τ) ≤ (1 / 2 : ℝ) * s ^ (-ε) := by
      have hexp : τ / 2 ≤ τ - 7 * ε := by linarith
      have hbig : 2 * (k : ℝ) ≤ s ^ (τ - 7 * ε) := by
        have hk_le' : 4 * (k : ℝ) ≤ B_big :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        have hB_le : B_big + 2 ≤ s ^ (τ - 7 * ε) :=
          hrpow_big (τ -
            7 * ε) (by
            dsimp only [exp_min]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans hexp)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hbig (Real.rpow_pos_of_pos hs_pos (6 * ε - τ)).le
      rw [← Real.rpow_add hs_pos, show τ - 7 * ε + (6 * ε - τ) = -ε by ring] at hmul
      linarith
    have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    push_cast
    calc ((k - 1 : ℕ) : ℝ) * (Nat.floor (s ^ (3 * ε)) : ℝ) *
        (Nat.floor (s ^ (3 * ε)) : ℝ) * (S.card : ℝ)
        ≤ (k : ℝ) * s ^ (3 * ε) * s ^ (3 * ε) *
          (s ^ (-τ) * (W₁.card : ℝ) * (W₂.card : ℝ)) := by
          refine mul_le_mul
            (mul_le_mul (mul_le_mul hk_le hfl (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            hfl (Nat.cast_nonneg _) (by positivity)) hS_le (Nat.cast_nonneg _) (by positivity)
      _ = (k : ℝ) * (s ^ (3 * ε) * s ^ (3 * ε) * s ^ (-τ)) *
          ((W₁.card : ℝ) * (W₂.card : ℝ)) := by ring
      _ = ((k : ℝ) * s ^ (6 * ε - τ)) * ((W₁.card : ℝ) * (W₂.card : ℝ)) := by
          rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]; congr 3; ring
      _ ≤ ((1 / 2 : ℝ) * s ^ (-ε)) * ((W₁.card : ℝ) * (W₂.card : ℝ)) :=
          mul_le_mul_of_nonneg_right htau hWprod_nn
      _ = (1 / 2 : ℝ) * s ^ (-ε) * (W₁.card : ℝ) * (W₂.card : ℝ) := by ring
  have hE''_ge : (1 / 2 : ℝ) * s ^ (-ε) * (W₁.card : ℝ) * (W₂.card : ℝ) ≤
      (E''.card : ℝ) := by
    have hE_R : (E.card : ℝ) ≤ (E''.card : ℝ) +
        (((k - 1) * Nat.floor (s ^ (3 * ε)) * Nat.floor (s ^ (3 * ε)) * S.card : ℕ) : ℝ) := by
      exact_mod_cast hE_card_le
    linarith
  have hW1pos : (0 : ℝ) < (W₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁)
  have hW2pos : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂)
  have hE''_ne : E''.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (E''.card : ℝ) := lt_of_lt_of_le (by positivity) hE''_ge
    exact_mod_cast this
  have hE''_subW : E'' ⊆ W₁ ×ˢ W₂ :=
    hE''_sub.trans (hEsub.trans (Finset.product_subset_product hW1' hW2'))
  -- Check `W₁, W₂` bounds and density `ρ ≥ K^(-εL)` for `two_ary_stationary_contradiction`.
  have hW₁_K : (W₁.card : ℝ) ≤ (K : ℝ) ^ (a₁' + 0.01) := by
    have hs_eq : s ^ a₁ = (s ^ (0.95 : ℝ)) ^ a₁' := by
      rw [← Real.rpow_mul hs_pos.le]; congr 1; dsimp only [a₁']; field_simp
    calc (W₁.card : ℝ) ≤ (s ^ (0.95 : ℝ)) ^ a₁' := hs_eq ▸ hW₁_le
      _ ≤ (K : ℝ) ^ a₁' := Real.rpow_le_rpow (by positivity) hK_ge_rpow (by linarith)
      _ ≤ (K : ℝ) ^ (a₁' + 0.01) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK1) (by linarith)
  have hW₂_K : (W₂.card : ℝ) ≤ (K : ℝ) ^ (a₂' + 0.01) := by
    have hs_eq : s ^ a₂ = (s ^ (0.95 : ℝ)) ^ a₂' := by
      rw [← Real.rpow_mul hs_pos.le]; congr 1; dsimp only [a₂']; field_simp
    calc (W₂.card : ℝ) ≤ (s ^ (0.95 : ℝ)) ^ a₂' := hs_eq ▸ hW₂_le
      _ ≤ (K : ℝ) ^ a₂' := Real.rpow_le_rpow (by positivity) hK_ge_rpow (by linarith)
      _ ≤ (K : ℝ) ^ (a₂' + 0.01) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK1) (by linarith)
  have hρ_ge : (K : ℝ) ^ (-εL) ≤ (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)) :=
      by
    have hs_le : (1 / 2 : ℝ) * s ^ (-ε) ≤
        (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hW1pos hW2pos)]; linarith
    have hK_pow : (K : ℝ) ^ (-εL) ≤ s ^ (-(0.95 * εL)) := by
      have hpow' := Real.rpow_le_rpow (by positivity) hK_ge_rpow hεL_pos.le
      rw [← Real.rpow_mul hs_pos.le] at hpow'
      have hpow := (inv_le_inv₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < K)) _)
        (Real.rpow_pos_of_pos hs_pos _)).mpr hpow'
      rw [← Real.rpow_neg (by positivity), ← Real.rpow_neg hs_pos.le] at hpow
      exact hpow
    have hs_half : s ^ (-(0.95 * εL)) ≤ (1 / 2 : ℝ) * s ^ (-ε) := by
      have hconst_le' : (2 : ℝ) ≤ s ^ (0.95 * εL - ε) := by
        have hBnn : 0 ≤ B_big := by dsimp only [B_big]; positivity
        have hb : (2 : ℝ) ≤ B_big + 2 := by linarith only [hBnn]
        have hex : exp_min ≤ 0.95 * εL - ε := by
          have : exp_min ≤ 0.95 * εL / 4 := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        exact hb.trans (hrpow_big _ hex)
      have hmul := mul_le_mul_of_nonneg_right hconst_le' (Real.rpow_pos_of_pos hs_pos (-(0.95 *
        εL))).le
      rw [← Real.rpow_add hs_pos, show 0.95 * εL - ε + -(0.95 * εL) = -ε by ring] at hmul
      linarith
    exact (hK_pow.trans hs_half).trans hs_le
  -- Apply the binary tree contradiction.
  exact hthm43 hK_ge_K0 hW₁ hW₂ hE''_ne hE''_subW hW₁_K hW₂_K hρ_ge
    (fun n₁p n₂p n₁m n₂m hsum z hz hwit => by
      have hr_eq : R_max * (2 * r₀) = 4 * 2 ^ tree2Height a₁' a₂' * (2 * r₀) := rfl
      exact hD_cap n₁p n₂p n₁m n₂m hsum z hz (by simpa [R_max, L, C₀, hr_eq] using hwit))
    π hπerr hπsep

/-- Monotonicity of `PackingHalted` under ball enlargements within budget. -/
lemma packingHalted_mono {R F F' : Finset G} {r r' M M' R_m R_m' : ℕ} {θ θ' : ℝ}
    (h : PackingHalted R F r M R_m θ)
    (hM : (F' \ F).card + M' ≤ M) (hR : R_m' * r' ≤ R_m * r) (hθ : θ ≤ θ') :
    PackingHalted R F' r' M' R_m' θ' := by
  intro F_new hFnew
  let F_add : Finset G := (F' \ F) ∪ F_new
  have hFadd_card : F_add.card ≤ M :=
    (Finset.card_union_le _ _).trans (by omega)
  have hsub_F : F' ∪ F_new ⊆ F ∪ F_add := by
    intro x hx
    rcases Finset.mem_union.mp hx with hleft | hright
    · by_cases hxF : x ∈ F
      · exact Finset.mem_union_left _ hxF
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hleft, hxF⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hright)
  have hsub_filt :
      (R.filter fun x =>
        ∃ y ∈ R, y ≠ x ∧ x - y ∈ ballOn (F' ∪ F_new) (R_m' * r')) ⊆
      (R.filter fun x => ∃ y ∈ R, y ≠ x ∧ x - y ∈ ballOn (F ∪ F_add) (R_m * r)) :=
        by
    intro x hx
    obtain ⟨hxR, y, hyR, hyx, hdiff⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxR, y, hyR, hyx, ballOn_mono hsub_F hR hdiff⟩
  have hcard : ((R.filter fun x => ∃ y ∈ R, y ≠ x ∧
        x - y ∈ ballOn (F' ∪ F_new) (R_m' * r')).card : ℝ) ≤
      ((R.filter fun x => ∃ y ∈ R, y ≠ x ∧
        x - y ∈ ballOn (F ∪ F_add) (R_m * r)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_filt
  exact hcard.trans ((h F_add hFadd_card).trans
    (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)))

/-- Elementary comparison `C * exp (c * (log s)^(3/5)) ≤ s ^ α` for large `s`. -/
lemma mul_exp_s0_le_rpow {C c α s : ℝ} (hα : 0 < α)
    (hs : Real.exp ((max 2 ((Real.log (max C 1) + c + 1) / α)) ^ 5) ≤ s) :
    C * Real.exp (c * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ α := by
  let U : ℝ := max 2 ((Real.log (max C 1) + c + 1) / α)
  have hU2 : 2 ≤ U := le_max_left _ _
  have hU_pos : 0 < U := by linarith
  have hs_pos : 0 < s := (Real.exp_pos _).trans_le hs
  have hlogs : U ^ 5 ≤ Real.log s := by
    have h := Real.log_le_log (Real.exp_pos _) hs
    rwa [Real.log_exp] at h
  have hlogs_ge1 : 1 ≤ Real.log s := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ U)).trans hlogs
  let u : ℝ := (Real.log s) ^ ((1 : ℝ) / 5)
  have hu5 : u ^ 5 = Real.log s := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hu3 : u ^ 3 = (Real.log s) ^ ((3 : ℝ) / 5) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hu_ge : U ≤ u :=
    le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (Real.rpow_nonneg (by linarith) _)
      (hu5 ▸ hlogs)
  have hu_ge2 : 2 ≤ u := hU2.trans hu_ge
  have hC_le : C ≤ Real.exp (Real.log (max C 1)) := by
    rw [Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_right C 1))]
    exact le_max_left C 1
  have hU_bd : (Real.log (max C 1) + c + 1) / α ≤ u := (le_max_right _ _).trans hu_ge
  have hαu : Real.log (max C 1) + c + 1 ≤ α * u := by
    have := (div_le_iff₀ hα).mp hU_bd; linarith
  have hlogC_nn : 0 ≤ Real.log (max C 1) := Real.log_nonneg (le_max_right C 1)
  have hu3_ge1 : 1 ≤ u ^ 3 := one_le_pow₀ (by linarith)
  have hu4_ge : u ^ 3 ≤ u ^ 4 := by nlinarith
  have hu5_ge : u ^ 4 ≤ u ^ 5 := by nlinarith
  have hexp_le : Real.log (max C 1) + c * u ^ 3 ≤ α * u ^ 5 := by
    have hlogmax_le : (Real.log (max C 1) + c) * u ^ 3 ≤ (α * u) * u ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hα_le : α * u ^ 4 ≤ α * u ^ 5 := mul_le_mul_of_nonneg_left hu5_ge hα.le
    nlinarith
  rw [Real.rpow_def_of_pos hs_pos]
  calc C * Real.exp (c * (Real.log s) ^ ((3 : ℝ) / 5))
      ≤ Real.exp (Real.log (max C 1)) * Real.exp (c * u ^ 3) := by
        rw [← hu3]; exact mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
    _ = Real.exp (Real.log (max C 1) + c * u ^ 3) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (Real.log s * α) := Real.exp_le_exp.mpr (by rw [← hu5]; linarith)

end OrbitEstimate

end TripleSums
