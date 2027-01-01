/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.OneCoordinate

/-!
We combine the estimates for one, two and three occupied coordinates into a single covering
alternative. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [DecidableEq G] in
/-- Sum of `a_k - b_k` over `Fin 3` equals `(a 0 + a 1 + a 2) - (b 0 + b 1 + b 2)` via
`tripleCoord`. -/
private lemma sub_triple_coords_eq (ω z : G × G × G) (k : Fin 3) :
    (ω.1 + ω.2.1 + ω.2.2) - (z.1 + z.2.1 + z.2.2) =
      (ω.1 + ω.2.1 + ω.2.2) -
        (tripleCoord k z + tripleCoord (otherCoords k).1 z + tripleCoord (otherCoords k).2 z) := by
  rw [tripleCoord_sum_eq k z]

/-- A subset of `Fin 3` of cardinality `1` gives an explicit element `k` and the remaining two
elements are `(otherCoords k).1, (otherCoords k).2`. -/
private lemma otherCoords_not_mem_singleton (k : Fin 3) :
    (otherCoords k).1 ∉ ({k} : Finset (Fin 3)) ∧
    (otherCoords k).2 ∉ ({k} : Finset (Fin 3)) := by
  fin_cases k <;> decide

/-- A subset `I ⊆ Fin 3` of cardinality `2` is `Finset.univ.erase k` for a unique `k ∉ I`, and
`(otherCoords k).1, (otherCoords k).2` both belong to `I`. -/
private lemma exists_missing_of_card_two {I : Finset (Fin 3)} (hI : I.card = 2) :
    ∃ k : Fin 3, k ∉ I ∧ (otherCoords k).1 ∈ I ∧ (otherCoords k).2 ∈ I := by
  have hcomp : (Finset.univ \ I).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    rw [Finset.card_univ, Fintype.card_fin] at hsum; omega
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcomp
  have hk_not : k ∉ I := by
    have hm : k ∈ Finset.univ \ I := hk_eq ▸ Finset.mem_singleton_self k
    exact (Finset.mem_sdiff.mp hm).2
  have hmem : ∀ j : Fin 3, j ≠ k → j ∈ I := by
    intro j hjk
    by_contra hj
    have hm : j ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hk_eq, Finset.mem_singleton] at hm
    exact hjk hm
  refine ⟨k, hk_not, hmem _ ?_, hmem _ ?_⟩ <;> (fin_cases k <;> decide)

omit [AddCommGroup G] [DecidableEq G] in
/-- If two triples agree on `tripleCoord k`, `tripleCoord (otherCoords k).1`, and `tripleCoord
(otherCoords k).2`, they are equal. -/
private lemma triple_eq_of_coord_and_others {k : Fin 3} {u v : G × G × G}
    (hcoord : tripleCoord k u = tripleCoord k v)
    (hfst : tripleCoord (otherCoords k).1 u = tripleCoord (otherCoords k).1 v)
    (hsnd : tripleCoord (otherCoords k).2 u = tripleCoord (otherCoords k).2 v) :
    u = v := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  fin_cases k <;> simp only [tripleCoord, otherCoords] at hcoord hfst hsnd <;>
    exact Prod.ext (by assumption) (Prod.ext (by assumption) (by assumption))

omit [AddCommGroup G] in
/-- Counting bound: if `z : W → R^3` is at most `6`-to-`1` and `z` maps a coordinate `k` into
`rest` and the other two into `R`, then each fibre `tripleCoord k (z ω) = z₀` has size at most
`6 * |R|^2`. -/
private lemma card_filter_zcoord_le {W : Finset (G × G × G)} {R : Finset G}
    {z : G × G × G →
      G × G × G} (hzR : ∀ ω ∈ W, (z ω).1 ∈ R ∧ (z ω).2.1 ∈ R ∧ (z ω).2.2 ∈ R)
    (hz6 : ∀ t : G × G × G, (W.filter fun ω => z ω = t).card ≤ 6) (k : Fin 3) (z₀ : G) :
    (W.filter fun ω => tripleCoord k (z ω) = z₀).card ≤ 6 * R.card ^ 2 := by
  let F := W.filter fun ω => tripleCoord k (z ω) = z₀
  let T : Finset (G × G × G) :=
    (R ×ˢ R).image fun p =>
      match k with
      | 0 => (z₀, p.1, p.2)
      | 1 => (p.1, z₀, p.2)
      | 2 => (p.1, p.2, z₀)
  have hmaps : ∀ ω ∈ F, z ω ∈ T := by
    intro ω hω
    obtain ⟨hωW, hk⟩ := Finset.mem_filter.mp hω
    have hR := hzR ω hωW
    rcases hz : z ω with ⟨a, b, c⟩
    rw [hz] at hk hR
    refine Finset.mem_image.mpr ?_
    fin_cases k
    · exact ⟨(b, c), Finset.mem_product.mpr ⟨hR.2.1, hR.2.2⟩,
        by simpa [tripleCoord] using hk.symm⟩
    · exact ⟨(a, c), Finset.mem_product.mpr ⟨hR.1, hR.2.2⟩,
        by simpa [tripleCoord] using hk.symm⟩
    · exact ⟨(a, b), Finset.mem_product.mpr ⟨hR.1, hR.2.1⟩,
        by simpa [tripleCoord] using hk.symm⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := z) (s := F) (t := T) hmaps
  calc F.card = ∑ t ∈ T, (F.filter fun ω => z ω = t).card := hfib
    _ ≤ ∑ _t ∈ T, 6 := Finset.sum_le_sum fun t _ =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
          (hz6 t)
    _ = 6 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 6 * (R ×ˢ R).card := Nat.mul_le_mul_left 6 Finset.card_image_le
    _ = 6 * R.card ^ 2 := by rw [Finset.card_product, sq]

omit [AddCommGroup G] in
/-- Counting bound for `j = 1`: if `z` is at most `6`-to-`1` on `W_S` and the other two
coordinates of `z ω` lie in `rest`, then the subset of `ω ∈ W_S` whose `k`-th coordinate lies
in a bad set `B` has cardinality at most `6 * |B| * |rest|^2`. -/
private lemma card_filter_zcoord_mem_le {W_S : Finset (G × G × G)} {B rest : Finset G}
    {z : G × G × G → G × G × G} {k : Fin 3}
    (hz_bad : ∀ ω ∈ W_S,
      tripleCoord (otherCoords k).1 (z ω) ∈ rest ∧
      tripleCoord (otherCoords k).2 (z ω) ∈ rest)
    (hz6 : ∀ t : G × G × G, (W_S.filter fun ω => z ω = t).card ≤ 6) :
    (W_S.filter fun ω => tripleCoord k (z ω) ∈ B).card ≤ 6 * B.card * rest.card ^ 2 := by
  let F := W_S.filter fun ω => tripleCoord k (z ω) ∈ B
  let T : Finset (G × G × G) :=
    (B ×ˢ (rest ×ˢ rest)).image fun p =>
      match k with
      | 0 => (p.1, p.2.1, p.2.2)
      | 1 => (p.2.1, p.1, p.2.2)
      | 2 => (p.2.1, p.2.2, p.1)
  have hmaps : ∀ ω ∈ F, z ω ∈ T := by
    intro ω hω
    obtain ⟨hωW, hkB⟩ := Finset.mem_filter.mp hω
    have hbound := hz_bad ω hωW
    rcases hz : z ω with ⟨a, b, c⟩
    rw [hz] at hkB hbound
    refine Finset.mem_image.mpr ?_
    fin_cases k
    · exact ⟨(a, (b, c)),
        Finset.mem_product.mpr ⟨hkB, Finset.mem_product.mpr hbound⟩, rfl⟩
    · exact ⟨(b, (a, c)),
        Finset.mem_product.mpr ⟨hkB, Finset.mem_product.mpr hbound⟩, rfl⟩
    · exact ⟨(c, (a, b)),
        Finset.mem_product.mpr ⟨hkB, Finset.mem_product.mpr hbound⟩, rfl⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := z) (s := F) (t := T) hmaps
  calc F.card = ∑ t ∈ T, (F.filter fun ω => z ω = t).card := hfib
    _ ≤ ∑ _t ∈ T, 6 := Finset.sum_le_sum fun t _ =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
          (hz6 t)
    _ = 6 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 6 * (B ×ˢ (rest ×ˢ rest)).card := Nat.mul_le_mul_left 6 Finset.card_image_le
    _ = 6 * B.card * rest.card ^ 2 := by
        simp only [Finset.card_product, sq]; ring

/-- Pigeonhole over the `7` nonempty subsets of `Fin 3`: every `W` whose exit mask `mask ω` is
nonempty has a nonempty subset `I ⊆ Fin 3` carried by at least `|W| / 7` elements of `W`. -/
private lemma exists_nonempty_mask_fibre {Ω : Type*} (W : Finset Ω)
    (mask : Ω → Finset (Fin 3)) (hne : ∀ ω ∈ W, (mask ω).Nonempty) :
    ∃ I : Finset (Fin 3), I.Nonempty ∧
      (W.card : ℝ) / 7 ≤ ((W.filter fun ω => mask ω = I).card : ℝ) := by
  let NonemptySub := (Finset.univ : Finset (Finset (Fin 3))).filter Finset.Nonempty
  have hcard7 : NonemptySub.card = 7 := by decide
  have hmaps : ∀ ω ∈ W, mask ω ∈ NonemptySub := fun ω hω =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne ω hω⟩
  by_contra hlt; push Not at hlt
  have hfib := Finset.card_eq_sum_card_fiberwise (f := mask) (s := W) (t := NonemptySub) hmaps
  have hne7 : NonemptySub.Nonempty := Finset.card_pos.mp (by omega)
  have hsum : (W.card : ℝ) < (W.card : ℝ) := by
    calc (W.card : ℝ) = ∑ I ∈ NonemptySub, ((W.filter fun ω => mask ω = I).card : ℝ) := by
          exact_mod_cast hfib
      _ < ∑ _I ∈ NonemptySub, ((W.card : ℝ) / 7) :=
          Finset.sum_lt_sum_of_nonempty hne7 fun I hI => hlt I (Finset.mem_filter.mp hI).2
      _ = (NonemptySub.card : ℝ) * ((W.card : ℝ) / 7) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (W.card : ℝ) := by rw [hcard7]; push_cast; ring
  exact lt_irrefl _ hsum

end

section

/-- Given a `c_W`-dense set `W ⊆ rest^3` and an at-most-`6`-to-`1`
partner map `z : W → R^3 \ rest^3` with sum error in `B_{radius}(marks)` where:
- `R \ R_S` is `2 * B_{r_S}(F_S)`-separated and covered by `letters + letters + B_{r_S}(F_S)`, and
- `R_S \ rest` is covered by `letters + letters + B_{radius}(marks)`,
either:
1. a constant fraction `(c_W / 1000000) * |rest|` of `rest` lies in
   `letters + letters + B_{r_A}(F_A)`, or
2. (`j = 1` structural outcome) on a `(c_W / 32256)`-dense subset `W₃ ⊆ W` with a `≤
12`-to-`1`
   map `(c₁, c₂, z₂, z₃)` into `letters^2 × rest^2`, two coordinates `x_{i₁} - c₁` and
   `x_{i₂} - c₂` are covered by alphabets `S₁, S₂` of size `≤ s^(1 + α_out)` modulo
   `B_{r_A}(F_A)`. -/
theorem occupied_coordinate_alternative (c_W c_rel α_out : ℝ)
    (hcW : 0 < c_W) (hcrel : 0 < c_rel) (hα_out : 0 < α_out) (hα_out_ub : α_out ≤ 1 / 100) :
    ∃ (α_in C_rad S₀ : ℝ), 0 < α_in ∧ α_in ≤ α_out / 2 ∧ 12 ≤ C_rad ∧
      2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R R_S rest letters F₀ F_S marks :
          Finset G} {r₀ r_S radius M_mark M_rad : ℕ} {θ s : ℝ},
        S₀ ≤ s → R_S.Nonempty → rest.Nonempty → R_S ⊆ R → rest ⊆ R_S →
          (0 : G) ∈ letters →
        F₀ ⊆ F_S → F_S ⊆ marks → 1 ≤ r₀ → r₀ ≤ r_S → r_S ≤ radius →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
        (R.card : ℝ) ≤ 2 * s ^ (2 : ℝ) →
        s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R_S.card : ℝ) →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
        c_rel * (R_S.card : ℝ) ≤ (rest.card : ℝ) →
        (letters.card : ℝ) ≤ s ^ (1 + α_in) →
        (marks.card : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
        s * Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (M_mark : ℝ) →
        Real.exp ((Real.log s) ^ 2 / 10) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        (∀ x ∈ R \ R_S, ∀ y ∈ R \ R_S, x - y ∈ ballOn F_S (2 * r_S) → x = y) →
        (∀ x ∈ R \ R_S, x ∈ letters + letters + ballOn F_S r_S) →
        (∀ x ∈ R_S \ rest, x ∈ letters + letters + ballOn marks radius) →
        ∀ {W : Finset (G × G × G)} (z : G × G × G → G × G × G),
          (∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest) →
          c_W * (rest.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
          (∀ ω ∈ W, (z ω).1 ∈ R ∧ (z ω).2.1 ∈ R ∧ (z ω).2.2 ∈ R) →
          (∀ ω ∈ W, (z ω).1 ∉ rest ∨ (z ω).2.1 ∉ rest ∨ (z ω).2.2 ∉ rest) →
          (∀ ω ∈ W, (ω.1 + ω.2.1 + ω.2.2) - ((z ω).1 + (z ω).2.1 + (z ω).2.2) ∈
            ballOn marks radius) →
          (∀ t : G × G × G, (W.filter fun ω => z ω = t).card ≤ 6) →
          (∃ (F_A : Finset G) (r_A : ℕ) (captured : Finset G),
            marks ⊆ F_A ∧ radius ≤ r_A ∧
            ((F_A \ marks).card : ℝ) ≤ s ^ (0.98 : ℝ) ∧
            (r_A : ℝ) ≤ s ^ C_rad * (radius : ℝ) ∧
            captured ⊆ rest ∧
            (c_W / 1000000) * (rest.card : ℝ) ≤ (captured.card : ℝ) ∧
            ∀ x ∈ captured, x ∈ letters + letters + ballOn F_A r_A) ∨
          (∃ (i₁ i₂ i₃ : Fin 3) (W₃ : Finset (G × G × G)) (S₁ S₂ F_A :
            Finset G) (r_A : ℕ)
              (firstLetter nextLetter nextPoint lastPoint : G × G × G → G),
            i₁ ≠ i₂ ∧ i₃ = thirdCoord i₁ i₂ ∧
            W₃ ⊆ W ∧ (c_W / 32256) * (rest.card : ℝ) ^ 3 ≤ (W₃.card : ℝ) ∧
            marks ⊆ F_A ∧ radius ≤ r_A ∧
            ((F_A \ marks).card : ℝ) ≤ s ^ (0.98 : ℝ) ∧
            (r_A : ℝ) ≤ s ^ C_rad * (radius : ℝ) ∧
            (S₁.card : ℝ) ≤ s ^ (1 + α_out) ∧ (S₂.card : ℝ) ≤ s ^ (1 + α_out) ∧
            (∀ ω ∈ W₃, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
              nextPoint ω ∈ rest ∧ lastPoint ω ∈ rest) ∧
            (∀ ω ∈
              W₃, (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
                lastPoint ω) ∈
              ballOn marks (2 * radius)) ∧
            (∀ a b c d : G,
              (W₃.filter fun t =>
                firstLetter t = a ∧ nextLetter t = b ∧ nextPoint t = c ∧ lastPoint t =
                  d).card ≤ 12) ∧
            (∀ ω ∈ W₃,
              tripleCoord i₁ ω - firstLetter ω ∈ S₁ + ballOn F_A r_A ∧
              tripleCoord i₂ ω - nextLetter ω ∈ S₂ + ballOn F_A r_A)) := by
  obtain ⟨S_j3, hSj3_2, hj3⟩ := cover_three_coordinates (c_W / 7) (by positivity)
  obtain ⟨S_j2, hSj2_2, hj2⟩ := cover_two_coordinates (c_W / 7) (by positivity)
  obtain ⟨α_j1, C_j1, S_j1, hαj1_pos, hαj1_half, hCj1_1, hSj1_2, hj1⟩ :=
    cover_or_split (c_W / 14) c_rel α_out (by positivity) hcrel hα_out hα_out_ub
  let α_in : ℝ := min α_j1 (1 / 1000)
  have hαin_pos : 0 < α_in := lt_min hαj1_pos (by norm_num)
  have hαin_half : α_in ≤ α_out / 2 := (min_le_left _ _).trans hαj1_half
  let C_rad : ℝ := max C_j1 12
  have hCrad_12 : 12 ≤ C_rad := le_max_right _ _
  let B_θ : ℝ := max (1 / c_rel) (max (7000000 / (c_W * c_rel)) (84 / (c_W * c_rel)))
  have hBθ_pos : 0 < B_θ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let L_exp : ℝ := max 1000 (max ((Real.log (max B_θ 1) + 1) ^ 2)
    (max ((max 2 ((Real.log (1 / c_rel + 2) + 1002 + 1) / (0.01 : ℝ))) ^ 5)
      ((max 2 ((Real.log (2 : ℝ) + 20 + 1) / (0.03 : ℝ))) ^ 5)))
  let L_tot : ℝ := max L_exp (max (Real.log S_j3) (max (Real.log S_j2) (Real.log S_j1)))
  let S₀ : ℝ := Real.exp L_tot
  have hS₀_ge2 : 2 ≤ S₀ := by
    have hconst_le' : (2 : ℝ) ≤ L_tot :=
      (by norm_num : (2 : ℝ) ≤ 1000).trans ((le_max_left _ _).trans (le_max_left _ _))
    have := Real.add_one_le_exp L_tot; dsimp only [S₀]; linarith
  refine ⟨α_in, C_rad, S₀, hαin_pos, hαin_half, hCrad_12, hS₀_ge2, ?_⟩
  intro G _ _ R R_S rest letters F₀ F_S marks r₀ r_S radius M_mark M_rad θ s
    hs hRSne hRne hRSR hRbadS hV0 hF0S hFScur hr0 hr0S hrScur hPack hR_ub hRS_ge hRS_le
    hRrel hVle hFcur_le hFcur_bud hMmark hMrad hθ hRS_sep hRS_cov hRbad_cov
    W z hWsub hWdens hzR hz_out hsumW hz6
  classical
  have hs2 : 2 ≤ s := hS₀_ge2.trans hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hrcur1 : 1 ≤ radius := (hr0.trans hr0S).trans hrScur
  have hF0cur : F₀ ⊆ marks := hF0S.trans hFScur
  have hr0cur : r₀ ≤ radius := hr0S.trans hrScur
  have hlogs_ge : L_tot ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs1000 : 1000 ≤ Real.log s :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hlogs_ge)
  have hlogs_pos : 0 < Real.log s := by linarith
  have hs_j3 : S_j3 ≤ s := by
    have hlogS_le : Real.log S_j3 ≤ Real.log s :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hlogs_ge)
    exact (Real.log_le_log_iff (by linarith) hs0).mp hlogS_le
  have hs_j2 : S_j2 ≤ s := by
    have hlogS_le : Real.log S_j2 ≤ Real.log s :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hlogs_ge)
    exact (Real.log_le_log_iff (by linarith) hs0).mp hlogS_le
  have hs_j1 : S_j1 ≤ s := by
    have hlogS_le : Real.log S_j1 ≤ Real.log s :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hlogs_ge)
    exact (Real.log_le_log_iff (by linarith) hs0).mp hlogS_le
  -- Key asymptotic inequalities for `s ≥ S₀`.
  have hcrowded_le : (rest.card : ℝ) ≤ s ^ (2 : ℝ) :=
    (by exact_mod_cast Finset.card_le_card hRbadS : (rest.card : ℝ) ≤
      (R_S.card : ℝ)).trans hRS_le
  have hVle_1001 : (letters.card : ℝ) ≤ s ^ (1.001 : ℝ) :=
    hVle.trans (Real.rpow_le_rpow_of_exponent_le hs1.le
      (by have : α_in ≤ 1 / 1000 := min_le_right _ _; linarith))
  have hVle_j1 : (letters.card : ℝ) ≤ s ^ (1 + α_j1) :=
    hVle.trans (Real.rpow_le_rpow_of_exponent_le hs1.le
      (by have : α_in ≤ α_j1 := min_le_left _ _; linarith))
  have hlogs_35_le : (Real.log s) ^ ((3 : ℝ) / 5) ≤ Real.log s := by
    have hlogs_one : 1 ≤ Real.log s := by linarith
    calc (Real.log s) ^ ((3 : ℝ) / 5) ≤ (Real.log s) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlogs_one (by norm_num)
      _ = Real.log s := Real.rpow_one _
  have hlogs_25_ge : ∀ A : ℝ, (max 2 A) ^ 5 ≤ Real.log s →
      A * (Real.log s) ^ ((3 : ℝ) / 5) ≤ Real.log s := by
    intro A hA
    have hpos : 0 < max 2 A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hmax_le : max 2 A ≤ (Real.log s) ^ ((1 : ℝ) / 5) := by
      have hmax_le' : (max 2 A) ^ (5 : ℝ) ≤ (Real.log s) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; exact_mod_cast hA
      calc max 2 A = ((max 2 A) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_mul hpos.le]; norm_num
        _ ≤ ((Real.log s) ^ (1 : ℝ)) ^ ((1 : ℝ) / 5) :=
            Real.rpow_le_rpow (by positivity) hmax_le' (by norm_num)
        _ = (Real.log s) ^ ((1 : ℝ) / 5) := by rw [Real.rpow_one]
    have hlogs_le : (Real.log s) ^ ((1 : ℝ) / 5) ≤ (Real.log s) ^ ((2 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc A * (Real.log s) ^ ((3 : ℝ) / 5)
        ≤ max 2 A * (Real.log s) ^ ((3 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ (Real.log s) ^ ((2 : ℝ) / 5) * (Real.log s) ^ ((3 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right (hmax_le.trans hlogs_le) (by positivity)
      _ = Real.log s := by rw [← Real.rpow_add hlogs_pos]; norm_num
  -- `θ * B_θ ≤ 1` (since `B_θ ≤ exp((log s)^(3/5))` and `θ ≤ exp(-2 (log s)^(3/5))`).
  have hBθ_exp : B_θ ≤ Real.exp ((Real.log s) ^ ((3 : ℝ) / 5)) := by
    have hlogmax_le' : (Real.log (max B_θ 1) + 1) ^ 2 ≤ Real.log s :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hlogs_ge)
    have hnn : 0 ≤ Real.log (max B_θ 1) + 1 := by
      have : 0 ≤ Real.log (max B_θ 1) := Real.log_nonneg (le_max_right _ _)
      linarith
    have hlogmax_le : Real.log (max B_θ 1) + 1 ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt hnn hlogs_pos.le).mpr hlogmax_le'
    have hlogs_le' : (Real.log s) ^ ((1 : ℝ) / 2) ≤ (Real.log s) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc B_θ ≤ max B_θ 1 := le_max_left _ _
      _ = Real.exp (Real.log (max B_θ 1)) :=
          (Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).symm
      _ ≤ Real.exp ((Real.log s) ^ ((3 : ℝ) / 5)) := Real.exp_le_exp.mpr (by linarith)
  have hθB_le1 : θ * B_θ ≤ 1 := by
    calc θ * B_θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) *
          Real.exp ((Real.log s) ^ ((3 : ℝ) / 5)) :=
          mul_le_mul hθ hBθ_exp hBθ_pos.le (Real.exp_pos _).le
      _ = Real.exp (-(Real.log s) ^ ((3 : ℝ) / 5)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (by linarith [Real.rpow_pos_of_pos hlogs_pos (3 / 5 : ℝ)])
      _ = 1 := Real.exp_zero
  -- Extract `c₁, c₂ ∈ letters` for every `y ∈ R \ rest` (using `(F_S,
  -- r_S)` on `R \ R_S` and
  -- `(marks, radius)` on `R_S \ rest`).
  have hex_rep : ∀ y : G, y ∈ R \ rest →
      ∃ c₁ c₂ : G, c₁ ∈ letters ∧ c₂ ∈ letters ∧
        (y ∈ R \ R_S → y - (c₁ + c₂) ∈ ballOn F_S r_S) ∧
        y - (c₁ + c₂) ∈ ballOn marks radius := by
    intro y hy
    obtain ⟨hyR, hyNotBad⟩ := Finset.mem_sdiff.mp hy
    by_cases hyS : y ∈ R_S
    · obtain ⟨u, hu, e, he, hsum⟩ :=
        Finset.mem_add.mp (hRbad_cov y (Finset.mem_sdiff.mpr ⟨hyS, hyNotBad⟩))
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.mp hu
      refine ⟨c₁, c₂, hc₁, hc₂, fun h => absurd hyS (Finset.mem_sdiff.mp h).2, ?_⟩
      rwa [show y - (c₁ + c₂) = e by rw [← hsum]; abel]
    · obtain ⟨u, hu, e, he, hsum⟩ :=
        Finset.mem_add.mp (hRS_cov y (Finset.mem_sdiff.mpr ⟨hyR, hyS⟩))
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.mp hu
      have heS : y - (c₁ + c₂) ∈ ballOn F_S r_S := by
        rwa [show y - (c₁ + c₂) = e by rw [← hsum]; abel]
      exact ⟨c₁, c₂, hc₁, hc₂, fun _ => heS, ballOn_mono hFScur hrScur heS⟩
  let repC₁ (y : G) : G := if h : y ∈ R \ rest then (hex_rep y h).choose else 0
  let repC₂ (y : G) : G := if h : y ∈ R \ rest then (hex_rep y h).choose_spec.choose else 0
  have hrep_spec : ∀ y ∈ R \ rest,
      repC₁ y ∈ letters ∧ repC₂ y ∈ letters ∧
      (y ∈ R \ R_S → y - (repC₁ y + repC₂ y) ∈ ballOn F_S r_S) ∧
      y - (repC₁ y + repC₂ y) ∈ ballOn marks radius := by
    intro y hy
    simp only [repC₁, repC₂, dite_eq_left hy]
    exact (hex_rep y hy).choose_spec.choose_spec
  -- Partition `W` over the `7` nonempty exit-coordinate masks `I ⊆ Fin 3`.
  let mask (ω : G × G × G) : Finset (Fin 3) :=
    Finset.univ.filter fun k : Fin 3 => tripleCoord k (z ω) ∉ rest
  have hmask_ne : ∀ ω ∈ W, (mask ω).Nonempty := by
    intro ω hω
    rcases hz_out ω hω with hWISpec | hconst_le' | hlogmax_le
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWISpec⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconst_le'⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlogmax_le⟩⟩
  obtain ⟨I, hIne, hWI_ge'⟩ := exists_nonempty_mask_fibre W mask hmask_ne
  let W_I := W.filter fun ω => mask ω = I
  have hWI_sub : W_I ⊆ W := Finset.filter_subset _ _
  have hWI_ge : (c_W / 7) * (rest.card : ℝ) ^ 3 ≤ (W_I.card : ℝ) := by
    have hcardc_le : (c_W / 7) * (rest.card : ℝ) ^ 3 ≤ (W.card : ℝ) / 7 := by
      have := div_le_div_of_nonneg_right hWdens (by norm_num : (0 : ℝ) ≤ 7)
      linarith only [this]
    exact hcardc_le.trans hWI_ge'
  have hWI_coord : ∀ ω ∈ W_I, ∀ k : Fin 3,
      (k ∈ I → tripleCoord k (z ω) ∈ R \ rest) ∧
      (k ∉ I → tripleCoord k (z ω) ∈ rest) := by
    intro ω hω k
    obtain ⟨hωW, hmeq⟩ := Finset.mem_filter.mp hω
    have hR := tripleCoord_mem (hzR ω hωW) k
    have hm : k ∈ I ↔ tripleCoord k (z ω) ∉ rest := by
      rw [← hmeq]; simp [mask]
    exact ⟨fun hk => Finset.mem_sdiff.mpr ⟨hR, hm.mp hk⟩,
      fun hk => by_contra fun hnb => hk (hm.mpr hnb)⟩
  have hI_ge1 : 1 ≤ I.card := Finset.card_pos.mpr hIne
  have hI_le3 : I.card ≤ 3 := (Finset.card_le_univ I).trans (by simp)
  let coverOrSplit : Prop :=
    (∃ (F_A : Finset G) (r_A : ℕ) (captured : Finset G),
      marks ⊆ F_A ∧ radius ≤ r_A ∧
      ((F_A \ marks).card : ℝ) ≤ s ^ (0.98 : ℝ) ∧
      (r_A : ℝ) ≤ s ^ C_rad * (radius : ℝ) ∧
      captured ⊆ rest ∧
      (c_W / 1000000) * (rest.card : ℝ) ≤ (captured.card : ℝ) ∧
      ∀ x ∈ captured, x ∈ letters + letters + ballOn F_A r_A) ∨
    (∃ (i₁ i₂ i₃ : Fin 3) (W₃ : Finset (G × G × G)) (S₁ S₂ F_A :
      Finset G) (r_A : ℕ)
        (firstLetter nextLetter nextPoint lastPoint : G × G × G → G),
      i₁ ≠ i₂ ∧ i₃ = thirdCoord i₁ i₂ ∧
      W₃ ⊆ W ∧ (c_W / 32256) * (rest.card : ℝ) ^ 3 ≤ (W₃.card : ℝ) ∧
      marks ⊆ F_A ∧ radius ≤ r_A ∧
      ((F_A \ marks).card : ℝ) ≤ s ^ (0.98 : ℝ) ∧
      (r_A : ℝ) ≤ s ^ C_rad * (radius : ℝ) ∧
      (S₁.card : ℝ) ≤ s ^ (1 + α_out) ∧ (S₂.card : ℝ) ≤ s ^ (1 + α_out) ∧
      (∀ ω ∈ W₃, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
        nextPoint ω ∈ rest ∧ lastPoint ω ∈ rest) ∧
      (∀ ω ∈
        W₃, (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
          lastPoint ω) ∈
        ballOn marks (2 * radius)) ∧
      (∀ a b c d : G,
        (W₃.filter fun t =>
          firstLetter t = a ∧ nextLetter t = b ∧ nextPoint t = c ∧ lastPoint t =
            d).card ≤ 12) ∧
      (∀ ω ∈ W₃,
        tripleCoord i₁ ω - firstLetter ω ∈ S₁ + ballOn F_A r_A ∧
        tripleCoord i₂ ω - nextLetter ω ∈ S₂ + ballOn F_A r_A))
  have oneExit (hIc : I.card = 1) : coverOrSplit := by
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hIc
    let k₁ := (otherCoords k).1
    let k₂ := (otherCoords k).2
    have hk_out := otherCoords_not_mem_singleton k
    let firstLetter (ω : G × G × G) : G := repC₁ (tripleCoord k (z ω))
    let nextLetter (ω : G × G × G) : G := repC₂ (tripleCoord k (z ω))
    let nextPoint (ω : G × G × G) : G := tripleCoord k₁ (z ω)
    let lastPoint (ω : G × G × G) : G := tripleCoord k₂ (z ω)
    -- Non-isolated points of `R_S` at `2 B_{radius}(marks)`.
    let B_noniso := R_S.filter fun x =>
      ∃ y ∈ R_S, y ≠ x ∧ x - y ∈ ballOn marks (2 * radius)
    have hB_card : (B_noniso.card : ℝ) ≤ θ * (R_S.card : ℝ) := by
      have hFdiff_nat : (marks \ F₀).card ≤ M_mark := by
        have hcardmarks_le : ((marks \ F₀).card : ℝ) ≤ (M_mark : ℝ) := by
          linarith only [hFcur_bud, Nat.cast_nonneg (α := ℝ) M_mark]
        exact_mod_cast hcardmarks_le
      have h2rc : 2 * radius ≤ M_rad * r₀ := by
        have h2e : (2 : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 10) := by
          have : (2 : ℝ) ≤ (Real.log s) ^ 2 / 10 := by nlinarith only [hlogs1000]
          have := Real.add_one_le_exp ((Real.log s) ^ 2 / 10); linarith
        have hradius_le : (2 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) :=
          (mul_le_mul_of_nonneg_right h2e (Nat.cast_nonneg _)).trans hMrad
        exact_mod_cast hradius_le
      have hsub : B_noniso ⊆ R_S.filter fun x =>
          ∃ y ∈ R_S, y ≠ x ∧
            x - y ∈ ballOn (F₀ ∪ (marks \ F₀)) (M_rad * r₀) := by
        intro x hx
        obtain ⟨hxS, y, hyS, hne', hdiff⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hxS, y, hyS, hne', ?_⟩
        rw [Finset.union_sdiff_of_subset hF0cur]
        exact ballOn_mono Subset.rfl h2rc hdiff
      exact (by exact_mod_cast Finset.card_le_card hsub : (B_noniso.card : ℝ) ≤ _).trans
        (hPack (marks \ F₀) hFdiff_nat)
    let W_iso := W_I.filter fun ω => tripleCoord k (z ω) ∉ B_noniso
    have hWiso_sub : W_iso ⊆ W_I := Finset.filter_subset _ _
    have hWiso_ge : (c_W / 14) * (rest.card : ℝ) ^ 3 ≤ (W_iso.card : ℝ) := by
      have hbad_le : ((W_I.filter fun ω => tripleCoord k (z ω) ∈ B_noniso).card : ℝ) ≤
          6 * (B_noniso.card : ℝ) * (rest.card : ℝ) ^ 2 := by
        have hcard := card_filter_zcoord_mem_le (W_S := W_I) (B := B_noniso) (rest := rest) (z := z)
          (k := k)
          (fun ω hω =>
            ⟨(hWI_coord ω hω k₁).2 hk_out.1, (hWI_coord ω hω k₂).2 hk_out.2⟩)
          (fun t => (Finset.card_le_card (Finset.filter_subset_filter _ hWI_sub)).trans (hz6 t))
        exact_mod_cast hcard
      have h6θ : 6 * θ * (R_S.card : ℝ) ≤ (c_W / 14) * (rest.card : ℝ) := by
        have hc_le : 84 / (c_W * c_rel) ≤ B_θ := (le_max_right _ _).trans (le_max_right _ _)
        have hθ84 : θ * (84 / (c_W * c_rel)) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hc_le (by
            have : (0 : ℝ) ≤ (B_noniso.card : ℝ) := Nat.cast_nonneg _
            have hRSpos : (0 : ℝ) < (R_S.card : ℝ) :=
                Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
            nlinarith only [this, hB_card, hRSpos])).trans hθB_le1
        have hmul : 6 * θ ≤ (c_W / 14) * c_rel := by
          have hconst_le' :=
              mul_le_mul_of_nonneg_right hθ84 (by positivity : (0 : ℝ) ≤ c_W * c_rel / 14)
          have hθ_eq : θ * (84 / (c_W * c_rel)) * (c_W * c_rel / 14) = 6 * θ := by
            field_simp [hcW.ne', hcrel.ne']; ring
          linarith only [hconst_le', hθ_eq]
        calc 6 * θ * (R_S.card : ℝ) ≤ ((c_W / 14) * c_rel) * (R_S.card : ℝ) :=
              mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
          _ = (c_W / 14) * (c_rel * (R_S.card : ℝ)) := by ring
          _ ≤ (c_W / 14) * (rest.card : ℝ) := mul_le_mul_of_nonneg_left hRrel (by positivity)
      have hdrop : ((W_I.filter fun ω => tripleCoord k (z ω) ∈ B_noniso).card : ℝ) ≤
          (c_W / 14) * (rest.card : ℝ) ^ 3 := by
        calc _ ≤ 6 * (B_noniso.card : ℝ) * (rest.card : ℝ) ^ 2 := hbad_le
          _ ≤ 6 * (θ * (R_S.card : ℝ)) * (rest.card : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_card (by norm_num))
                (sq_nonneg _)
          _ = (6 * θ * (R_S.card : ℝ)) * (rest.card : ℝ) ^ 2 := by ring
          _ ≤ ((c_W / 14) * (rest.card : ℝ)) * (rest.card : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h6θ (sq_nonneg _)
          _ = (c_W / 14) * (rest.card : ℝ) ^ 3 := by ring
      have hsplit : (W_I.filter fun ω => tripleCoord k (z ω) ∈ B_noniso).card + W_iso.card =
          W_I.card := Finset.card_filter_add_card_filter_not _
      have hsplitR : ((W_I.filter fun ω => tripleCoord k (z ω) ∈ B_noniso).card : ℝ) +
          (W_iso.card : ℝ) = (W_I.card : ℝ) := by exact_mod_cast hsplit
      linarith only [hWI_ge, hdrop, hsplitR]
    -- Fibre bound `≤ 12` on `W_iso`: `(c₁, c₂, z₂, z₃)` determines `z₁` up to `≤ 2`
    -- values
    -- (at most `1` in `R \ R_S` and at most `1` in `R_S \ B_noniso`).
    have hfib12 : ∀ a b c d : G,
        (W_iso.filter fun ω =>
          firstLetter ω = a ∧ nextLetter ω = b ∧ nextPoint ω = c ∧
            lastPoint ω = d).card ≤ 12 := by
      intro a b c d
      let F :=
          W_iso.filter fun ω => firstLetter ω = a ∧ nextLetter ω = b ∧ nextPoint ω =
            c ∧ lastPoint ω = d
      let F_out := F.filter fun ω => tripleCoord k (z ω) ∉ R_S
      let F_in := F.filter fun ω => tripleCoord k (z ω) ∈ R_S
      have hF_split : F_in.card + F_out.card = F.card :=
        Finset.card_filter_add_card_filter_not _
      have hFout_le6 : F_out.card ≤ 6 := by
        rcases F_out.eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
        · simp [he]
        · have hsub : F_out ⊆ W.filter fun ω => z ω = z ω₀ := by
            intro ω hω
            obtain ⟨hωF, hnotS⟩ := Finset.mem_filter.mp hω
            obtain ⟨hωiso, ha, hb, hc, hd⟩ := Finset.mem_filter.mp hωF
            obtain ⟨hω₀F, h0notS⟩ := Finset.mem_filter.mp hω₀
            obtain ⟨hω₀iso, ha0, hb0, hc0, hd0⟩ := Finset.mem_filter.mp hω₀F
            have hconst_le' := (hWI_coord ω (hWiso_sub hωiso) k).1 (Finset.mem_singleton_self k)
            have hWISpec :=
              (hWI_coord ω₀ (hWiso_sub hω₀iso) k).1 (Finset.mem_singleton_self k)
            have h1RS : tripleCoord k (z ω) ∈ R \ R_S :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hconst_le').1, hnotS⟩
            have h0RS : tripleCoord k (z ω₀) ∈ R \ R_S :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hWISpec).1, h0notS⟩
            have he1 := (hrep_spec _ hconst_le').2.2.1 h1RS
            have he0 := (hrep_spec _ hWISpec).2.2.1 h0RS
            have hcc : repC₁ (tripleCoord k (z ω)) + repC₂ (tripleCoord k (z ω)) =
                repC₁ (tripleCoord k (z ω₀)) + repC₂ (tripleCoord k (z ω₀)) := by
              change firstLetter ω + nextLetter ω = firstLetter ω₀ + nextLetter ω₀; rw [ha,
                hb, ha0, hb0]
            have hdiff : tripleCoord k (z ω) - tripleCoord k (z ω₀) ∈
                ballOn F_S (2 * r_S) := by
              have hsub' := sub_mem_ballOn he1 he0
              rw [hcc, show (tripleCoord k (z ω) - (repC₁ (tripleCoord k (z ω₀)) +
                  repC₂ (tripleCoord k (z ω₀)))) -
                (tripleCoord k (z ω₀) - (repC₁ (tripleCoord k (z ω₀)) +
                  repC₂ (tripleCoord k (z ω₀)))) =
                tripleCoord k (z ω) - tripleCoord k (z ω₀) by abel, ← two_mul] at hsub'
              exact hsub'
            have hzeq := triple_eq_of_coord_and_others
              (hRS_sep _ h1RS _ h0RS hdiff) (hc.trans hc0.symm) (hd.trans hd0.symm)
            exact Finset.mem_filter.mpr ⟨hWI_sub (hWiso_sub hωiso), hzeq⟩
          exact (Finset.card_le_card hsub).trans (hz6 (z ω₀))
      have hFin_le6 : F_in.card ≤ 6 := by
        rcases F_in.eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
        · simp [he]
        · have hsub : F_in ⊆ W.filter fun ω => z ω = z ω₀ := by
            intro ω hω
            obtain ⟨hωF, hinS⟩ := Finset.mem_filter.mp hω
            obtain ⟨hωiso, ha, hb, hc, hd⟩ := Finset.mem_filter.mp hωF
            obtain ⟨hω₀F, h0inS⟩ := Finset.mem_filter.mp hω₀
            obtain ⟨hω₀iso, ha0, hb0, hc0, hd0⟩ := Finset.mem_filter.mp hω₀F
            have hconst_le' := (hWI_coord ω (hWiso_sub hωiso) k).1 (Finset.mem_singleton_self k)
            have hWISpec :=
              (hWI_coord ω₀ (hWiso_sub hω₀iso) k).1 (Finset.mem_singleton_self k)
            have he1 := (hrep_spec _ hconst_le').2.2.2
            have he0 := (hrep_spec _ hWISpec).2.2.2
            have hcc : repC₁ (tripleCoord k (z ω)) + repC₂ (tripleCoord k (z ω)) =
                repC₁ (tripleCoord k (z ω₀)) + repC₂ (tripleCoord k (z ω₀)) := by
              change firstLetter ω + nextLetter ω = firstLetter ω₀ + nextLetter ω₀; rw [ha,
                hb, ha0, hb0]
            have hdiff : tripleCoord k (z ω) - tripleCoord k (z ω₀) ∈
                ballOn marks (2 * radius) := by
              have hsub' := sub_mem_ballOn he1 he0
              rw [hcc, show (tripleCoord k (z ω) - (repC₁ (tripleCoord k (z ω₀)) +
                  repC₂ (tripleCoord k (z ω₀)))) -
                (tripleCoord k (z ω₀) - (repC₁ (tripleCoord k (z ω₀)) +
                  repC₂ (tripleCoord k (z ω₀)))) =
                tripleCoord k (z ω) - tripleCoord k (z ω₀) by abel, ← two_mul] at hsub'
              exact hsub'
            have hzk_eq : tripleCoord k (z ω) = tripleCoord k (z ω₀) := by
              by_contra hne'
              have hmemB : tripleCoord k (z ω) ∈ B_noniso :=
                Finset.mem_filter.mpr ⟨hinS, tripleCoord k (z ω₀), h0inS, Ne.symm hne',
                  hdiff⟩
              exact (Finset.mem_filter.mp hωiso).2 hmemB
            have hzeq :=
                triple_eq_of_coord_and_others hzk_eq (hc.trans hc0.symm) (hd.trans hd0.symm)
            exact Finset.mem_filter.mpr ⟨hWI_sub (hWiso_sub hωiso), hzeq⟩
          exact (Finset.card_le_card hsub).trans (hz6 (z ω₀))
      change F.card ≤ 12; omega
    have hsum_j1 : ∀ ω ∈ W_iso,
        (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
          lastPoint ω) ∈
          ballOn marks (2 * radius) := by
      intro ω hω
      have hsumWSpec := hsumW ω (hWI_sub (hWiso_sub hω))
      have hlogmax_le :=
          (hrep_spec _ ((hWI_coord ω (hWiso_sub hω) k).1 (Finset.mem_singleton_self k))).2.2.2
      have hadd := add_mem_ballOn hsumWSpec hlogmax_le
      have heq : ((ω.1 + ω.2.1 + ω.2.2) - ((z ω).1 + (z ω).2.1 + (z ω).2.2)) +
          (tripleCoord k (z ω) - (firstLetter ω + nextLetter ω)) =
          (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
            lastPoint ω) := by
        rw [sub_triple_coords_eq ω (z ω) k]; dsimp only [nextPoint, lastPoint, k₁, k₂]; abel
      rw [heq, ← two_mul] at hadd; exact hadd
    have hmem_j1 : ∀ ω ∈ W_iso,
        firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧ nextPoint ω ∈ rest ∧
          lastPoint ω ∈ rest := by
      intro ω hω
      have hr := hrep_spec _ ((hWI_coord ω (hWiso_sub hω) k).1 (Finset.mem_singleton_self k))
      exact ⟨hr.1, hr.2.1, (hWI_coord ω (hWiso_sub hω) k₁).2 hk_out.1,
        (hWI_coord ω (hWiso_sub hω) k₂).2 hk_out.2⟩
    rcases hj1 hs_j1 hRSne hRne hRbadS hV0 hF0cur hr0 hr0cur hPack hRS_ge hRS_le hRrel
        hVle_j1 hFcur_le hFcur_bud hMmark hMrad hθ firstLetter nextLetter nextPoint lastPoint
        (fun ω hω => hWsub ω (hWI_sub (hWiso_sub hω))) hWiso_ge hmem_j1 hsum_j1 hfib12 with
      ⟨F_A, r_A, captured, hFA, hrA, hFAdiff, hrA_le, hRcov_sub, hRcov_ge, hRcov_in⟩ |
      ⟨i₁, i₂, i₃, W₃, S₁, S₂, F_A, r_A, hi12, hi3, hW3sub, hW3ge, hFA, hrA, hFAdiff,
        hrA_le,
        hS1, hS2, hcov3⟩
    · left
      refine ⟨F_A, r_A, captured, hFA, hrA, hFAdiff,
        hrA_le.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hs1.le (le_max_left _ _)) (Nat.cast_nonneg _)),
        hRcov_sub, ?_, hRcov_in⟩
      have hcoef : c_W / 1000000 ≤ c_W / 14 / 144 := by linarith only [hcW]
      exact (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans hRcov_ge
    · right
      refine ⟨i₁, i₂, i₃, W₃, S₁, S₂, F_A, r_A, firstLetter, nextLetter,
        nextPoint, lastPoint, hi12,
        hi3,
        hW3sub.trans (hWiso_sub.trans hWI_sub), by linarith only [hW3ge],
        hFA, hrA, hFAdiff,
        hrA_le.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hs1.le (le_max_left _ _)) (Nat.cast_nonneg _)),
        hS1, hS2, fun ω hω => hmem_j1 ω (hW3sub hω), fun ω hω => hsum_j1 ω (hW3sub hω),
        fun a b c d => (Finset.card_le_card (Finset.filter_subset_filter _ hW3sub)).trans
          (hfib12 a b c d), hcov3⟩
  have twoExits (hIc : I.card = 2) : coverOrSplit := by
    obtain ⟨k, hk_not, hk1_in, hk2_in⟩ := exists_missing_of_card_two hIc
    let c4 (ω : G × G × G) (m : Fin 4) : G :=
      match m with
      | 0 => repC₁ (tripleCoord (otherCoords k).1 (z ω))
      | 1 => repC₂ (tripleCoord (otherCoords k).1 (z ω))
      | 2 => repC₁ (tripleCoord (otherCoords k).2 (z ω))
      | 3 => repC₂ (tripleCoord (otherCoords k).2 (z ω))
    let lastPoint (ω : G × G × G) : G := tripleCoord k (z ω)
    have hRbad_lb : s ^ (1.99 : ℝ) ≤ (rest.card : ℝ) := by
      have hA : (max 2 ((Real.log (1 / c_rel + 2) + 1002 + 1) / (0.01 : ℝ))) ^ 5 ≤ Real.log s :=
        (le_max_left _ _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans
          ((le_max_left _ _).trans hlogs_ge))
      have hconst_le' := hlogs_25_ge _ hA
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 0.01)] at hconst_le'
      have hlogc_le : (Real.log (1 / c_rel + 2) + 1002 + 1) * (Real.log s) ^ ((3 : ℝ) / 5) ≤
          0.01 * Real.log s := by linarith only [hconst_le']
      have h35_ge1 : (1 : ℝ) ≤ (Real.log s) ^ ((3 : ℝ) / 5) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hcrel_inv : Real.log (1 / c_rel) ≤ Real.log (1 / c_rel + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hexp_le : Real.log (1 / c_rel) + 1002 * (Real.log s) ^ ((3 : ℝ) / 5) ≤
          0.01 * Real.log s := by
        have hpos_l : 0 ≤ Real.log (1 / c_rel + 2) :=
            Real.log_nonneg (by linarith [show (0 : ℝ) < 1 / c_rel by positivity])
        nlinarith only [hlogc_le, h35_ge1, hcrel_inv, hpos_l]
      have hmul : s ^ (1.99 : ℝ) * (1 / c_rel) ≤
          s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
        rw [Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hs0,
          ← Real.exp_log (by positivity : (0 : ℝ) < 1 / c_rel),
          ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hexp_le])
      have hmul2 := mul_le_mul_of_nonneg_left (hmul.trans hRS_ge) hcrel.le
      have hsimp : c_rel * (s ^ (1.99 : ℝ) * (1 / c_rel)) = s ^ (1.99 : ℝ) := by
        field_simp [hcrel.ne']
      linarith only [hmul2, hsimp, hRrel]
    have hMmark_97 : s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) := by
      have hA : (max 2 ((Real.log (2 : ℝ) + 20 + 1) / (0.03 : ℝ))) ^ 5 ≤ Real.log s :=
        (le_max_right _ _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans
          ((le_max_left _ _).trans hlogs_ge))
      have hconst_le' := hlogs_25_ge _ hA
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 0.03)] at hconst_le'
      have hlogs_le'' : 20 * (Real.log s) ^ ((3 : ℝ) / 5) ≤ 0.03 * Real.log s := by
        have h35_ge1 : (1 : ℝ) ≤ (Real.log s) ^ ((3 : ℝ) / 5) :=
          Real.one_le_rpow (by linarith) (by norm_num)
        have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
        nlinarith only [hconst_le', h35_ge1, hlog2]
      have hs_le : s ^ (0.97 : ℝ) ≤ s * Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
        calc s ^ (0.97 : ℝ) = Real.exp (Real.log s * 0.97) := Real.rpow_def_of_pos hs0 _
          _ ≤ Real.exp (Real.log s + (-20 * (Real.log s) ^ ((3 : ℝ) / 5))) :=
              Real.exp_le_exp.mpr (by linarith only [hlogs_le''])
          _ = s * Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
              rw [Real.exp_add, Real.exp_log hs0]
      exact hs_le.trans hMmark
    have hMrad_16 : s ^ (16 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) := by
      have hs_le : s ^ (16 : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 10) := by
        rw [Real.rpow_def_of_pos hs0]
        exact Real.exp_le_exp.mpr (by nlinarith only [hlogs1000])
      exact (mul_le_mul_of_nonneg_right hs_le (Nat.cast_nonneg _)).trans hMrad
    have hθ_j2 : θ * (R_S.card : ℝ) ≤ (c_W / 7 / 1000000) * (rest.card : ℝ) := by
      have h7m : 7000000 / (c_W * c_rel) ≤ B_θ := (le_max_left _ _).trans (le_max_right _ _)
      have hθ_nn : 0 ≤ θ := by
        have hcardθ_nn : (0 : ℝ) ≤ θ * (R_S.card : ℝ) :=
            (Nat.cast_nonneg _).trans (hPack ∅ (by simp))
        have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
        nlinarith only [hcardθ_nn, hRSpos]
      have hθ7 : θ * (7000000 / (c_W * c_rel)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left h7m hθ_nn).trans hθB_le1
      have hmul : θ ≤ (c_W / 7 / 1000000) * c_rel := by
        have hconst_le' :=
            mul_le_mul_of_nonneg_right hθ7 (by positivity : (0 : ℝ) ≤ c_W * c_rel / 7000000)
        have hθ_eq : θ * (7000000 / (c_W * c_rel)) * (c_W * c_rel / 7000000) = θ := by
          field_simp [hcW.ne', hcrel.ne']
        linarith only [hconst_le', hθ_eq]
      calc θ * (R_S.card : ℝ) ≤ ((c_W / 7 / 1000000) * c_rel) * (R_S.card : ℝ) :=
            mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
        _ = (c_W / 7 / 1000000) * (c_rel * (R_S.card : ℝ)) := by ring
        _ ≤ (c_W / 7 / 1000000) * (rest.card : ℝ) :=
            mul_le_mul_of_nonneg_left hRrel (by positivity)
    have hz₃_fib : ∀ z₀ ∈ rest,
        ((W_I.filter fun ω => lastPoint ω = z₀).card : ℝ) ≤ 6 * s ^ (4.01 : ℝ) := by
      intro z₀ _
      have hW_eq : (W_I.filter fun ω => lastPoint ω = z₀).card ≤ 6 * R.card ^ 2 :=
        card_filter_zcoord_le (fun ω hω => hzR ω (hWI_sub hω))
          (fun t => (Finset.card_le_card (Finset.filter_subset_filter _ hWI_sub)).trans (hz6 t))
          k z₀
      have hconst_le : (4 : ℝ) ≤ s ^ (0.01 : ℝ) := by
        rw [Real.rpow_def_of_pos hs0]
        have : (4 : ℝ) ≤ Real.log s * 0.01 := by linarith only [hlogs1000]
        have := Real.add_one_le_exp (Real.log s * 0.01); linarith
      calc ((W_I.filter fun ω => lastPoint ω = z₀).card : ℝ)
          ≤ 6 * (R.card : ℝ) ^ 2 := by exact_mod_cast hW_eq
        _ ≤ 6 * (2 * s ^ (2 : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_ub 2) (by norm_num)
        _ = 6 * (4 * s ^ (4 : ℝ)) := by
            have : (s ^ (2 : ℝ)) ^ 2 = s ^ (4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
            rw [mul_pow, this]; ring
        _ ≤ 6 * (s ^ (0.01 : ℝ) * s ^ (4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hconst_le (by
              positivity)) (by norm_num)
        _ = 6 * s ^ (4.01 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    obtain ⟨F₁, r₁, captured, hF₁, hr₁, hF₁diff, hr₁_le, hRcov_sub, hRcov_ge,
        hRcov_in⟩ :=
      hj2 hs_j2 hRSne hRne hRbadS hV0 hF0cur hr0 hr0cur hPack hRbad_lb hcrowded_le hVle_1001
        (hFcur_le.trans (by
          have : (0 : ℝ) ≤ s ^ (2 : ℝ) := Real.rpow_nonneg hs0.le _
          linarith : (1 / 2 : ℝ) * s ^ (2 : ℝ) ≤ s ^ (2 : ℝ)))
        hFcur_bud hMmark_97 hMrad_16 hθ_j2 c4 lastPoint
        (fun ω hω => hWsub ω (hWI_sub hω)) hWI_ge
        (fun ω hω => by
          have hr1 := hrep_spec _ ((hWI_coord ω hω _).1 hk1_in)
          have hr2 := hrep_spec _ ((hWI_coord ω hω _).1 hk2_in)
          refine ⟨fun m => ?_, (hWI_coord ω hω k).2 hk_not⟩
          fin_cases m
          · exact hr1.1
          · exact hr1.2.1
          · exact hr2.1
          · exact hr2.2.1)
        (fun ω hω => by
          have hsumWSpec := hsumW ω (hWI_sub hω)
          have hconst_le' := (hrep_spec _ ((hWI_coord ω hω _).1 hk1_in)).2.2.2
          have hlogmax_le := (hrep_spec _ ((hWI_coord ω hω _).1 hk2_in)).2.2.2
          have hadd := add_mem_ballOn (add_mem_ballOn hsumWSpec hconst_le') hlogmax_le
          have hsum4 : ∑ m : Fin 4, c4 ω m =
              c4 ω 0 + c4 ω 1 + c4 ω 2 + c4 ω 3 := Fin.sum_univ_four _
          have heq : ((ω.1 + ω.2.1 + ω.2.2) - ((z ω).1 + (z ω).2.1 + (z ω).2.2)) +
              (tripleCoord (otherCoords k).1 (z ω) - (c4 ω 0 + c4 ω 1)) +
              (tripleCoord (otherCoords k).2 (z ω) - (c4 ω 2 + c4 ω 3)) =
              (ω.1 + ω.2.1 + ω.2.2) - ((∑ m : Fin 4, c4 ω m) + lastPoint ω) := by
            rw [hsum4, sub_triple_coords_eq ω (z ω) k]; dsimp only [lastPoint]; abel
          rw [heq, show radius + radius + radius = 3 * radius by omega] at hadd; exact hadd)
        hz₃_fib
    left
    refine ⟨F₁, r₁, captured, hF₁, hr₁,
      hF₁diff.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)),
      hr₁_le.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hCrad_12]))
          (Nat.cast_nonneg _)),
      hRcov_sub, ?_, hRcov_in⟩
    have hcoef : c_W / 1000000 ≤ c_W / 7 / 131072 := by linarith only [hcW]
    exact (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans hRcov_ge
  have threeExits (hIc : I.card = 3) : coverOrSplit := by
    have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hIc)
    let c6 (ω : G × G × G) (m : Fin 6) : G :=
      match m with
      | 0 => repC₁ (z ω).1
      | 1 => repC₂ (z ω).1
      | 2 => repC₁ (z ω).2.1
      | 3 => repC₂ (z ω).2.1
      | 4 => repC₁ (z ω).2.2
      | 5 => repC₂ (z ω).2.2
    obtain ⟨F₁, r₁, captured, hF₁, hr₁, hF₁diff, hr₁_le, hRcov_sub, hRcov_ge,
        hRcov_in⟩ :=
      hj3 hs_j3 hRne hV0 hrcur1 hcrowded_le hVle_1001 c6
        (fun ω hω => hWsub ω (hWI_sub hω)) hWI_ge
        (fun ω hω m => by
          have hWISpec := hrep_spec _ ((hWI_coord ω hω 0).1 (hIuniv ▸ Finset.mem_univ 0))
          have hconst_le' := hrep_spec _ ((hWI_coord ω hω 1).1 (hIuniv ▸ Finset.mem_univ 1))
          have hlogmax_le := hrep_spec _ ((hWI_coord ω hω 2).1 (hIuniv ▸ Finset.mem_univ 2))
          fin_cases m
          · exact hWISpec.1
          · exact hWISpec.2.1
          · exact hconst_le'.1
          · exact hconst_le'.2.1
          · exact hlogmax_le.1
          · exact hlogmax_le.2.1)
        (fun ω hω => by
          have hsumWSpec := hsumW ω (hWI_sub hω)
          have he0 := (hrep_spec _ ((hWI_coord ω hω 0).1 (hIuniv ▸ Finset.mem_univ 0))).2.2.2
          have he1 := (hrep_spec _ ((hWI_coord ω hω 1).1 (hIuniv ▸ Finset.mem_univ 1))).2.2.2
          have he2 := (hrep_spec _ ((hWI_coord ω hω 2).1 (hIuniv ▸ Finset.mem_univ 2))).2.2.2
          dsimp only [tripleCoord] at he0 he1 he2
          have hadd := add_mem_ballOn (add_mem_ballOn (add_mem_ballOn hsumWSpec he0) he1) he2
          have hsum6 : ∑ m : Fin 6, c6 ω m =
              c6 ω 0 + c6 ω 1 + c6 ω 2 + c6 ω 3 + c6 ω 4 + c6 ω 5 := Fin.sum_univ_six _
          have heq : ((ω.1 + ω.2.1 + ω.2.2) - ((z ω).1 + (z ω).2.1 + (z ω).2.2)) +
              ((z ω).1 - (c6 ω 0 + c6 ω 1)) +
              ((z ω).2.1 - (c6 ω 2 + c6 ω 3)) +
              ((z ω).2.2 - (c6 ω 4 + c6 ω 5)) =
              (ω.1 + ω.2.1 + ω.2.2) - ∑ m : Fin 6, c6 ω m := by
            rw [hsum6]; abel
          rw [heq, show radius + radius + radius + radius = 4 *
            radius by omega] at hadd; exact hadd)
    left
    refine ⟨F₁, r₁, captured, hF₁, hr₁,
      hF₁diff.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)),
      hr₁_le.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hs1.le hCrad_12) (Nat.cast_nonneg _)),
      hRcov_sub, ?_, hRcov_in⟩
    have hcoef : c_W / 1000000 ≤ c_W / 7 / 16384 := by linarith only [hcW]
    exact (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans hRcov_ge
  interval_cases hIc : I.card
  · exact oneExit rfl
  · exact twoExits rfl
  · exact threeExits rfl

/-- Repeated capture covering corollary: collapses both outcomes of
`occupied_coordinate_alternative` into a single covering step adding at most `s^(1 + α_out)` to
`letters`, adding at most `s^0.98` marks, multiplying radius by at most `s^C_rad`, and covering
at least `(c_W / 1000000) * |rest|` elements of `rest` by `V_next + V_next + B_{r_A}(F_A)`. -/
theorem cover_of_occupied_coordinates (c_W c_rel α_out : ℝ)
    (hcW : 0 < c_W) (hcrel : 0 < c_rel) (hα_out : 0 < α_out) (hα_out_ub : α_out ≤ 1 / 100) :
    ∃ (α_in C_rad S₀ : ℝ), 0 < α_in ∧ α_in ≤ α_out / 4 ∧ 12 ≤ C_rad ∧
      2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R R_S rest letters F₀ F_S marks :
          Finset G} {r₀ r_S radius M_mark M_rad : ℕ} {θ s : ℝ},
        S₀ ≤ s → R_S.Nonempty → rest.Nonempty → R_S ⊆ R → rest ⊆ R_S →
          (0 : G) ∈ letters →
        F₀ ⊆ F_S → F_S ⊆ marks → 1 ≤ r₀ → r₀ ≤ r_S → r_S ≤ radius →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
        (R.card : ℝ) ≤ 2 * s ^ (2 : ℝ) →
        s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R_S.card : ℝ) →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
        c_rel * (R_S.card : ℝ) ≤ (rest.card : ℝ) →
        (letters.card : ℝ) ≤ s ^ (1 + α_in) →
        (marks.card : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
        s * Real.exp (-20 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (M_mark : ℝ) →
        Real.exp ((Real.log s) ^ 2 / 10) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        (∀ x ∈ R \ R_S, ∀ y ∈ R \ R_S, x - y ∈ ballOn F_S (2 * r_S) → x = y) →
        (∀ x ∈ R \ R_S, x ∈ letters + letters + ballOn F_S r_S) →
        (∀ x ∈ R_S \ rest, x ∈ letters + letters + ballOn marks radius) →
        ∀ {W : Finset (G × G × G)} (z : G × G × G → G × G × G),
          (∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest) →
          c_W * (rest.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
          (∀ ω ∈ W, (z ω).1 ∈ R ∧ (z ω).2.1 ∈ R ∧ (z ω).2.2 ∈ R) →
          (∀ ω ∈ W, (z ω).1 ∉ rest ∨ (z ω).2.1 ∉ rest ∨ (z ω).2.2 ∉ rest) →
          (∀ ω ∈ W, (ω.1 + ω.2.1 + ω.2.2) - ((z ω).1 + (z ω).2.1 + (z ω).2.2) ∈
            ballOn marks radius) →
          (∀ t : G × G × G, (W.filter fun ω => z ω = t).card ≤ 6) →
          ∃ (V_next F_A : Finset G) (r_A : ℕ) (captured : Finset G),
            letters ⊆ V_next ∧ (V_next.card : ℝ) ≤ s ^ (1 + α_out) ∧
            marks ⊆ F_A ∧ radius ≤ r_A ∧
            ((F_A \ marks).card : ℝ) ≤ s ^ (0.98 : ℝ) ∧
            (r_A : ℝ) ≤ s ^ C_rad * (radius : ℝ) ∧
            captured ⊆ rest ∧
            (c_W / 1000000) * (rest.card : ℝ) ≤ (captured.card : ℝ) ∧
            ∀ x ∈ captured, x ∈ V_next + V_next + ballOn F_A r_A := by
  obtain ⟨α_in, C_rad, S₁, hαin_pos, hαin_half, hCrad, hS₁_2, hoccupied⟩ :=
    occupied_coordinate_alternative c_W c_rel (α_out / 2) hcW hcrel (by positivity) (by linarith)
  let S₀ : ℝ := max S₁ (Real.exp (Real.log 2 / (α_out / 2)))
  refine ⟨α_in, C_rad, S₀, hαin_pos, by linarith only [hαin_half], hCrad,
    hS₁_2.trans (le_max_left _ _), ?_⟩
  intro G _ _ R R_S rest letters F₀ F_S marks r₀ r_S radius M_mark M_rad θ s
    hs hRSne hRne hRSR hRbadS hV0 hF0S hFScur hr0 hr0S hrScur hPack hR_ub hRS_ge hRS_le
    hRrel hVle hFcur_le hFcur_bud hMmark hMrad hθ hRS_sep hRS_cov hRbad_cov
    W z hWsub hWdens hzR hz_out hsumW hz6
  classical
  have hs1 : 1 < s := lt_of_lt_of_le (by norm_num) (hS₁_2.trans ((le_max_left _ _).trans hs))
  have hs0 : 0 < s := by linarith
  have h2_rpow : (2 : ℝ) ≤ s ^ (α_out / 2) := by
    have hlog : Real.log 2 / (α_out / 2) ≤ Real.log s := by
      have := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hs)
      rwa [Real.log_exp] at this
    have hmul : Real.log 2 ≤ Real.log s * (α_out / 2) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < α_out / 2)).mp hlog
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log s * (α_out / 2)) := Real.exp_le_exp.mpr hmul
      _ = s ^ (α_out / 2) := (Real.rpow_def_of_pos hs0 _).symm
  rcases hoccupied ((le_max_left _ _).trans hs) hRSne hRne hRSR hRbadS hV0 hF0S hFScur hr0 hr0S
      hrScur hPack hR_ub hRS_ge hRS_le hRrel hVle hFcur_le hFcur_bud hMmark hMrad hθ
      hRS_sep hRS_cov hRbad_cov z hWsub hWdens hzR hz_out hsumW hz6 with
    ⟨F_A, r_A, captured, hFA, hrA, hFAdiff, hrA_le, hRcov_sub, hRcov_ge, hRcov_in⟩ |
    ⟨i₁, i₂, i₃, W₃, S₁', S₂', F_A, r_A, firstLetter, nextLetter, nextPoint,
      lastPoint,
      _, _, hW3sub,
      hW3ge, hFA, hrA,
      hFAdiff, hrA_le, hS1', _, hmem3, _, _, hcov3⟩
  · refine ⟨letters, F_A, r_A, captured, Subset.rfl, ?_, hFA, hrA, hFAdiff, hrA_le,
      hRcov_sub, hRcov_ge, hRcov_in⟩
    exact hVle.trans
      (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hαin_half, hα_out]))
  · let V_next := letters ∪ S₁'
    let captured := W₃.image (tripleCoord i₁)
    have hRcov_sub : captured ⊆ rest := fun x hx => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
      exact tripleCoord_mem (hWsub ω (hW3sub hω)) i₁
    have hRcov_ge : (c_W / 1000000) * (rest.card : ℝ) ≤ (captured.card : ℝ) := by
      have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
      have hmaps : W₃.image (fun ω => (tripleCoord i₁ ω,
          (tripleCoord (otherCoords i₁).1 ω, tripleCoord (otherCoords i₁).2 ω))) ⊆
          captured ×ˢ (rest ×ˢ rest) := by
        intro p hp
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hω,
          Finset.mem_product.mpr ⟨tripleCoord_mem (hWsub ω (hW3sub hω)) _,
            tripleCoord_mem (hWsub ω (hW3sub hω)) _⟩⟩
      have hinj : Function.Injective (fun ω : G × G × G => (tripleCoord i₁ ω,
          (tripleCoord (otherCoords i₁).1 ω, tripleCoord (otherCoords i₁).2 ω))) :=
            fun u v h =>
        triple_eq_of_coord_and_others (congrArg Prod.fst h)
          (congrArg (fun p => p.2.1) h) (congrArg (fun p => p.2.2) h)
      have hc : (W₃.card : ℝ) ≤ (captured.card : ℝ) * (rest.card : ℝ) ^ 2 := by
        have hcard := Finset.card_le_card hmaps
        rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
          Finset.card_product] at hcard
        have hright : (W₃.card : ℝ) ≤
            (captured.card : ℝ) * ((rest.card : ℝ) * (rest.card : ℝ)) := by
          exact_mod_cast hcard
        linarith only [hright, show (captured.card : ℝ) * (rest.card : ℝ) ^ 2 =
          (captured.card : ℝ) * ((rest.card : ℝ) * (rest.card : ℝ)) by ring]
      have hmul : ((c_W / 1000000) * (rest.card : ℝ)) * (rest.card : ℝ) ^ 2 ≤
          (captured.card : ℝ) * (rest.card : ℝ) ^ 2 := by
        have hcardc_le : (c_W / 1000000) * (rest.card : ℝ) ^ 3 ≤
            (c_W / 32256) * (rest.card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith only [hcW]) (by positivity)
        have hright : ((c_W / 1000000) * (rest.card : ℝ)) * (rest.card : ℝ) ^ 2 =
            (c_W / 1000000) * (rest.card : ℝ) ^ 3 := by ring
        linarith only [hcardc_le, hright, hW3ge, hc]
      exact le_of_mul_le_mul_right hmul (pow_pos hRpos 2)
    have hVnext_le : (V_next.card : ℝ) ≤ s ^ (1 + α_out) := by
      have hcardV_le : (V_next.card : ℝ) ≤ (letters.card : ℝ) + (S₁'.card : ℝ) := by
        exact_mod_cast Finset.card_union_le letters S₁'
      have hV' : (letters.card : ℝ) ≤ s ^ (1 + α_out / 2) :=
        hVle.trans
          (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hαin_half, hα_out]))
      calc (V_next.card : ℝ) ≤ s ^ (1 + α_out / 2) + s ^ (1 + α_out / 2) := by
            linarith only [hcardV_le, hV', hS1']
        _ = 2 * s ^ (1 + α_out / 2) := by ring
        _ ≤ s ^ (α_out / 2) * s ^ (1 + α_out / 2) :=
            mul_le_mul_of_nonneg_right h2_rpow (by positivity)
        _ = s ^ (1 + α_out) := by rw [← Real.rpow_add hs0]; congr 1; ring
    refine ⟨V_next, F_A, r_A, captured, Finset.subset_union_left, hVnext_le,
      hFA, hrA, hFAdiff, hrA_le, hRcov_sub, hRcov_ge, ?_⟩
    intro x hx
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s₁, hs₁, e, he, hsum⟩ := Finset.mem_add.mp (hcov3 ω hω).1
    have hmem_vv : firstLetter ω + s₁ ∈ V_next + V_next :=
      Finset.add_mem_add (Finset.mem_union_left _ (hmem3 ω hω).1) (Finset.mem_union_right _ hs₁)
    have heq : tripleCoord i₁ ω = (firstLetter ω + s₁) + e := by
      have hfst : tripleCoord i₁ ω - firstLetter ω = s₁ + e := hsum.symm
      calc tripleCoord i₁ ω = firstLetter ω + (tripleCoord i₁ ω - firstLetter ω) := by abel
        _ = firstLetter ω + (s₁ + e) := by rw [hfst]
        _ = (firstLetter ω + s₁) + e := by abel
    rw [heq]; exact Finset.add_mem_add hmem_vv he

end

end TripleSums
