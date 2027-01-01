/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.FibrePruning

/-!
When all three coordinates are occupied, the capture estimates yield a cover of a positive
proportion of the remainder. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Extract the `i`-th coordinate of a triple in `G × G × G`. -/
def tripleCoord (i : Fin 3) (ω : G × G × G) : G :=
  match i with
  | ⟨0, _⟩ => ω.1
  | ⟨1, _⟩ => ω.2.1
  | ⟨2, _⟩ => ω.2.2

/-- The remaining two coordinates of `Fin 3` after removing `i`. -/
def otherCoords (i : Fin 3) : Fin 3 × Fin 3 :=
  match i with
  | ⟨0, _⟩ => (1, 2)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 1)

omit [DecidableEq G] in
lemma tripleCoord_sum_eq (i : Fin 3) (ω : G × G × G) :
    tripleCoord i ω + tripleCoord (otherCoords i).1 ω + tripleCoord (otherCoords i).2 ω =
      ω.1 + ω.2.1 + ω.2.2 := by
  fin_cases i <;> simp [tripleCoord, otherCoords] <;> abel

omit [AddCommGroup G] [DecidableEq G] in
lemma triple_eq_of_coords (i : Fin 3) {ω₁ ω₂ : G × G × G}
    (hcoord : tripleCoord i ω₁ = tripleCoord i ω₂)
    (hfst : tripleCoord (otherCoords i).1 ω₁ = tripleCoord (otherCoords i).1 ω₂)
    (hsnd : tripleCoord (otherCoords i).2 ω₁ = tripleCoord (otherCoords i).2 ω₂) :
    ω₁ = ω₂ := by
  rcases ω₁ with ⟨a₁, b₁, c₁⟩
  rcases ω₂ with ⟨a₂, b₂, c₂⟩
  fin_cases i <;> simp [tripleCoord, otherCoords] at hcoord hfst hsnd <;>
    exact Prod.ext (by assumption) (Prod.ext (by assumption) (by assumption))

omit [AddCommGroup G] in
lemma card_filter_triple_two_coords_le {W : Finset (G × G × G)} {rest : Finset G}
    (hWsub : ∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest)
    (i : Fin 3) (a b : G) (first : Bool) :
    (W.filter fun t => tripleCoord i t = a ∧
      tripleCoord (if first then (otherCoords i).1 else (otherCoords i).2) t = b).card ≤
      rest.card := by
  let k : Fin 3 := if first then (otherCoords i).2 else (otherCoords i).1
  have hinj : Set.InjOn (tripleCoord k)
      ((W.filter fun t => tripleCoord i t = a ∧
        tripleCoord (if first then (otherCoords i).1 else (otherCoords i).2) t = b) :
        Set (G × G × G)) := by
    intro ω₁ hfst ω₂ hsnd hk
    have ha := (Finset.mem_filter.mp hfst).2.1.trans (Finset.mem_filter.mp hsnd).2.1.symm
    have hb := (Finset.mem_filter.mp hfst).2.2.trans (Finset.mem_filter.mp hsnd).2.2.symm
    cases first
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb hk
      exact triple_eq_of_coords i ha hk hb
    · simp only [↓reduceIte] at hb hk
      exact triple_eq_of_coords i ha hb hk
  have him : (W.filter fun t => tripleCoord i t = a ∧
      tripleCoord (if first then (otherCoords i).1 else (otherCoords i).2) t = b).image
      (tripleCoord k) ⊆ rest := by
    intro x hx
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
    have hmem := hWsub ω (Finset.mem_filter.mp hω).1
    cases first <;> fin_cases i <;> simp [k, tripleCoord, otherCoords, hmem]
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card him

omit [AddCommGroup G] in
lemma card_filter_triple_all_coords_le {W : Finset (G × G × G)} (i : Fin 3) (a b c : G) :
    (W.filter fun t => tripleCoord i t = a ∧
      tripleCoord (otherCoords i).1 t = b ∧ tripleCoord (otherCoords i).2 t = c).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro ω₁ hfst ω₂ hsnd
  have hfilter := (Finset.mem_filter.mp hfst).2
  have hfilter' := (Finset.mem_filter.mp hsnd).2
  exact triple_eq_of_coords i (hfilter.1.trans hfilter'.1.symm)
    (hfilter.2.1.trans hfilter'.2.1.symm) (hfilter.2.2.trans hfilter'.2.2.symm)

omit [DecidableEq G] in
/-- A sum of at most one element of `V` (with `0 ∈ V`) lies in `V`. -/
lemma sum_le_one_mem {ι : Type*} {V : Finset G} (hV0 : (0 : G) ∈ V)
    {J : Finset ι} (hJ : J.card ≤ 1) {f : ι → G} (hf : ∀ m ∈ J, f m ∈ V) :
    ∑ m ∈ J, f m ∈ V := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using hV0
  · have hJeq : J = {a} := by
      have hc : J.card = 1 := le_antisymm hJ (Finset.card_pos.mpr ⟨a, ha⟩)
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
      subst hb; exact congrArg singleton (Finset.mem_singleton.mp ha).symm
    rw [hJeq, Finset.sum_singleton]; exact hf a ha

/-- For any finite type `ι` of size `n` and `W_0 ⊆ W`, pigeonholing a map `f : Ω → ι` gives a
fibre of size at least `|W_0| / n`. -/
lemma exists_pigeonhole_fibre {Ω ι : Type*} [DecidableEq ι] [Fintype ι]
    (hι : Nonempty ι) (W₀ : Finset Ω) (f : Ω → ι) :
    ∃ a : ι, (W₀.card : ℝ) / (Fintype.card ι : ℝ) ≤
      ((W₀.filter fun ω => f ω = a).card : ℝ) := by
  have : Nonempty ι := hι
  have hnpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_contra hlt; push Not at hlt
  have hfib := Finset.card_eq_sum_card_fiberwise (f := f) (s := W₀)
    (t := (Finset.univ : Finset ι)) (fun _ _ => Finset.mem_univ _)
  have hsum : (W₀.card : ℝ) < (W₀.card : ℝ) := by
    calc (W₀.card : ℝ)
        = ∑ a : ι, ((W₀.filter fun ω => f ω = a).card : ℝ) := by exact_mod_cast hfib
      _ < ∑ _a : ι, ((W₀.card : ℝ) / (Fintype.card ι : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hlt a)
      _ = (Fintype.card ι : ℝ) * ((W₀.card : ℝ) / (Fintype.card ι : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (W₀.card : ℝ) := mul_div_cancel₀ _ hnpos.ne'
  exact lt_irrefl _ hsum

/-- A large `s` makes any constant times `(1 + log s)` beat `s ^ α`. -/
lemma const_mul_one_add_log_le_rpow {C α s : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hs : max 10 (Real.exp ((Real.log (C + 2) + Real.log (2 / α + 2) + 4) / (α / 2)) + 2) ≤ s) :
    C * (1 + Real.log s) ≤ s ^ α := by
  have hs10 : 10 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hlogs_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hlogs_le : 1 + Real.log s ≤ (2 / α + 2) * s ^ (α / 2) := by
    have hleft := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs0 (α / 2))
    rw [Real.log_rpow hs0] at hleft
    have hlogs_le' : Real.log s ≤ (2 / α) * (s ^ (α / 2) - 1) := by
      have hα2 : 0 < α / 2 := by positivity
      have := (le_div_iff₀' hα2).mpr (by linarith : (α / 2) * Real.log s ≤ s ^ (α / 2) - 1)
      rwa [div_eq_inv_mul, inv_div] at this
    have hsp : (1 : ℝ) ≤ s ^ (α / 2) := Real.one_le_rpow (by linarith) (by positivity)
    have h2α : (0 : ℝ) < 2 / α := by positivity
    nlinarith only [hlogs_le', hsp, h2α]
  have hC_le : C * (2 / α + 2) ≤ s ^ (α / 2) := by
    have hleft : Real.exp ((Real.log (C + 2) + Real.log (2 / α + 2) + 4) / (α / 2)) ≤ s := by
      have := (le_max_right (10 : ℝ) _).trans hs; linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hleft
    rw [Real.log_exp] at hlog
    have hmul : Real.log (C + 2) + Real.log (2 / α + 2) + 4 ≤ (α / 2) * Real.log s := by
      have hmul' := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ α / 2)
      rwa [mul_div_cancel₀ _ (by positivity : (α / 2 : ℝ) ≠ 0)] at hmul'
    have hprod_pos : 0 < (C + 2) * (2 / α + 2) := by positivity
    have hlog_prod : Real.log (C * (2 / α + 2)) ≤ (α / 2) * Real.log s := by
      have hle : C * (2 / α + 2) ≤ (C + 2) * (2 / α + 2) := by
        have : 0 < 2 / α + 2 := by positivity
        nlinarith only [this]
      calc Real.log (C * (2 / α + 2))
          ≤ Real.log ((C + 2) * (2 / α + 2)) := Real.log_le_log (by positivity) hle
        _ = Real.log (C + 2) + Real.log (2 / α + 2) := Real.log_mul (by positivity) (by positivity)
        _ ≤ (α / 2) * Real.log s := by linarith
    rw [Real.rpow_def_of_pos hs0]
    calc C * (2 / α + 2) = Real.exp (Real.log (C * (2 / α + 2))) :=
        (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log s * (α / 2)) := Real.exp_le_exp.mpr (by linarith)
  calc C * (1 + Real.log s)
      ≤ C * ((2 / α + 2) * s ^ (α / 2)) := mul_le_mul_of_nonneg_left hlogs_le hC.le
    _ = (C * (2 / α + 2)) * s ^ (α / 2) := by ring
    _ ≤ s ^ (α / 2) * s ^ (α / 2) :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_pos_of_pos hs0 _).le
    _ = s ^ α := by rw [← Real.rpow_add hs0]; ring_nf

/-- Auxiliary helper: from a uniform maximizer score `Φ(J) = log(N(J)/N(∅))/log s + η |J|`,
derive `N(J) ≥ s^{-η |J|} N(∅)` and `N(J ∪ I) / N(J) ≤ s^{-η |I|}`. -/
lemma score_maximizer_bounds {s η : ℝ} (hs1 : 1 < s) {n0 nJ nJI : ℕ} {kJ kI : ℕ}
    (hn0 : 0 < n0) (hnJ : 0 < nJ)
    (hge0 : 0 ≤ Real.log ((nJ : ℝ) / (n0 : ℝ)) / Real.log s + η * (kJ : ℝ))
    (hle : Real.log ((nJI : ℝ) / (n0 : ℝ)) / Real.log s + η * ((kJ + kI : ℕ) : ℝ) ≤
      Real.log ((nJ : ℝ) / (n0 : ℝ)) / Real.log s + η * (kJ : ℝ)) :
    s ^ (-(η * (kJ : ℝ))) * (n0 : ℝ) ≤ (nJ : ℝ) ∧
    (nJI : ℝ) / (nJ : ℝ) ≤ s ^ (-(η * (kI : ℝ))) := by
  have hs0 : 0 < s := by linarith
  have hlogs : 0 < Real.log s := Real.log_pos hs1
  have hn0p : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr hn0
  have hnJp : (0 : ℝ) < (nJ : ℝ) := Nat.cast_pos.mpr hnJ
  constructor
  · have hη_le : -(η * (kJ : ℝ)) * Real.log s ≤ Real.log ((nJ : ℝ) / (n0 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hge0 hlogs.le
      rw [zero_mul, add_mul, div_mul_cancel₀ _ hlogs.ne'] at this; linarith
    have hs_le : s ^ (-(η * (kJ : ℝ))) ≤ (nJ : ℝ) / (n0 : ℝ) := by
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hs0 _) (div_pos hnJp hn0p),
        Real.log_rpow hs0]
      exact hη_le
    exact (le_div_iff₀ hn0p).mp hs_le
  · rcases Nat.eq_zero_or_pos nJI with rfl | hnJIp
    · simp only [Nat.cast_zero, zero_div]; exact (Real.rpow_pos_of_pos hs0 _).le
    · have hnJIp' : (0 : ℝ) < (nJI : ℝ) := Nat.cast_pos.mpr hnJIp
      have hlognJI_le : Real.log ((nJI : ℝ) / (n0 : ℝ)) - Real.log ((nJ : ℝ) / (n0 : ℝ)) ≤
          -(η * (kI : ℝ)) * Real.log s := by
        push_cast at hle
        have hsub : Real.log ((nJI : ℝ) / (n0 : ℝ)) / Real.log s -
            Real.log ((nJ : ℝ) / (n0 : ℝ)) / Real.log s ≤ -(η * (kI : ℝ)) := by linarith
        have := mul_le_mul_of_nonneg_right hsub hlogs.le
        rw [sub_mul, div_mul_cancel₀ _ hlogs.ne', div_mul_cancel₀ _ hlogs.ne'] at this
        exact this
      have hdiv_eq : Real.log ((nJI : ℝ) / (nJ : ℝ)) =
          Real.log ((nJI : ℝ) / (n0 : ℝ)) - Real.log ((nJ : ℝ) / (n0 : ℝ)) := by
        rw [Real.log_div hnJIp'.ne' hnJp.ne', Real.log_div hnJIp'.ne' hn0p.ne',
          Real.log_div hnJp.ne' hn0p.ne']; ring
      rw [← Real.log_le_log_iff (div_pos hnJIp' hnJp) (Real.rpow_pos_of_pos hs0 _),
        hdiv_eq, Real.log_rpow hs0]
      exact hlognJI_le

end

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Second capture step of `cover_three_coordinates`: given an opaque pair set `U ⊆ rest ×ˢ
rest` of density `c₃ / 256` with `(u.1 + u.2) - ∑_{m ∈ Rem₁} c₂ u m ∈
  B_{2 r_mid}(F_mid)`
(`|Rem₁| ≤ 3`), cover at least `(c₃ / 16384) * |rest|` elements of `rest` inside `letters +
letters + B_{r₂}(F₂)`. -/
private lemma refine_three_coordinates
    {rest letters marks F_mid : Finset G} {radius r_mid K : ℕ}
    {U : Finset (G × G)} {Rem₁ : Finset (Fin 6)} {c₂ : G × G → Fin 6 → G}
    {c₃ C_cap C_big s : ℝ}
    (hc₃ : 0 < c₃)
    (hCcap_def : C_cap =
      64 * (3 : ℝ) ^ (8 : ℕ) * max 1 (2 * max 1 (512 / c₃) / (c₃ / 4096)) * 260)
    (hCcap_le : C_cap ≤ C_big)
    (hs10 : 10 ≤ s) (hr_mid1 : 1 ≤ r_mid)
    (hCbig_rpow : C_big * (1 + Real.log s) ≤ s ^ (0.005 : ℝ))
    (h100_le : (100 : ℝ) ≤ s ^ (0.005 : ℝ))
    (hRne : rest.Nonempty) (hV0 : (0 : G) ∈ letters)
    (hF₁_sub : marks ⊆ F_mid) (hr_cur_mid : radius ≤ r_mid)
    (hF₁_diff : ((F_mid \ marks).card : ℝ) ≤ s ^ (0.96 : ℝ))
    (hr_mid_le : (r_mid : ℝ) ≤ s ^ (6.1 : ℝ) * (radius : ℝ))
    (hRle : (rest.card : ℝ) ≤ s ^ (2 : ℝ)) (hVle : (letters.card : ℝ) ≤ s ^ (1.001 : ℝ))
    (hK1 : 1 ≤
      K) (hK_ge : s ^ (0.955 : ℝ) ≤ (K : ℝ)) (hK_le : (K : ℝ) ≤ 2 * s ^ (0.955 : ℝ))
    (hV_ratio : s ^ (-0.05 : ℝ) ≤ (K : ℝ) / (letters.card : ℝ))
    (hRem_le3 : Rem₁.card ≤ 3)
    (hU_sub : ∀ u ∈ U, u.1 ∈ rest ∧ u.2 ∈ rest)
    (hU_le : (U.card : ℝ) ≤ (rest.card : ℝ) ^ 2)
    (hU_ge : (c₃ / 256) * (rest.card : ℝ) ^ 2 ≤ (U.card : ℝ))
    (hc₂V : ∀ u ∈ U, ∀ m : Fin 6, c₂ u m ∈ letters)
    (hsumU : ∀ u ∈ U, (u.1 + u.2) - ∑ m ∈ Rem₁, c₂ u m ∈
      ballOn F_mid (2 * r_mid)) :
    ∃ (F₂ : Finset G) (r₂ : ℕ) (captured : Finset G),
      marks ⊆ F₂ ∧ radius ≤ r₂ ∧
      ((F₂ \ marks).card : ℝ) ≤ s ^ (0.965 : ℝ) ∧
      (r₂ : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) ∧
      captured ⊆ rest ∧
      (c₃ / 16384) * (rest.card : ℝ) ≤ (captured.card : ℝ) ∧
      ∀ x ∈ captured, x ∈ letters + letters + ballOn F₂ r₂ := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hs2 : 2 ≤ s := by linarith
  have hVne : letters.Nonempty := ⟨0, hV0⟩
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le (by positivity) hU_ge
    exact_mod_cast this)
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hU_ne)
  let U₀ :=
      U.filter fun u =>
      (c₃ / 512) * (rest.card : ℝ) ≤ ((U.filter fun t => t.1 = u.1).card : ℝ)
  have hU₀_ge : (c₃ / 512) * (rest.card : ℝ) ^ 2 ≤ (U₀.card : ℝ) := by
    let thinInputs := U \ U₀
    have hbad : (thinInputs.card : ℝ) ≤ (c₃ / 512) * (rest.card : ℝ) ^ 2 := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := thinInputs) (t := rest)
        (fun u hu => (hU_sub u (Finset.mem_sdiff.mp hu).1).1)
      rw [hfib, Nat.cast_sum]
      calc ∑ x ∈ rest, ((thinInputs.filter fun u => u.1 = x).card : ℝ)
          ≤ ∑ _x ∈ rest, ((c₃ / 512) * (rest.card : ℝ)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rcases (thinInputs.filter fun u => u.1 = x).eq_empty_or_nonempty with he | ⟨u₀,
              hu₀⟩
            · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
            · have hu₀b := (Finset.mem_filter.mp hu₀).1
              have hlt : ((U.filter fun t => t.1 = u₀.1).card : ℝ) <
                  (c₃ / 512) * (rest.card : ℝ) := by
                by_contra hge; push Not at hge
                exact (Finset.mem_sdiff.mp hu₀b).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu₀b).1, hge⟩)
              rw [(Finset.mem_filter.mp hu₀).2] at hlt
              have hsub := Finset.filter_subset_filter (fun t : G × G => t.1 = x)
                (Finset.sdiff_subset (s := U) (t := U₀))
              exact (by exact_mod_cast Finset.card_le_card hsub :
                ((thinInputs.filter _).card : ℝ) ≤
                _).trans hlt.le
        _ = (c₃ / 512) * (rest.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum : (U₀.card : ℝ) + (thinInputs.card : ℝ) = (U.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)] : U₀.card + thinInputs.card =
          U.card)
    linarith
  let N₂ (u : G × G) (J : Finset ↥Rem₁) : ℕ :=
    (U.filter fun t => t.1 = u.1 ∧ ∀ m ∈ J, c₂ t m.val = c₂ u m.val).card
  let Φ₂ (u : G × G) (J : Finset ↥Rem₁) : ℝ :=
    Real.log ((N₂ u J : ℝ) / (N₂ u ∅ : ℝ)) / Real.log s + 0.05 * (J.card : ℝ)
  let pickJ₂ (u : G × G) : Finset ↥Rem₁ :=
    (Finset.univ.exists_max_image (Φ₂ u) Finset.univ_nonempty).choose
  have hpickJ₂_max : ∀ u J, Φ₂ u J ≤ Φ₂ u (pickJ₂ u) := fun u J =>
    (Finset.univ.exists_max_image (Φ₂ u) Finset.univ_nonempty).choose_spec.2 J
      (Finset.mem_univ J)
  obtain ⟨J₂, hU₁_ge'⟩ :=
      exists_pigeonhole_fibre (⟨∅⟩ : Nonempty (Finset ↥Rem₁)) U₀ pickJ₂
  let U₁ := U₀.filter fun u => pickJ₂ u = J₂
  have hcard_RemP : (Fintype.card (Finset ↥Rem₁) : ℝ) ≤ 8 := by
    have hcard_eq : Fintype.card (Finset ↥Rem₁) = 2 ^ Rem₁.card := by simp
    have hcardRem₁_le : 2 ^ Rem₁.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hRem_le3
    exact_mod_cast hcard_eq.le.trans hcardRem₁_le
  have hU₁_ge : (c₃ / 4096) * (rest.card : ℝ) ^ 2 ≤ (U₁.card : ℝ) := by
    have hpos : (0 : ℝ) < (Fintype.card (Finset ↥Rem₁) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
    have hcardU₀_le : (U₀.card : ℝ) / 8 ≤
        (U₀.card : ℝ) / (Fintype.card (Finset ↥Rem₁) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hcard_RemP
    linarith [hU₁_ge', hcardU₀_le, hU₀_ge]
  have hU₁_sub : U₁ ⊆ U := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  let Rem₂ : Finset ↥Rem₁ := Finset.univ \ J₂
  let Slot₂ := ↥Rem₂ ⊕ Unit
  let r₂s : ℕ := Fintype.card Slot₂
  let e₂ : Fin r₂s ≃ Slot₂ := (Fintype.equivFin Slot₂).symm
  have hr₂s_le : r₂s ≤ 4 := by
    have hcard : r₂s = Rem₂.card + 1 := by dsimp only [r₂s, Slot₂]; simp
    have : Rem₂.card ≤ Rem₁.card := (Finset.card_le_univ _).trans (by simp)
    omega
  let R₂ (j : Fin r₂s) : Finset G := match e₂ j with | .inl _ => letters | .inr _ => rest
  let side₂ (j : Fin r₂s) : Bool := match e₂ j with | .inl _ => true | .inr _ => false
  let a₂ (u : G × G) (j : Fin r₂s) : ↥(R₂ j) :=
    match h : e₂ j with
    | .inl m =>
        have hR : R₂ j = letters := by simp [R₂, h]
        ⟨if hu : u ∈ U then c₂ u m.val.val else 0, by
          rw [hR]; split_ifs with hu'
          · exact hc₂V u hu' _
          · exact hV0⟩
    | .inr _ =>
        have hR : R₂ j = rest := by simp [R₂, h]
        ⟨if hu : u ∈ U then u.2 else hRne.choose, by
          rw [hR]; split_ifs with hu'
          · exact (hU_sub u hu').2
          · exact hRne.choose_spec⟩
  let p₂ (u : G × G) : G × (↥J₂ → G) := (u.1, fun m => c₂ u m.val.val)
  let z₂ (q : G × (↥J₂ → G)) : G := q.1 - ∑ m : ↥J₂, q.2 m
  let ρ₂ : ℝ := (U₁.card : ℝ) / (U.card : ℝ)
  have hρ₂_ge : c₃ / 4096 ≤ ρ₂ := by
    dsimp only [ρ₂]; rw [le_div_iff₀ hUpos]
    exact (mul_le_mul_of_nonneg_left hU_le (by positivity)).trans hU₁_ge
  have hρ₂_pos : 0 < ρ₂ := lt_of_lt_of_le (by positivity) hρ₂_ge
  have hU₁_dens : ρ₂ * (U.card : ℝ) ≤ (U₁.card : ℝ) := by
      dsimp only [ρ₂]; rw [div_mul_cancel₀ _ hUpos.ne']
  have hsum₂ : ∀ u ∈ U₁,
      z₂ (p₂ u) - ((∑ j ∈ Finset.univ.filter (fun j => side₂ j = true), (a₂ u j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side₂ j = false), (a₂ u j).val)) ∈
        ballOn F_mid (2 * r_mid) := by
    intro u hu₁
    have huU : u ∈ U := hU₁_sub hu₁
    have ha₂_val : ∀ j : Fin r₂s, (a₂ u j).val =
        match e₂ j with | .inl m => c₂ u m.val.val | .inr _ => u.2 := by
      intro j; dsimp only [a₂]; split <;> (rename_i _ h; simp [h, huU])
    have hst : ∑ j ∈ Finset.univ.filter (fun j => side₂ j = true), (a₂ u j).val =
        ∑ m ∈ Rem₂, c₂ u m.val := by
      rw [Finset.sum_filter, ← Equiv.sum_comp e₂.symm]
      let gT : Slot₂ → G := fun x => match x with | .inl m => c₂ u m.val.val | .inr _ => 0
      have hc : ∀ x : Slot₂,
          (if side₂ (e₂.symm x) = true then (a₂ u (e₂.symm x)).val else 0) = gT x := by
        intro x; rw [ha₂_val]; dsimp only [side₂, gT]
        have hsym := Equiv.apply_symm_apply e₂ x; simp only [hsym]; rcases x with m | _ <;> rfl
      simp_rw [hc]; rw [Fintype.sum_sum_type]; dsimp only [gT]
      rw [Finset.sum_const_zero, add_zero, Finset.sum_coe_sort Rem₂ (fun m => c₂ u m.val)]
    have hsf : ∑ j ∈ Finset.univ.filter (fun j => side₂ j = false), (a₂ u j).val = u.2 := by
      rw [Finset.sum_filter, ← Equiv.sum_comp e₂.symm]
      let gF : Slot₂ → G := fun x => match x with | .inl _ => 0 | .inr _ => u.2
      have hc : ∀ x : Slot₂,
          (if side₂ (e₂.symm x) = false then (a₂ u (e₂.symm x)).val else 0) = gF x := by
        intro x; rw [ha₂_val]; dsimp only [side₂, gF]
        have hsym := Equiv.apply_symm_apply e₂ x; simp only [hsym]; rcases x with m | _ <;> rfl
      simp_rw [hc]; rw [Fintype.sum_sum_type]; dsimp only [gF]
      simp
    have htot : (∑ m ∈ J₂, c₂ u m.val) + (∑ m ∈ Rem₂, c₂ u m.val) =
        ∑ m ∈ Rem₁, c₂ u m := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ J₂),
        Finset.sum_coe_sort Rem₁ (fun m => c₂ u m)]
    have hJ₂_sum : (∑ m : ↥J₂, c₂ u m.val.val) = ∑ m ∈ J₂, c₂ u m.val :=
      Finset.sum_coe_sort J₂ (fun m => c₂ u m.val)
    have heq : z₂ (p₂ u) -
        ((∑ j ∈ Finset.univ.filter (fun j => side₂ j = true), (a₂ u j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side₂ j = false), (a₂ u j).val)) =
        (u.1 + u.2) - ∑ m ∈ Rem₁, c₂ u m := by
      dsimp only [z₂, p₂]; rw [hst, hsf, hJ₂_sum, ← htot]; abel
    rw [heq]; exact hsumU u huU
  have hrat₂ : ∀ u ∈ U₁, ∀ (b : Bool) (J : Finset (Fin r₂s)), J.Nonempty →
      (∀ j ∈ J, side₂ j = b) →
      ((U.filter fun t =>
        p₂ t = p₂ u ∧ ∀ j : ↥J, a₂ t j.val = a₂ u j.val).card : ℝ) /
        ((U.filter fun t => p₂ t = p₂ u).card : ℝ) ≤
        max 1 (512 / c₃) * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R₂ j).card : ℝ) := by
    intro u hu₁ b J hJne hJside
    have hu₀ : u ∈ U₀ := (Finset.mem_filter.mp hu₁).1
    have huU : u ∈ U := (Finset.mem_filter.mp hu₀).1
    have hp_eq : (U.filter fun t => p₂ t = p₂ u).card = N₂ u J₂ := by
      congr 1; ext t; simp only [Finset.mem_filter, p₂, Prod.mk.injEq, funext_iff, Subtype.forall]
    have hN0_eq : N₂ u ∅ = (U.filter fun t => t.1 = u.1).card := by
      dsimp only [N₂]; congr 1; ext t; simp
    have hN0_ge : (c₃ / 512) * (rest.card : ℝ) ≤ (N₂ u ∅ : ℝ) := by
      rw [hN0_eq]; exact (Finset.mem_filter.mp hu₀).2
    have hN0_pos : 0 < N₂ u ∅ :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, rfl, by simp⟩⟩
    have hNJ2_pos : 0 < N₂ u J₂ :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, rfl, fun _ _ => rfl⟩⟩
    have hmax_ge0 : 0 ≤ Φ₂ u J₂ := by
      have hΦ₂_eq : Φ₂ u ∅ = 0 := by
          simp [Φ₂, div_self ((Nat.cast_pos (α := ℝ)).mpr hN0_pos).ne']
      rw [← hΦ₂_eq, ← (Finset.mem_filter.mp hu₁).2]; exact hpickJ₂_max u ∅
    cases b
    · have hJ_card1 : J.card = 1 := by
        refine le_antisymm ?_ (Finset.card_pos.mpr hJne)
        rw [Finset.card_le_one]
        intro j₁ hj₁ j₂ hj₂
        have hs1' := hJside j₁ hj₁; have hs2' :=
            hJside j₂ hj₂; dsimp only [side₂] at hs1' hs2'
        cases hcard_eq : e₂ j₁ with
        | inl _ => rw [hcard_eq] at hs1'; cases hs1'
        | inr u1 => cases hcardRem₁_le : e₂ j₂ with
          | inl _ => rw [hcardRem₁_le] at hs2'; cases hs2'
          | inr u2 => exact e₂.injective (by rw [hcard_eq, hcardRem₁_le])
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hJ_card1
      have hj₀J : j₀ ∈ J := hj₀ ▸ Finset.mem_singleton_self j₀
      have hsd := hJside j₀ hj₀J; dsimp only [side₂] at hsd
      cases he0 : e₂ j₀ with
      | inl _ => rw [he0] at hsd; cases hsd
      | inr _ =>
        have hnum : (U.filter fun t =>
            p₂ t = p₂ u ∧ ∀ j : ↥J, a₂ t j.val = a₂ u j.val).card ≤ 1 := by
          rw [Finset.card_le_one]; intro t₁ ht₁ t₂ ht₂
          have hfilter := Finset.mem_filter.mp ht₁; have hcardRem₁_le :=
            Finset.mem_filter.mp ht₂
          have hv1 := congrArg Subtype.val (hfilter.2.2 ⟨j₀, hj₀J⟩)
          have hv2 := congrArg Subtype.val (hcardRem₁_le.2.2 ⟨j₀, hj₀J⟩)
          dsimp only [a₂] at hv1 hv2
          have ht12 : t₁.2 = u.2 := by
            split at hv1 <;> rename_i h'
            · rw [he0] at h'; cases h'
            · simpa [hfilter.1, huU] using hv1
          have ht22 : t₂.2 = u.2 := by
            split at hv2 <;> rename_i h'
            · rw [he0] at h'; cases h'
            · simpa [hcardRem₁_le.1, huU] using hv2
          exact Prod.ext ((Prod.mk.inj hfilter.2.1).1.trans (Prod.mk.inj hcardRem₁_le.2.1).1.symm)
            (ht12.trans ht22.symm)
        have hNJ2_lb : (c₃ / 512) * s ^ (-0.15 : ℝ) * (rest.card : ℝ) ≤
            (N₂ u J₂ : ℝ) := by
          have hcard_eq := (score_maximizer_bounds hs1 hN0_pos hNJ2_pos hmax_ge0
            (kI := 0) (nJI := N₂ u J₂) (by simp)).1
          have hJ2_le3 : (J₂.card : ℝ) ≤ 3 := by
            have : J₂.card ≤ Rem₁.card := (Finset.card_le_univ _).trans (by simp)
            exact_mod_cast this.trans hRem_le3
          have hs_le : s ^ (-0.15 : ℝ) ≤ s ^ (-(0.05 * (J₂.card : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith)
          calc (c₃ / 512) * s ^ (-0.15 : ℝ) * (rest.card : ℝ)
              = s ^ (-0.15 : ℝ) * ((c₃ / 512) * (rest.card : ℝ)) := by ring
            _ ≤ s ^ (-(0.05 * (J₂.card : ℝ))) * (N₂ u ∅ : ℝ) :=
                mul_le_mul hs_le hN0_ge (by positivity) (by positivity)
            _ ≤ (N₂ u J₂ : ℝ) := hcard_eq
        have hprodR : ∏ j ∈ J, ((R₂ j).card : ℝ) = (rest.card : ℝ) := by
          rw [hj₀, Finset.prod_singleton]; dsimp only [R₂]; rw [he0]
        rw [hp_eq, hJ_card1, pow_one, hprodR]
        have hs15_K : s ^ (0.15 : ℝ) ≤ (K : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)).trans hK_ge
        calc ((U.filter _).card : ℝ) / (N₂ u J₂ : ℝ)
            ≤ 1 / ((c₃ / 512) * s ^ (-0.15 : ℝ) * (rest.card : ℝ)) :=
              div_le_div₀ zero_le_one (by exact_mod_cast hnum) (by positivity) hNJ2_lb
          _ = (512 / c₃) * s ^ (0.15 : ℝ) / (rest.card : ℝ) := by
              rw [Real.rpow_neg hs0.le]; field_simp
          _ ≤ max 1 (512 / c₃) * (K : ℝ) / (rest.card : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul (le_max_right _ _) hs15_K (by positivity) (by positivity)) hRpos.le
    · let I : Finset ↥Rem₁ := J.biUnion fun j =>
          match e₂ j with
          | .inl m => {m.val}
          | .inr _ => ∅
      have hI_disj : Disjoint J₂ I := disjoint_left.mpr fun m hm2 hmI => by
        obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.mp hmI
        cases h : e₂ j with
        | inr _ => rw [h] at hmj; exact absurd hmj (Finset.notMem_empty _)
        | inl m' =>
          rw [h] at hmj; dsimp only at hmj; rw [Finset.mem_singleton] at hmj
          exact (Finset.mem_sdiff.mp m'.prop).2 (hmj ▸ hm2)
      have hI_card : I.card = J.card := by
        have hdis : (J : Set (Fin r₂s)).PairwiseDisjoint (fun j =>
            match e₂ j with | .inl m => ({m.val} : Finset ↥Rem₁) | .inr _ => ∅) := by
          intro j₁ hj₁ j₂ hj₂ hne'
          have hJsideSpec := hJside j₁ hj₁; have hcardRem₁_le :=
            hJside j₂ hj₂; dsimp only [side₂] at hJsideSpec hcardRem₁_le
          cases he1 : e₂ j₁ with
          | inr _ => rw [he1] at hJsideSpec; cases hJsideSpec
          | inl m1 => cases he2 : e₂ j₂ with
            | inr _ => rw [he2] at hcardRem₁_le; cases hcardRem₁_le
            | inl m2 =>
              dsimp only [Function.onFun]; rw [he1, he2]; simp only [Finset.disjoint_singleton]
              intro heq; exact hne' (e₂.injective (by rw [he1, he2, Subtype.ext heq]))
        rw [Finset.card_biUnion hdis]
        calc ∑ j ∈ J, (match e₂ j with
              | .inl m => ({m.val} : Finset ↥Rem₁)
              | .inr _ => ∅).card
            = ∑ _j ∈ J, 1 := Finset.sum_congr rfl fun j hj => by
                have hJsideSpec := hJside j hj; dsimp only [side₂] at hJsideSpec
                cases he1 : e₂ j with
                | inr _ => rw [he1] at hJsideSpec; cases hJsideSpec
                | inl _ => rfl
          _ = J.card := by simp
      have hsub_JI : (U.filter fun t =>
          p₂ t = p₂ u ∧ ∀ j : ↥J, a₂ t j.val = a₂ u j.val) ⊆
          U.filter fun t => t.1 = u.1 ∧ ∀ m ∈ J₂ ∪ I, c₂ t m.val = c₂ u m.val := by
        intro t ht; obtain ⟨htU, hpt, hat⟩ := Finset.mem_filter.mp ht
        refine Finset.mem_filter.mpr ⟨htU, (Prod.mk.inj hpt).1, fun m hm => ?_⟩
        rcases Finset.mem_union.mp hm with hm2 | hmI
        · exact congrFun (Prod.mk.inj hpt).2 ⟨m, hm2⟩
        · obtain ⟨j, hjJ, hmj⟩ := Finset.mem_biUnion.mp hmI
          cases he : e₂ j with
          | inr _ => rw [he] at hmj; exact absurd hmj (Finset.notMem_empty _)
          | inl m' =>
            rw [he] at hmj; dsimp only at hmj; rw [Finset.mem_singleton] at hmj
            have hv := congrArg Subtype.val (hat ⟨j, hjJ⟩)
            dsimp only [a₂] at hv; split at hv <;> rename_i h'
            · rw [he] at h'; cases h'; simp only [htU, huU, ↓reduceDIte] at hv; exact hmj ▸ hv
            · rw [he] at h'; cases h'
      have hmax_le : Φ₂ u (J₂ ∪ I) ≤ Φ₂ u J₂ := by
        have h := hpickJ₂_max u (J₂ ∪ I); rwa [(Finset.mem_filter.mp hu₁).2] at h
      have hcard_u : (J₂ ∪ I).card = J₂.card + I.card := Finset.card_union_of_disjoint hI_disj
      dsimp only [Φ₂] at hmax_le; rw [hcard_u] at hmax_le
      have hrat_s := (score_maximizer_bounds hs1 hN0_pos hNJ2_pos hmax_ge0 hmax_le).2
      have hprodV : ∏ j ∈ J, ((R₂ j).card : ℝ) = (letters.card : ℝ) ^ J.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hsd := hJside j hj; dsimp only [R₂, side₂] at hsd ⊢
        cases h : e₂ j with | inr _ => rw [h] at hsd; cases hsd | inl _ => rfl
      rw [hp_eq, hprodV]
      calc ((U.filter _).card : ℝ) / (N₂ u J₂ : ℝ)
          ≤ (N₂ u (J₂ ∪ I) : ℝ) / (N₂ u J₂ : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_JI)
              (Nat.cast_nonneg _)
        _ ≤ s ^ (-(0.05 * (I.card : ℝ))) := hrat_s
        _ = (s ^ (-0.05 : ℝ)) ^ J.card := by
            rw [hI_card, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; congr 1; ring
        _ ≤ ((K : ℝ) / (letters.card : ℝ)) ^ J.card :=
            pow_le_pow_left₀ (by positivity) hV_ratio _
        _ = 1 * (K : ℝ) ^ J.card / (letters.card : ℝ) ^ J.card := by rw [div_pow, one_mul]
        _ ≤ max 1 (512 / c₃) * (K : ℝ) ^ J.card / (letters.card : ℝ) ^ J.card :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  obtain ⟨F₂', B₂, hF₂'sub, hF₂'ge, _, hB₂card, hB₂cov⟩ :=
    insertion_capture_of_unif_subset hU₁_sub hρ₂_pos hU₁_dens p₂ z₂ hK1
      (fun j => by dsimp only [R₂]; cases e₂ j <;> assumption)
      side₂ a₂ (neg_ballOn F_mid _)
      (C_rat := max 1 (512 / c₃)) hsum₂ hrat₂
  have hB₂_le : (B₂.card : ℝ) ≤ s ^ (0.96 : ℝ) := by
    have hbig : 64 * (3 : ℝ) ^ r₂s * max 1 (2 * max 1 (512 / c₃) / ρ₂) *
        (3 + 32 * (r₂s : ℝ) * Real.log s) ≤ s ^ ((0.96 : ℝ) - 0.955) := by
      have h3p : (3 : ℝ) ^ r₂s ≤ (3 : ℝ) ^ (8 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      have hC_le : max 1 (2 * max 1 (512 / c₃) / ρ₂) ≤
          max 1 (2 * max 1 (512 / c₃) / (c₃ / 4096)) :=
        max_le (le_max_left _ _)
          ((div_le_div_of_nonneg_left (by positivity) (by positivity) hρ₂_ge).trans
            (le_max_right _ _))
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
      have hr_leR : (r₂s : ℝ) ≤ 8 := by exact_mod_cast (by omega : r₂s ≤ 8)
      have hr₂s_le' : 3 + 32 * (r₂s : ℝ) * Real.log s ≤ 260 * (1 + Real.log s) := by
        nlinarith only [hr_leR, hlog_nn]
      calc 64 * (3 : ℝ) ^ r₂s * max 1 (2 * max 1 (512 / c₃) / ρ₂) *
          (3 + 32 * (r₂s : ℝ) * Real.log s)
          ≤ 64 * (3 : ℝ) ^ (8 : ℕ) * max 1 (2 * max 1 (512 / c₃) / (c₃ / 4096)) *
              (260 * (1 + Real.log s)) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h3p (by norm_num)) hC_le
              (by positivity) (by positivity)) hr₂s_le' (by positivity) (by positivity)
        _ = C_cap * (1 + Real.log s) := by rw [hCcap_def]; ring
        _ ≤ C_big * (1 + Real.log s) := mul_le_mul_of_nonneg_right hCcap_le (by linarith)
        _ ≤ s ^ (0.005 : ℝ) := hCbig_rpow
        _ = s ^ ((0.96 : ℝ) - 0.955) := by norm_num
    exact hB₂card.trans (capture_basis_le_rpow hs2 (by positivity) (by norm_num)
      (fun j => by dsimp only [R₂]; cases e₂ j <;> assumption)
      (fun j => by
        dsimp only [R₂]; cases e₂ j
        · exact hVle.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
        · exact hRle.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
      hK_le hbig)
  let D₂ := F₂'.image fun u => z₂ (p₂ u)
  have hD₂_cov : D₂ ⊆
      ballOn B₂ B₂.card + ballOn (ballOn F_mid (2 * r_mid)) (2 * D₂.card) := by
    intro d hd; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd; exact hB₂cov u hu
  obtain ⟨hF₂_sub, _, hF₂_diff, hD₂_ball⟩ := signedBall_absorb_capture hD₂_cov
  let F₂ := F_mid ∪ B₂
  let r₂_base := max (2 * r_mid) (B₂.card + 2 * D₂.card * (2 * r_mid))
  let r₂_out := 2 * r₂_base
  have hF₂_tot : ((F₂ \ marks).card : ℝ) ≤ s ^ (0.965 : ℝ) := by
    have hsub : F₂ \ marks ⊆ (F_mid \ marks) ∪ (F₂ \ F_mid) := fun x hx => by
      obtain ⟨hcard_eq, hΦ₂_eq⟩ := Finset.mem_sdiff.mp hx
      by_cases hm : x ∈ F_mid
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm, hΦ₂_eq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcard_eq, hm⟩)
    have hcardF₂_le : ((F₂ \ marks).card : ℝ) ≤ ((F_mid \ marks).card :
      ℝ) + (B₂.card : ℝ) := by
      have ha : (F₂ \ marks).card ≤ (F_mid \ marks).card + (F₂ \ F_mid).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast ha.trans (Nat.add_le_add_left hF₂_diff _)
    have hs_le : (2 : ℝ) * s ^ (0.96 : ℝ) ≤ s ^ (0.965 : ℝ) := by
      have h2le : (2 : ℝ) ≤ s ^ (0.005 : ℝ) := (by norm_num : (2 : ℝ) ≤ 100).trans h100_le
      calc (2 : ℝ) * s ^ (0.96 : ℝ) ≤ s ^ (0.005 : ℝ) * s ^ (0.96 : ℝ) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = s ^ (0.965 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    linarith
  have hr₂_tot : (r₂_out : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) := by
    have hD2_le : (D₂.card : ℝ) ≤ s ^ (4 : ℝ) := by
      have hcardD₂_le : (D₂.card : ℝ) ≤ (U.card : ℝ) := by
        exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card (hF₂'sub.trans hU₁_sub))
      have hcardrest_le : (rest.card : ℝ) ^ 2 ≤ s ^ (4 : ℝ) := by
        calc (rest.card : ℝ) ^ 2 ≤ (s ^ (2 : ℝ)) ^ 2 := pow_le_pow_left₀ hRpos.le hRle 2
          _ = s ^ (4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
      exact hcardD₂_le.trans (hU_le.trans hcardrest_le)
    have hrmid_ge1 : (1 : ℝ) ≤ (r_mid : ℝ) := by exact_mod_cast hr_mid1
    have hB2_4 : (B₂.card : ℝ) ≤ s ^ (4 : ℝ) :=
      hB₂_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    have hs4 : (1 : ℝ) ≤ s ^ (4 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    have hrbase : (r₂_base : ℝ) ≤ 5 * s ^ (4 : ℝ) * (r_mid : ℝ) := by
      dsimp only [r₂_base]; rw [Nat.cast_max]; refine max_le ?_ ?_
      · push_cast; nlinarith only [hs4, hrmid_ge1]
      · have hBr : (B₂.card : ℝ) ≤ s ^ (4 : ℝ) * (r_mid : ℝ) :=
          hB2_4.trans (le_mul_of_one_le_right (by positivity) hrmid_ge1)
        have hDr : (D₂.card : ℝ) * (r_mid : ℝ) ≤ s ^ (4 : ℝ) * (r_mid : ℝ) :=
          mul_le_mul_of_nonneg_right hD2_le (by positivity)
        have hfourth : (2 : ℝ) * (D₂.card : ℝ) * (2 * (r_mid : ℝ)) =
            4 * ((D₂.card : ℝ) * (r_mid : ℝ)) := by ring
        have hfifth : 5 * s ^ (4 : ℝ) * (r_mid : ℝ) =
            s ^ (4 : ℝ) * (r_mid : ℝ) + 4 * (s ^ (4 : ℝ) * (r_mid : ℝ)) := by ring
        push_cast; linarith only [hBr, hDr, hfourth, hfifth]
    have hconst_le : (10 : ℝ) ≤ s ^ (1.9 : ℝ) :=
      (by norm_num : (10 : ℝ) ≤ 100).trans
        (h100_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
    calc (r₂_out : ℝ) = 2 * (r₂_base : ℝ) := by push_cast [r₂_out]; ring
      _ ≤ 10 * s ^ (4 : ℝ) * (r_mid : ℝ) := by linarith
      _ ≤ 10 * s ^ (4 : ℝ) * (s ^ (6.1 : ℝ) * (radius : ℝ)) :=
          mul_le_mul_of_nonneg_left hr_mid_le (by positivity)
      _ = (10 * s ^ (4 : ℝ) * s ^ (6.1 : ℝ)) * (radius : ℝ) := by ring
      _ ≤ (s ^ (1.9 : ℝ) * s ^ (4 : ℝ) * s ^ (6.1 : ℝ)) * (radius : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hconst_le (by positivity)) (by positivity)
      _ = s ^ (12 : ℝ) * (radius : ℝ) := by
          rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
  have hF₂'_ge_R : (c₃ / 8192) * (rest.card : ℝ) ^ 2 ≤ (F₂'.card : ℝ) := by
    have hcardρ₂_eq : (ρ₂ / 2) * (U.card : ℝ) = (1 / 2 : ℝ) * (U₁.card : ℝ) := by
      dsimp only [ρ₂]
      calc ((U₁.card : ℝ) / (U.card : ℝ) / 2) * (U.card : ℝ)
          = (1 / 2 : ℝ) * (((U₁.card : ℝ) / (U.card : ℝ)) * (U.card : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (U₁.card : ℝ) := by rw [div_mul_cancel₀ _ hUpos.ne']
    linarith only [hF₂'ge, hcardρ₂_eq, hU₁_ge]
  have hJ2_or : J₂.card ≤ 1 ∨ Rem₂.card ≤ 1 := by
    have hsum : J₂.card + Rem₂.card = Rem₁.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ J₂), Finset.card_univ, Fintype.card_coe]
    omega
  rcases hJ2_or with hJ2_le1 | hRem2_le1
  · let captured := F₂'.image Prod.fst
    have hRcov_sub : captured ⊆ rest := fun x hx => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact (hU_sub u (hU₁_sub (hF₂'sub hu))).1
    have hRcov_card : (c₃ / 16384) * (rest.card : ℝ) ≤ (captured.card : ℝ) := by
      have hsub : F₂' ⊆ captured ×ˢ rest := fun u hu =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu,
          (hU_sub u (hU₁_sub (hF₂'sub hu))).2⟩
      have hc : (F₂'.card : ℝ) ≤ (captured.card : ℝ) * (rest.card : ℝ) := by
        have := Finset.card_le_card hsub; rw [Finset.card_product] at this; exact_mod_cast this
      have hmul : ((c₃ / 16384) * (rest.card : ℝ)) * (rest.card : ℝ) ≤
          (captured.card : ℝ) * (rest.card : ℝ) := by
        have hcardc₃_le : (c₃ / 16384) * (rest.card : ℝ) ^ 2 ≤
            (c₃ / 8192) * (rest.card : ℝ) ^ 2 := by
          have : 0 ≤ (rest.card : ℝ) ^ 2 := sq_nonneg _; nlinarith only [hc₃, this]
        linarith only [hcardc₃_le, hF₂'_ge_R, hc,
          show ((c₃ / 16384) * (rest.card : ℝ)) * (rest.card : ℝ) =
            (c₃ / 16384) * (rest.card : ℝ) ^ 2 by ring]
      exact le_of_mul_le_mul_right hmul hRpos
    refine ⟨F₂, r₂_out, captured, hF₁_sub.trans hF₂_sub,
      le_trans (by omega) (le_trans (le_max_left _ _) (Nat.le_mul_of_pos_left _ (by decide))),
      hF₂_tot, hr₂_tot, hRcov_sub, hRcov_card, ?_⟩
    intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have hmem : u.1 - ∑ m ∈ J₂, c₂ u m.val ∈ ballOn F₂ r₂_out := by
      have himage := hD₂_ball (Finset.mem_image_of_mem _ hu)
      dsimp only [z₂, p₂] at himage; rw [Finset.sum_coe_sort J₂ (fun m => c₂
        u m.val)] at himage
      exact ballOn_mono Subset.rfl (Nat.le_mul_of_pos_left _ (by decide)) himage
    have hsum_vv : (∑ m ∈ J₂, c₂ u m.val) ∈ letters + letters :=
      sum_le_two_mem_add hV0 (J := J₂) (by omega) (fun m => c₂ u m.val)
        (fun m _ => hc₂V u (hU₁_sub (hF₂'sub hu)) m.val)
    have heq : u.1 = (∑ m ∈ J₂, c₂ u m.val) + (u.1 - ∑ m ∈ J₂, c₂ u m.val) := by
        abel
    rw [heq]; exact Finset.add_mem_add hsum_vv hmem
  · let captured := F₂'.image Prod.snd
    have hRcov_sub : captured ⊆ rest := fun x hx => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact (hU_sub u (hU₁_sub (hF₂'sub hu))).2
    have hRcov_card : (c₃ / 16384) * (rest.card : ℝ) ≤ (captured.card : ℝ) := by
      have hsub : F₂' ⊆ rest ×ˢ captured := fun u hu =>
        Finset.mem_product.mpr ⟨(hU_sub u (hU₁_sub (hF₂'sub hu))).1,
          Finset.mem_image_of_mem _ hu⟩
      have hc : (F₂'.card : ℝ) ≤ (rest.card : ℝ) * (captured.card : ℝ) := by
        have := Finset.card_le_card hsub; rw [Finset.card_product] at this; exact_mod_cast this
      have hmul : ((c₃ / 16384) * (rest.card : ℝ)) * (rest.card : ℝ) ≤
          (captured.card : ℝ) * (rest.card : ℝ) := by
        have hcardc₃_le : (c₃ / 16384) * (rest.card : ℝ) ^ 2 ≤
            (c₃ / 8192) * (rest.card : ℝ) ^ 2 := by
          have : 0 ≤ (rest.card : ℝ) ^ 2 := sq_nonneg _; nlinarith only [hc₃, this]
        linarith only [hcardc₃_le, hF₂'_ge_R, hc, mul_comm (rest.card :
          ℝ) (captured.card : ℝ),
          show ((c₃ / 16384) * (rest.card : ℝ)) * (rest.card : ℝ) =
            (c₃ / 16384) * (rest.card : ℝ) ^ 2 by ring]
      exact le_of_mul_le_mul_right hmul hRpos
    refine ⟨F₂, r₂_out, captured, hF₁_sub.trans hF₂_sub,
      le_trans (by omega) (le_trans (le_max_left _ _) (Nat.le_mul_of_pos_left _ (by decide))),
      hF₂_tot, hr₂_tot, hRcov_sub, hRcov_card, ?_⟩
    intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have hRem₁_mem : (u.1 + u.2) - ∑ m ∈ Rem₁, c₂ u m ∈ ballOn F₂ r₂_base :=
      ballOn_mono hF₂_sub (le_max_left _ _) (hsumU u (hU₁_sub (hF₂'sub hu)))
    have hJ₂_mem : u.1 - ∑ m ∈ J₂, c₂ u m.val ∈ ballOn F₂ r₂_base := by
      have h := hD₂_ball (Finset.mem_image_of_mem _ hu)
      dsimp only [z₂, p₂] at h; rwa [Finset.sum_coe_sort J₂ (fun m => c₂ u m.val)] at h
    have htot : (∑ m ∈ J₂, c₂ u m.val) + (∑ m ∈ Rem₂, c₂ u m.val) =
        ∑ m ∈ Rem₁, c₂ u m := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ J₂),
        Finset.sum_coe_sort Rem₁ (fun m => c₂ u m)]
    have hmem : u.2 - ∑ m ∈ Rem₂, c₂ u m.val ∈ ballOn F₂ r₂_out := by
      have hdiff : u.2 - ∑ m ∈ Rem₂, c₂ u m.val =
          ((u.1 + u.2) - ∑ m ∈ Rem₁, c₂ u m) - (u.1 - ∑ m ∈ J₂, c₂ u m.val) := by
        rw [← htot]; abel
      rw [hdiff, show r₂_out = r₂_base + r₂_base by dsimp only [r₂_out]; ring]
      exact sub_mem_ballOn hRem₁_mem hJ₂_mem
    have hsum_vv : (∑ m ∈ Rem₂, c₂ u m.val) ∈ letters + letters :=
      sum_le_two_mem_add hV0 (J := Rem₂) (by omega) (fun m => c₂ u m.val)
        (fun m _ => hc₂V u (hU₁_sub (hF₂'sub hu)) m.val)
    have heq : u.2 = (∑ m ∈ Rem₂, c₂ u m.val) + (u.2 - ∑ m ∈ Rem₂, c₂ u m.val) := by
        abel
    rw [heq]; exact Finset.add_mem_add hsum_vv hmem

/-- Complete the cover of three occupied coordinates after the first capture. -/
private lemma cover_of_three_captures {G : Type*} [AddCommGroup G] [DecidableEq G]
    {c₃ C_cap C_big s : ℝ} {rest letters marks F_mid : Finset G} {radius r_mid K : ℕ}
    {W F₁' : Finset (G × G × G)} {c : G × G × G → Fin 6 → G} {J₁ : Finset (Fin 6)}
    (hc₃ : 0 < c₃)
    (hCcap_def : C_cap =
      64 * (3 : ℝ) ^ (8 : ℕ) * max 1 (2 * max 1 (512 / c₃) / (c₃ / 4096)) * 260)
    (hCcap_le : C_cap ≤ C_big) (hs10 : 10 ≤ s) (hradius : 1 ≤ radius)
    (hr_mid1 : 1 ≤ r_mid) (hCbig_rpow : C_big * (1 + Real.log s) ≤ s ^ (0.005 : ℝ))
    (h100_le : (100 : ℝ) ≤ s ^ (0.005 : ℝ))
    (hRne : rest.Nonempty) (hV0 : (0 : G) ∈ letters)
    (hF₁_sub : marks ⊆ F_mid) (hr_cur_mid : 4 * radius ≤ r_mid)
    (hF₁_diff : ((F_mid \ marks).card : ℝ) ≤ s ^ (0.96 : ℝ))
    (hr_mid_le : (r_mid : ℝ) ≤ s ^ (6.1 : ℝ) * (radius : ℝ))
    (hRle : (rest.card : ℝ) ≤ s ^ (2 : ℝ)) (hVle : (letters.card : ℝ) ≤ s ^ (1.001 : ℝ))
    (hK1 : 1 ≤
      K) (hK_ge : s ^ (0.955 : ℝ) ≤ (K : ℝ)) (hK_le : (K : ℝ) ≤ 2 * s ^ (0.955 : ℝ))
    (hV_ratio : s ^ (-0.05 : ℝ) ≤ (K : ℝ) / (letters.card : ℝ))
    (hWsub : ∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest)
    (hcV : ∀ ω ∈ W, ∀ m : Fin 6, c ω m ∈ letters)
    (hsumW : ∀ ω ∈ W, (ω.1 + ω.2.1 + ω.2.2) - ∑ m : Fin 6, c ω m ∈
      ballOn marks (4 * radius))
    (hF₁'W : F₁' ⊆
      W) (hF₁'_ge_R : (c₃ / 256) * (rest.card : ℝ) ^ 3 ≤ (F₁'.card : ℝ))
    (hD₁_ball : ∀ ω ∈ F₁', ω.1 - ∑ m ∈ J₁, c ω m ∈ ballOn F_mid r_mid) :
    ∃ (F₁ : Finset G) (r₁ : ℕ) (captured : Finset G),
      marks ⊆ F₁ ∧ radius ≤ r₁ ∧
      ((F₁ \ marks).card : ℝ) ≤ s ^ (0.965 : ℝ) ∧
      (r₁ : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) ∧
      captured ⊆ rest ∧
      (c₃ / 16384) * (rest.card : ℝ) ≤ (captured.card : ℝ) ∧
      ∀ x ∈ captured, x ∈ letters + letters + ballOn F₁ r₁ := by
  classical
  have hs1 : 1 < s := by linarith
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  let Rem₁ : Finset (Fin 6) := Finset.univ \ J₁
  by_cases hJ1_small : J₁.card ≤ 2
  · let captured := F₁'.image Prod.fst
    have hRcov_sub : captured ⊆ rest := fun x hx => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx; exact (hWsub ω (hF₁'W hω)).1
    have hRcov_card : (c₃ / 16384) * (rest.card : ℝ) ≤ (captured.card : ℝ) := by
      have hsub : F₁' ⊆ captured ×ˢ (rest ×ˢ rest) := fun ω hω =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hω,
          Finset.mem_product.mpr ⟨(hWsub ω (hF₁'W hω)).2.1, (hWsub ω (hF₁'W hω)).2.2⟩⟩
      have hc : (F₁'.card : ℝ) ≤ (captured.card : ℝ) * (rest.card : ℝ) ^ 2 := by
        have hcard := Finset.card_le_card hsub; simp only [Finset.card_product] at hcard
        have hright : (F₁'.card : ℝ) ≤
            (captured.card : ℝ) * ((rest.card : ℝ) * (rest.card : ℝ)) := by
          exact_mod_cast hcard
        linarith only [hright, show (captured.card : ℝ) * (rest.card : ℝ) ^ 2 =
          (captured.card : ℝ) * ((rest.card : ℝ) * (rest.card : ℝ)) by ring]
      have hmul : ((c₃ / 16384) * (rest.card : ℝ)) * (rest.card : ℝ) ^ 2 ≤
          (captured.card : ℝ) * (rest.card : ℝ) ^ 2 := by
        have hcardc₃_le : (c₃ / 16384) * (rest.card : ℝ) ^ 3 ≤
            (c₃ / 256) * (rest.card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith only [hc₃]) (by positivity)
        linarith only [hcardc₃_le, hF₁'_ge_R, hc,
          show ((c₃ / 16384) * (rest.card : ℝ)) * (rest.card : ℝ) ^ 2 =
            (c₃ / 16384) * (rest.card : ℝ) ^ 3 by ring]
      exact le_of_mul_le_mul_right hmul (pow_pos hRpos 2)
    refine ⟨F_mid, r_mid, captured, hF₁_sub, by omega,
      hF₁_diff.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)),
      hr_mid_le.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)) (Nat.cast_nonneg _)),
      hRcov_sub, hRcov_card, ?_⟩
    intro x hx
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
    have hmem : ω.1 - ∑ m ∈ J₁, c ω m ∈ ballOn F_mid r_mid := hD₁_ball ω hω
    have hsum_vv : (∑ m ∈ J₁, c ω m) ∈ letters + letters :=
      sum_le_two_mem_add hV0 hJ1_small (c ω) fun m _ => hcV ω (hF₁'W hω) m
    have heq : ω.1 = (∑ m ∈ J₁, c ω m) + (ω.1 - ∑ m ∈ J₁, c ω m) := by abel
    rw [heq]; exact Finset.add_mem_add hsum_vv hmem
  · have hRem_le3 : Rem₁.card ≤ 3 := by
      have hsum : J₁.card + Rem₁.card = 6 := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ J₁), Finset.card_univ,
            Fintype.card_fin]
      omega
    let U : Finset (G × G) := F₁'.image fun ω => (ω.2.1, ω.2.2)
    have hU_sub : ∀ u ∈ U, u.1 ∈ rest ∧ u.2 ∈ rest := fun u hu => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨(hWsub ω (hF₁'W hω)).2.1, (hWsub ω (hF₁'W hω)).2.2⟩
    have hU_le : (U.card : ℝ) ≤ (rest.card : ℝ) ^ 2 := by
      have hsub : U ⊆ rest ×ˢ rest := fun u hu => Finset.mem_product.mpr (hU_sub u hu)
      have hc := Finset.card_le_card hsub; rw [Finset.card_product] at hc
      have hright : (U.card : ℝ) ≤ (rest.card : ℝ) * (rest.card : ℝ) := by exact_mod_cast hc
      linarith only [hright, sq (rest.card : ℝ)]
    have hU_ge : (c₃ / 256) * (rest.card : ℝ) ^ 2 ≤ (U.card : ℝ) := by
      have hsub : F₁' ⊆ rest ×ˢ U := fun ω hω =>
        Finset.mem_product.mpr ⟨(hWsub ω (hF₁'W hω)).1, Finset.mem_image_of_mem _ hω⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_product] at hc
      have hcR : (F₁'.card : ℝ) ≤ (rest.card : ℝ) * (U.card : ℝ) := by exact_mod_cast hc
      have hmul : ((c₃ / 256) * (rest.card : ℝ) ^ 2) * (rest.card : ℝ) ≤
          (U.card : ℝ) * (rest.card : ℝ) := by
        linarith only [hF₁'_ge_R, hcR,
          show ((c₃ / 256) * (rest.card : ℝ) ^ 2) * (rest.card : ℝ) =
          (c₃ / 256) * (rest.card : ℝ) ^ 3 by ring, mul_comm (rest.card : ℝ) (U.card : ℝ)]
      exact le_of_mul_le_mul_right hmul hRpos
    let c₂ (u : G × G) (m : Fin 6) : G :=
      if hu : u ∈ U then c (Finset.mem_image.mp hu).choose m else 0
    have hc₂V : ∀ u ∈ U, ∀ m : Fin 6, c₂ u m ∈ letters := fun u hu m => by
      dsimp only [c₂]; rw [dite_eq_left hu]
      exact hcV _ (hF₁'W (Finset.mem_image.mp hu).choose_spec.1) m
    have hsumU : ∀ u ∈ U, (u.1 + u.2) - ∑ m ∈ Rem₁, c₂ u m ∈
        ballOn F_mid (2 * r_mid) := by
      intro u hu
      let ω := (Finset.mem_image.mp hu).choose
      have hωF : ω ∈ F₁' := (Finset.mem_image.mp hu).choose_spec.1
      have hωu : (ω.2.1, ω.2.2) = u := (Finset.mem_image.mp hu).choose_spec.2
      have hballOn_mem : (ω.1 + ω.2.1 + ω.2.2) - ∑ m : Fin 6, c ω m ∈ ballOn F_mid r_mid :=
        ballOn_mono hF₁_sub hr_cur_mid (hsumW ω (hF₁'W hωF))
      have hright : ω.1 - ∑ m ∈ J₁, c ω m ∈ ballOn F_mid r_mid := hD₁_ball ω hωF
      have htot : (∑ m ∈ J₁, c ω m) + (∑ m ∈ Rem₁, c ω m) = ∑ m : Fin 6, c ω m :=
          by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ J₁)]
      have hc₂eq : ∑ m ∈ Rem₁, c₂ u m = ∑ m ∈ Rem₁, c ω m :=
        Finset.sum_congr rfl fun m _ => by dsimp only [c₂]; rw [dite_eq_left hu]
      have hdiff : (u.1 + u.2) - ∑ m ∈ Rem₁, c₂ u m =
          ((ω.1 + ω.2.1 + ω.2.2) - ∑ m : Fin 6, c ω m) - (ω.1 - ∑ m ∈ J₁, c ω m) := by
        rw [hc₂eq, ← hωu, ← htot]; abel
      rw [hdiff, two_mul]; exact sub_mem_ballOn hballOn_mem hright
    exact refine_three_coordinates hc₃ hCcap_def hCcap_le hs10
      hr_mid1 hCbig_rpow h100_le hRne hV0 hF₁_sub (by omega) hF₁_diff hr_mid_le hRle hVle
      hK1 hK_ge hK_le hV_ratio hRem_le3 hU_sub hU_le hU_ge hc₂V hsumU

/-- If a `c₃`-dense subset `W ⊆ rest^3` satisfies `x₁ + x₂ + x₃ - ∑_{m :
  Fin 6} c_m ∈ B_{4
radius}(marks)` with `c_m ∈ letters`, then a constant fraction `(c₃ / 16384) * |rest|` of
`rest` lies in `letters + letters + B_{r₁}(F₁)` with `|F₁ \ marks| ≤
  s^0.965` and `r₁ ≤ s^12 *
radius`. -/
theorem cover_three_coordinates (c₃ : ℝ) (hc₃ : 0 < c₃) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {rest letters marks : Finset G} {radius : ℕ} {s : ℝ},
        S₀ ≤ s → rest.Nonempty → (0 : G) ∈ letters → 1 ≤ radius →
        (rest.card : ℝ) ≤ s ^ (2 : ℝ) → (letters.card : ℝ) ≤ s ^ (1.001 : ℝ) →
        ∀ {W : Finset (G × G × G)} (c : G × G × G → Fin 6 → G),
          (∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest) →
          c₃ * (rest.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
          (∀ ω ∈ W, ∀ m : Fin 6, c ω m ∈ letters) →
          (∀ ω ∈ W, (ω.1 + ω.2.1 + ω.2.2) - ∑ m : Fin 6, c ω m ∈
            ballOn marks (4 * radius)) →
          ∃ (F₁ : Finset G) (r₁ : ℕ) (captured : Finset G),
            marks ⊆ F₁ ∧ radius ≤ r₁ ∧
            ((F₁ \ marks).card : ℝ) ≤ s ^ (0.965 : ℝ) ∧
            (r₁ : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) ∧
            captured ⊆ rest ∧
            (c₃ / 16384) * (rest.card : ℝ) ≤ (captured.card : ℝ) ∧
            ∀ x ∈ captured, x ∈ letters + letters + ballOn F₁ r₁ := by
  let C_cap : ℝ :=
      64 * (3 : ℝ) ^ (8 : ℕ) * max 1 (2 * max 1 (512 / c₃) / (c₃ / 4096)) * 260
  let C_big : ℝ := max C_cap 100
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let S₀ : ℝ :=
      max 10 (Real.exp ((Real.log (C_big + 2) + Real.log (2 / 0.005 + 2) + 4) / (0.005 / 2)) + 2)
  refine ⟨S₀, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro G _ _ rest letters marks radius s hs hRne hV0 hradius hRle hVle W c hWsub hWdens hcV hsumW
  classical
  have hs10 : 10 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hs2 : 2 ≤ s := by linarith
  have hVne : letters.Nonempty := ⟨0, hV0⟩
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  have hVpos : (0 : ℝ) < (letters.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hVne)
  have hCbig_rpow : C_big * (1 + Real.log s) ≤ s ^ (0.005 : ℝ) :=
    const_mul_one_add_log_le_rpow hCbig_pos (by norm_num) hs
  have h100_le : (100 : ℝ) ≤ s ^ (0.005 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
    calc (100 : ℝ) ≤ C_big * 1 := by linarith [le_max_right C_cap (100 : ℝ)]
      _ ≤ C_big * (1 + Real.log s) := mul_le_mul_of_nonneg_left (by linarith) hCbig_pos.le
      _ ≤ s ^ (0.005 : ℝ) := hCbig_rpow
  have hWcard_le : (W.card : ℝ) ≤ (rest.card : ℝ) ^ 3 := by
    have hsub : W ⊆ rest ×ˢ (rest ×ˢ rest) := fun ω hω =>
      Finset.mem_product.mpr ⟨(hWsub ω hω).1,
        Finset.mem_product.mpr ⟨(hWsub ω hω).2.1, (hWsub ω hω).2.2⟩⟩
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_product] at hc
    have hcast : (W.card : ℝ) ≤
        (rest.card : ℝ) * ((rest.card : ℝ) * (rest.card : ℝ)) := by
      exact_mod_cast hc
    linarith [show (rest.card : ℝ) ^ 3 =
      (rest.card : ℝ) * ((rest.card : ℝ) * (rest.card : ℝ)) by ring]
  have hWne : W.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (by positivity) hWdens
    exact_mod_cast hpos)
  let K : ℕ := Nat.ceil (s ^ (0.955 : ℝ))
  have hK1 : 1 ≤ K :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hs0 _)).ne'
  have hK_ge : s ^ (0.955 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * s ^ (0.955 : ℝ) := by
    have hleft := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs0 (0.955 : ℝ)).le
    have hs_one : (1 : ℝ) ≤ s ^ (0.955 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    dsimp only [K]; linarith
  have hV_ratio : s ^ (-0.05 : ℝ) ≤ (K : ℝ) / (letters.card : ℝ) := by
    rw [le_div_iff₀ hVpos]
    calc s ^ (-0.05 : ℝ) * (letters.card : ℝ)
        ≤ s ^ (-0.05 : ℝ) * s ^ (1.001 : ℝ) := mul_le_mul_of_nonneg_left hVle (by positivity)
      _ = s ^ (0.951 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      _ ≤ s ^ (0.955 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      _ ≤ (K : ℝ) := hK_ge
  -- Prune `W` to `W₀` with `x₁`-degree `≥ (c₃ / 2) * |rest|^2`.
  let W₀ := W.filter fun ω =>
    (c₃ / 2) * (rest.card : ℝ) ^ 2 ≤ ((W.filter fun t => t.1 = ω.1).card : ℝ)
  have hW₀_ge : (c₃ / 2) * (rest.card : ℝ) ^ 3 ≤ (W₀.card : ℝ) := by
    let thinTriples := W \ W₀
    have hbad : (thinTriples.card : ℝ) ≤ (c₃ / 2) * (rest.card : ℝ) ^ 3 := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := thinTriples) (t := rest)
        (fun ω hω => (hWsub ω (Finset.mem_sdiff.mp hω).1).1)
      rw [hfib, Nat.cast_sum]
      calc ∑ x ∈ rest, ((thinTriples.filter fun ω => ω.1 = x).card : ℝ)
          ≤ ∑ _x ∈ rest, ((c₃ / 2) * (rest.card : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rcases (thinTriples.filter fun ω =>
              ω.1 = x).eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
            · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
            · have hω₀b := (Finset.mem_filter.mp hω₀).1
              have hlt : ((W.filter fun t => t.1 = ω₀.1).card : ℝ) <
                  (c₃ / 2) * (rest.card : ℝ) ^ 2 := by
                by_contra hge; push Not at hge
                exact (Finset.mem_sdiff.mp hω₀b).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hω₀b).1, hge⟩)
              rw [(Finset.mem_filter.mp hω₀).2] at hlt
              have hsub : (thinTriples.filter fun ω => ω.1 = x) ⊆ W.filter fun t => t.1 = x :=
                Finset.filter_subset_filter _ Finset.sdiff_subset
              exact (by exact_mod_cast Finset.card_le_card hsub : ((thinTriples.filter _).card :
                ℝ) ≤
                _).trans hlt.le
        _ = (c₃ / 2) * (rest.card : ℝ) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum : (W₀.card : ℝ) + (thinTriples.card : ℝ) = (W.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)] : W₀.card +
          thinTriples.card = W.card)
    linarith
  -- Maximize `Φ₁(ω, J)` over `J ⊆ Fin 6` and pigeonhole a common maximizer `J₁`.
  let N₁ (ω : G × G × G) (J : Finset (Fin 6)) : ℕ :=
    (W.filter fun t => t.1 = ω.1 ∧ ∀ m ∈ J, c t m = c ω m).card
  let Φ₁ (ω : G × G × G) (J : Finset (Fin 6)) : ℝ :=
    Real.log ((N₁ ω J : ℝ) / (N₁ ω ∅ : ℝ)) / Real.log s + 0.05 * (J.card : ℝ)
  let pickJ₁ (ω : G × G × G) : Finset (Fin 6) :=
    (Finset.univ.exists_max_image (Φ₁ ω) Finset.univ_nonempty).choose
  have hpickJ₁_max : ∀ ω J, Φ₁ ω J ≤ Φ₁ ω (pickJ₁ ω) := fun ω J =>
    (Finset.univ.exists_max_image (Φ₁ ω) Finset.univ_nonempty).choose_spec.2 J
      (Finset.mem_univ J)
  obtain ⟨J₁, hW₁_ge'⟩ :=
      exists_pigeonhole_fibre (⟨∅⟩ : Nonempty (Finset (Fin 6))) W₀ pickJ₁
  let W₁ := W₀.filter fun ω => pickJ₁ ω = J₁
  have hcard_f6 : (Fintype.card (Finset (Fin 6)) : ℝ) = 64 := by norm_num
  have hW₁_ge : (c₃ / 128) * (rest.card : ℝ) ^ 3 ≤ (W₁.card : ℝ) := by
    rw [hcard_f6] at hW₁_ge'; linarith
  have hW₁_sub : W₁ ⊆ W := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  -- Apply `insertion_capture_of_unif_subset` on `W₁ ⊆ W` with slots `(Fin 6 \ J₁) ⊕ Fin 2`.
  let Rem₁ : Finset (Fin 6) := Finset.univ \ J₁
  let Slot₁ := ↥Rem₁ ⊕ Fin 2
  let r₁s : ℕ := Fintype.card Slot₁
  let e₁ : Fin r₁s ≃ Slot₁ := (Fintype.equivFin Slot₁).symm
  have hr₁s_le : r₁s ≤ 8 := by
    have hcard : r₁s = Rem₁.card + 2 := by dsimp only [r₁s, Slot₁]; simp
    have : Rem₁.card ≤ 6 := (Finset.card_le_univ _).trans (by simp)
    omega
  let R₁ (j : Fin r₁s) : Finset G := match e₁ j with | .inl _ => letters | .inr _ => rest
  let side₁ (j : Fin r₁s) : Bool := match e₁ j with | .inl _ => true | .inr _ => false
  let a₁ (ω : G × G × G) (j : Fin r₁s) : ↥(R₁ j) :=
    match h : e₁ j with
    | .inl m =>
        have hR : R₁ j = letters := by simp [R₁, h]
        ⟨if hω : ω ∈ W then c ω m.val else 0, by
          rw [hR]; split_ifs with hω'
          · exact hcV ω hω' m.val
          · exact hV0⟩
    | .inr k =>
        have hR : R₁ j = rest := by simp [R₁, h]
        ⟨if hω : ω ∈ W then (if k = 0 then ω.2.1 else ω.2.2) else hRne.choose, by
          rw [hR]; split_ifs with hω' hk0
          · exact (hWsub ω hω').2.1
          · exact (hWsub ω hω').2.2
          · exact hRne.choose_spec⟩
  let p₁ (ω : G × G × G) : G × (↥J₁ → G) := (ω.1, fun m => c ω m.val)
  let z₁ (q : G × (↥J₁ → G)) : G := q.1 - ∑ m : ↥J₁, q.2 m
  let ρ₁ : ℝ := (W₁.card : ℝ) / (W.card : ℝ)
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hWne)
  have hρ₁_ge : c₃ / 128 ≤ ρ₁ := by
    dsimp only [ρ₁]; rw [le_div_iff₀ hWpos]
    calc (c₃ / 128) * (W.card : ℝ) ≤ (c₃ / 128) * (rest.card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hWcard_le (by positivity)
      _ ≤ (W₁.card : ℝ) := hW₁_ge
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le (by positivity) hρ₁_ge
  have hW₁_dens : ρ₁ * (W.card : ℝ) ≤ (W₁.card : ℝ) := by
      dsimp only [ρ₁]; rw [div_mul_cancel₀ _ hWpos.ne']
  have hsum₁ : ∀ ω ∈ W₁,
      z₁ (p₁ ω) -
        ((∑ j ∈ Finset.univ.filter (fun j => side₁ j = true), (a₁ ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side₁ j = false), (a₁ ω j).val)) ∈
        ballOn marks (4 * radius) := by
    intro ω hω₁
    have hωW : ω ∈ W := hW₁_sub hω₁
    have ha₁_val : ∀ j : Fin r₁s, (a₁ ω j).val =
        match e₁ j with
        | .inl m => c ω m.val
        | .inr k => if k = 0 then ω.2.1 else ω.2.2 := by
      intro j; dsimp only [a₁]
      split
      · rename_i m h; simp [h, hωW]
      · rename_i k h; simp [h, hωW]
    have hst : ∑ j ∈ Finset.univ.filter (fun j => side₁ j = true), (a₁ ω j).val =
        ∑ m ∈ Rem₁, c ω m := by
      rw [Finset.sum_filter, ← Equiv.sum_comp e₁.symm]
      let gT : Slot₁ → G := fun x => match x with | .inl m => c ω m.val | .inr _ => 0
      have hc : ∀ x : Slot₁,
          (if side₁ (e₁.symm x) = true then (a₁ ω (e₁.symm x)).val else 0) = gT x := by
        intro x; rw [ha₁_val]; dsimp only [side₁, gT]
        have hsym := Equiv.apply_symm_apply e₁ x; simp only [hsym]; rcases x with m | k <;> rfl
      simp_rw [hc]; rw [Fintype.sum_sum_type]; dsimp only [gT]
      rw [Finset.sum_const_zero, add_zero, Finset.sum_coe_sort Rem₁ (fun m => c ω m)]
    have hsf : ∑ j ∈ Finset.univ.filter (fun j => side₁ j = false), (a₁ ω j).val =
        ω.2.1 + ω.2.2 := by
      rw [Finset.sum_filter, ← Equiv.sum_comp e₁.symm]
      let gF : Slot₁ → G := fun x =>
          match x with
          | .inl _ => 0
          | .inr k => if k = 0 then ω.2.1 else ω.2.2
      have hc : ∀ x : Slot₁,
          (if side₁ (e₁.symm x) = false then (a₁ ω (e₁.symm x)).val else 0) = gF x := by
        intro x; rw [ha₁_val]; dsimp only [side₁, gF]
        have hsym := Equiv.apply_symm_apply e₁ x; simp only [hsym]; rcases x with m | k <;> rfl
      simp_rw [hc]; rw [Fintype.sum_sum_type]; dsimp only [gF]
      rw [Finset.sum_const_zero, zero_add, Fin.sum_univ_two]; simp
    have htot : (∑ m ∈ J₁, c ω m) + (∑ m ∈ Rem₁, c ω m) = ∑ m : Fin 6, c ω m := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ J₁)]
    have hJ₁_sum : (∑ m : ↥J₁, c ω m.val) = ∑ m ∈ J₁, c ω m :=
        Finset.sum_coe_sort J₁ (fun m => c ω m)
    have heq : z₁ (p₁ ω) -
        ((∑ j ∈ Finset.univ.filter (fun j => side₁ j = true), (a₁ ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side₁ j = false), (a₁ ω j).val)) =
        (ω.1 + ω.2.1 + ω.2.2) - ∑ m : Fin 6, c ω m := by
      dsimp only [z₁, p₁]; rw [hst, hsf, hJ₁_sum, ← htot]; abel
    rw [heq]; exact hsumW ω hωW
  have hrat₁ : ∀ ω ∈ W₁, ∀ (b : Bool) (J : Finset (Fin r₁s)), J.Nonempty →
      (∀ j ∈ J, side₁ j = b) →
      ((W.filter fun t =>
        p₁ t = p₁ ω ∧ ∀ j : ↥J, a₁ t j.val = a₁ ω j.val).card : ℝ) /
        ((W.filter fun t => p₁ t = p₁ ω).card : ℝ) ≤
        max 1 (2 / c₃) * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R₁ j).card : ℝ) := by
    intro ω hω₁ b J hJne hJside
    have hω₀ : ω ∈ W₀ := (Finset.mem_filter.mp hω₁).1
    have hωW : ω ∈ W := (Finset.mem_filter.mp hω₀).1
    have hp_eq : (W.filter fun t => p₁ t = p₁ ω).card = N₁ ω J₁ := by
      congr 1; ext t; simp only [Finset.mem_filter, p₁, Prod.mk.injEq, funext_iff, Subtype.forall]
    have hN0_eq : N₁ ω ∅ = (W.filter fun t => t.1 = ω.1).card := by
      dsimp only [N₁]; congr 1; ext t; simp
    have hN0_ge : (c₃ / 2) * (rest.card : ℝ) ^ 2 ≤ (N₁ ω ∅ : ℝ) := by
      rw [hN0_eq]; exact (Finset.mem_filter.mp hω₀).2
    have hN0_pos : 0 < N₁ ω ∅ :=
        Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨hωW, rfl, by simp⟩⟩
    have hNJ1_pos : 0 < N₁ ω J₁ :=
        Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨hωW, rfl, fun _ _ => rfl⟩⟩
    have hmax_ge0 : 0 ≤ Φ₁ ω J₁ := by
      have hΦ₁_eq : Φ₁ ω ∅ = 0 := by
          simp [Φ₁, div_self ((Nat.cast_pos (α := ℝ)).mpr hN0_pos).ne']
      rw [← hΦ₁_eq, ← (Finset.mem_filter.mp hω₁).2]; exact hpickJ₁_max ω ∅
    cases b
    -- `b = false`: `J` consists of `1` or `2` slots from `Fin 2` (`ω.2.1`, `ω.2.2`), alphabet
    -- `rest`.
    · have hNJ1_lb : s ^ (-(0.05 * (J₁.card : ℝ))) * (N₁ ω ∅ : ℝ) ≤
          (N₁ ω J₁ : ℝ) :=
        (score_maximizer_bounds hs1 hN0_pos hNJ1_pos hmax_ge0 (kI := 0) (nJI :=
          N₁ ω J₁) (by simp)).1
      have hJ1_le6 : (J₁.card : ℝ) ≤ 6 := by
          exact_mod_cast (Finset.card_le_univ J₁).trans (by simp)
      have hNJ1_lb' : (c₃ / 2) * s ^ (-0.30 : ℝ) * (rest.card : ℝ) ^ 2 ≤
          (N₁ ω J₁ : ℝ) := by
        have hleft : s ^ (-0.30 : ℝ) ≤ s ^ (-(0.05 * (J₁.card : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith)
        calc (c₃ / 2) * s ^ (-0.30 : ℝ) * (rest.card : ℝ) ^ 2
            = s ^ (-0.30 : ℝ) * ((c₃ / 2) * (rest.card : ℝ) ^ 2) := by ring
          _ ≤ s ^ (-(0.05 * (J₁.card : ℝ))) * (N₁ ω ∅ : ℝ) :=
              mul_le_mul hleft hN0_ge (by positivity) (by positivity)
          _ ≤ (N₁ ω J₁ : ℝ) := hNJ1_lb
      have hprodR : ∏ j ∈ J, ((R₁ j).card : ℝ) = (rest.card : ℝ) ^ J.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hsd := hJside j hj; dsimp only [R₁, side₁] at hsd ⊢
        cases h : e₁ j with | inl _ => rw [h] at hsd; cases hsd | inr _ => rfl
      have hJ_card_le2 : J.card ≤ 2 := by
        have hinj : Set.InjOn (fun j =>
            match e₁ j with
            | .inr k => k
            | .inl _ => 0) (J : Set (Fin r₁s)) := by
          intro j₁ hj₁ j₂ hj₂ heq
          have hs1' := hJside j₁ hj₁; have hs2' := hJside j₂ hj₂
          dsimp only [side₁] at hs1' hs2'
          cases hleft : e₁ j₁ with
          | inl _ => rw [hleft] at hs1'; cases hs1'
          | inr k1 => cases hs_one : e₁ j₂ with
            | inl _ => rw [hs_one] at hs2'; cases hs2'
            | inr k2 =>
              dsimp only at heq; rw [hleft, hs_one] at heq; dsimp only at heq
              exact e₁.injective (by rw [hleft, hs_one, heq])
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_univ _).trans (by simp)
      rw [hp_eq, hprodR]
      have hJ_ge1 : 1 ≤ J.card := Finset.card_pos.mpr hJne
      have hs30_le_K : s ^ (0.30 : ℝ) ≤ (K : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)).trans hK_ge
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      interval_cases hJc : J.card
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hJc
        have hj₀J : j₀ ∈ J := hj₀ ▸ Finset.mem_singleton_self j₀
        have hsd := hJside j₀ hj₀J; dsimp only [side₁] at hsd
        cases hΦ₁_eq : e₁ j₀ with
        | inl _ => rw [hΦ₁_eq] at hsd; cases hsd
        | inr k₀ =>
          have hnum : (W.filter fun t =>
              p₁ t = p₁ ω ∧ ∀ j : ↥J, a₁ t j.val = a₁ ω j.val).card ≤
              rest.card := by
            have hsub : (W.filter fun t =>
                p₁ t = p₁ ω ∧ ∀ j : ↥J, a₁ t j.val = a₁ ω j.val) ⊆
                W.filter fun t => tripleCoord 0 t = ω.1 ∧
                  tripleCoord (if (k₀ == 0) then (otherCoords 0).1 else (otherCoords 0).2) t =
                    (if k₀ = 0 then ω.2.1 else ω.2.2) := by
              intro t ht
              obtain ⟨htW, hpt, hat⟩ := Finset.mem_filter.mp ht
              have hval := congrArg Subtype.val (hat ⟨j₀, hj₀J⟩)
              dsimp only [a₁] at hval; split at hval <;> rename_i h'
              · rw [hΦ₁_eq] at h'; cases h'
              · rw [hΦ₁_eq] at h'; cases h'; simp only [htW, hωW, ↓reduceDIte] at hval
                refine Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hpt).1, ?_⟩
                fin_cases k₀ <;> simpa [tripleCoord, otherCoords] using hval
            exact (Finset.card_le_card hsub).trans
              (card_filter_triple_two_coords_le hWsub 0 ω.1 _ (k₀ == 0))
          calc ((W.filter _).card : ℝ) / (N₁ ω J₁ : ℝ)
              ≤ (rest.card : ℝ) / ((c₃ / 2) * s ^ (-0.30 : ℝ) * (rest.card : ℝ) ^ 2) :=
                div_le_div₀ hRpos.le (by exact_mod_cast hnum) (by positivity) hNJ1_lb'
            _ = (2 / c₃) * s ^ (0.30 : ℝ) / (rest.card : ℝ) ^ 1 := by
                rw [Real.rpow_neg hs0.le]; field_simp
            _ ≤ max 1 (2 / c₃) * (K : ℝ) ^ 1 / (rest.card : ℝ) ^ 1 := by
                rw [pow_one, pow_one]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul (le_max_right _ _) hs30_le_K (by positivity) (by positivity)) hRpos.le
      · -- `J.card = 2`: both `k = 0` and `k = 1` appear in `J`, so at most `1` triple matches.
        have hex : ∀ k : Fin 2, ∃ j ∈ J, e₁ j = .inr k := by
          intro k
          by_contra hnone; push Not at hnone
          have hsub : J.image (fun j => match e₁ j with | .inr k' => k' | .inl _ => 0) ⊆
              Finset.univ.erase k := by
            intro k' hk'; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk'
            have hsd := hJside j hj; dsimp only [side₁] at hsd
            cases hΦ₁_eq : e₁ j with
            | inl _ => rw [hΦ₁_eq] at hsd; cases hsd
            | inr k'' =>
              refine Finset.mem_erase.mpr ⟨fun heq =>
                hnone j hj (heq ▸ hΦ₁_eq), Finset.mem_univ _⟩
          have hinj : Set.InjOn (fun j =>
              match e₁ j with
              | .inr k' => k'
              | .inl _ => 0) (J : Set (Fin r₁s)) := by
            intro j₁ hj₁ j₂ hj₂ heq
            have hs1' := hJside j₁ hj₁; have hs2' :=
                hJside j₂ hj₂; dsimp only [side₁] at hs1' hs2'
            cases hleft : e₁ j₁ with
            | inl _ => rw [hleft] at hs1'; cases hs1'
            | inr k1 => cases hs_one : e₁ j₂ with
              | inl _ => rw [hs_one] at hs2'; cases hs2'
              | inr k2 =>
                dsimp only at heq; rw [hleft, hs_one] at heq; dsimp only at heq
                exact e₁.injective (by rw [hleft, hs_one, heq])
          have hc1 : J.card ≤ (Finset.univ.erase k).card := by
            rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
          have hc2 : (Finset.univ.erase k).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨j₀, hj₀J, he₀⟩ := hex 0
        obtain ⟨j₁, hj₁J, he₁⟩ := hex 1
        have hnum : (W.filter fun t =>
            p₁ t = p₁ ω ∧ ∀ j : ↥J, a₁ t j.val = a₁ ω j.val).card ≤ 1 := by
          have hsub : (W.filter fun t =>
              p₁ t = p₁ ω ∧ ∀ j : ↥J, a₁ t j.val = a₁ ω j.val) ⊆
              W.filter fun t =>
                tripleCoord 0 t = ω.1 ∧ tripleCoord (otherCoords 0).1 t = ω.2.1 ∧
                tripleCoord (otherCoords 0).2 t = ω.2.2 := by
            intro t ht; obtain ⟨htW, hpt, hat⟩ := Finset.mem_filter.mp ht
            have hv0 := congrArg Subtype.val (hat ⟨j₀, hj₀J⟩)
            have hv1 := congrArg Subtype.val (hat ⟨j₁, hj₁J⟩)
            dsimp only [a₁] at hv0 hv1
            have ht21 : t.2.1 = ω.2.1 := by
              split at hv0 <;> rename_i h'
              · rw [he₀] at h'; cases h'
              · rw [he₀] at h'; cases h'; simpa [dite_eq_left htW, dite_eq_left hωW] using hv0
            have ht22 : t.2.2 = ω.2.2 := by
              split at hv1 <;> rename_i h'
              · rw [he₁] at h'; cases h'
              · rw [he₁] at h'; cases h'; simpa [dite_eq_left htW, dite_eq_left hωW] using hv1
            exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hpt).1, ht21, ht22⟩
          exact (Finset.card_le_card hsub).trans
            (card_filter_triple_all_coords_le 0 ω.1 ω.2.1 ω.2.2)
        calc ((W.filter _).card : ℝ) / (N₁ ω J₁ : ℝ)
            ≤ 1 / ((c₃ / 2) * s ^ (-0.30 : ℝ) * (rest.card : ℝ) ^ 2) :=
              div_le_div₀ zero_le_one (by exact_mod_cast hnum) (by positivity) hNJ1_lb'
          _ = (2 / c₃) * s ^ (0.30 : ℝ) / (rest.card : ℝ) ^ 2 := by
              rw [Real.rpow_neg hs0.le]; field_simp
          _ ≤ max 1 (2 / c₃) * (K : ℝ) ^ 2 / (rest.card : ℝ) ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              have hK2 : s ^ (0.30 : ℝ) ≤ (K : ℝ) ^ 2 :=
                hs30_le_K.trans (by nlinarith only [hK_ge1])
              exact mul_le_mul (le_max_right _ _) hK2 (by positivity) (by positivity)
    · -- `b = true`: `J` corresponds to a subset `I ⊆ Rem₁ = Fin 6 \ J₁` of `letters`-slots.
      let I : Finset (Fin 6) := J.biUnion fun j =>
          match e₁ j with
          | .inl m => {m.val}
          | .inr _ => ∅
      have hI_disj : Disjoint J₁ I := disjoint_left.mpr fun m hm1 hmI => by
        obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.mp hmI
        cases h : e₁ j with
        | inr _ => rw [h] at hmj; exact absurd hmj (Finset.notMem_empty _)
        | inl m' =>
          rw [h] at hmj; dsimp only at hmj; rw [Finset.mem_singleton] at hmj
          exact (Finset.mem_sdiff.mp m'.prop).2 (hmj ▸ hm1)
      have hI_card : I.card = J.card := by
        have hdis : (J : Set (Fin r₁s)).PairwiseDisjoint (fun j =>
            match e₁ j with | .inl m => ({m.val} : Finset (Fin 6)) | .inr _ => ∅) := by
          intro j₁ hj₁ j₂ hj₂ hne'
          have hleft := hJside j₁ hj₁; have hs_one :=
            hJside j₂ hj₂; dsimp only [side₁] at hleft hs_one
          cases he1 : e₁ j₁ with
          | inr _ => rw [he1] at hleft; cases hleft
          | inl m1 => cases he2 : e₁ j₂ with
            | inr _ => rw [he2] at hs_one; cases hs_one
            | inl m2 =>
              dsimp only [Function.onFun]; rw [he1, he2]; simp only [Finset.disjoint_singleton]
              intro heq; exact hne' (e₁.injective (by rw [he1, he2, Subtype.ext heq]))
        rw [Finset.card_biUnion hdis]
        calc ∑ j ∈ J, (match e₁ j with
              | .inl m => ({m.val} : Finset (Fin 6))
              | .inr _ => ∅).card
            = ∑ _j ∈ J, 1 := Finset.sum_congr rfl fun j hj => by
                have hleft := hJside j hj; dsimp only [side₁] at hleft
                cases he1 : e₁ j with | inr _ => rw [he1] at hleft; cases hleft | inl _ => rfl
          _ = J.card := by simp
      have hsub_JI : (W.filter fun t =>
          p₁ t = p₁ ω ∧ ∀ j : ↥J, a₁ t j.val = a₁ ω j.val) ⊆
          W.filter fun t => t.1 = ω.1 ∧ ∀ m ∈ J₁ ∪ I, c t m = c ω m := by
        intro t ht; obtain ⟨htW, hpt, hat⟩ := Finset.mem_filter.mp ht
        refine Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hpt).1, fun m hm => ?_⟩
        rcases Finset.mem_union.mp hm with hm1 | hmI
        · exact congrFun (Prod.mk.inj hpt).2 ⟨m, hm1⟩
        · obtain ⟨j, hjJ, hmj⟩ := Finset.mem_biUnion.mp hmI
          cases he : e₁ j with
          | inr _ => rw [he] at hmj; exact absurd hmj (Finset.notMem_empty _)
          | inl m' =>
            rw [he] at hmj; dsimp only at hmj; rw [Finset.mem_singleton] at hmj
            have hv := congrArg Subtype.val (hat ⟨j, hjJ⟩)
            dsimp only [a₁] at hv; split at hv <;> rename_i h'
            · rw [he] at h'; cases h'; simp only [htW, hωW, ↓reduceDIte] at hv; exact hmj ▸ hv
            · rw [he] at h'; cases h'
      have hmax_le : Φ₁ ω (J₁ ∪ I) ≤ Φ₁ ω J₁ := by
        have h := hpickJ₁_max ω (J₁ ∪ I)
        rwa [(Finset.mem_filter.mp hω₁).2] at h
      have hcard_u : (J₁ ∪ I).card = J₁.card + I.card := Finset.card_union_of_disjoint hI_disj
      dsimp only [Φ₁] at hmax_le; rw [hcard_u] at hmax_le
      have hrat_s := (score_maximizer_bounds hs1 hN0_pos hNJ1_pos hmax_ge0 hmax_le).2
      have hprodV : ∏ j ∈ J, ((R₁ j).card : ℝ) = (letters.card : ℝ) ^ J.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hsd := hJside j hj; dsimp only [R₁, side₁] at hsd ⊢
        cases h : e₁ j with | inr _ => rw [h] at hsd; cases hsd | inl _ => rfl
      rw [hp_eq, hprodV]
      calc ((W.filter _).card : ℝ) / (N₁ ω J₁ : ℝ)
          ≤ (N₁ ω (J₁ ∪ I) : ℝ) / (N₁ ω J₁ : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_JI)
              (Nat.cast_nonneg _)
        _ ≤ s ^ (-(0.05 * (I.card : ℝ))) := hrat_s
        _ = (s ^ (-0.05 : ℝ)) ^ J.card := by
            rw [hI_card, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; congr 1; ring
        _ ≤ ((K : ℝ) / (letters.card : ℝ)) ^ J.card :=
            pow_le_pow_left₀ (by positivity) hV_ratio _
        _ = 1 * (K : ℝ) ^ J.card / (letters.card : ℝ) ^ J.card := by rw [div_pow, one_mul]
        _ ≤ max 1 (2 / c₃) * (K : ℝ) ^ J.card / (letters.card : ℝ) ^ J.card :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  obtain ⟨F₁', B₁, hF₁'sub, hF₁'ge, _, hB₁card, hB₁cov⟩ :=
    insertion_capture_of_unif_subset hW₁_sub hρ₁_pos hW₁_dens p₁ z₁ hK1
      (fun j => by dsimp only [R₁]; cases e₁ j <;> assumption)
      side₁ a₁ (neg_ballOn marks _)
      (C_rat := max 1 (2 / c₃)) hsum₁ hrat₁
  have hB₁_le : (B₁.card : ℝ) ≤ s ^ (0.96 : ℝ) := by
    have hbig : 64 * (3 : ℝ) ^ r₁s * max 1 (2 * max 1 (2 / c₃) / ρ₁) *
        (3 + 32 * (r₁s : ℝ) * Real.log s) ≤ s ^ ((0.96 : ℝ) - 0.955) := by
      have h3p : (3 : ℝ) ^ r₁s ≤ (3 : ℝ) ^ (8 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) hr₁s_le
      have hC_le : max 1 (2 * max 1 (2 / c₃) / ρ₁) ≤
          max 1 (2 * max 1 (512 / c₃) / (c₃ / 4096)) := by
        refine max_le (le_max_left _ _) ((div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (max_le (le_max_left _ _)
            ((div_le_div_of_nonneg_right (by norm_num) hc₃.le).trans (le_max_right _ _)))
              (by norm_num))
          (by positivity) ((by linarith : c₃ / 4096 ≤ c₃ / 128).trans hρ₁_ge)).trans
            (le_max_right _ _))
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
      have hr_leR : (r₁s : ℝ) ≤ 8 := by exact_mod_cast hr₁s_le
      have hr₁s_le' : 3 + 32 * (r₁s : ℝ) * Real.log s ≤ 260 * (1 + Real.log s) := by
        nlinarith only [hr_leR, hlog_nn]
      calc 64 * (3 : ℝ) ^ r₁s * max 1 (2 * max 1 (2 / c₃) / ρ₁) *
          (3 + 32 * (r₁s : ℝ) * Real.log s)
          ≤ 64 * (3 : ℝ) ^ (8 : ℕ) * max 1 (2 * max 1 (512 / c₃) / (c₃ / 4096)) *
              (260 * (1 + Real.log s)) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h3p (by norm_num)) hC_le
              (by positivity) (by positivity)) hr₁s_le' (by positivity) (by positivity)
        _ = C_cap * (1 + Real.log s) := by dsimp only [C_cap]; ring
        _ ≤ C_big * (1 + Real.log s) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        _ ≤ s ^ (0.005 : ℝ) := hCbig_rpow
        _ = s ^ ((0.96 : ℝ) - 0.955) := by norm_num
    exact hB₁card.trans (capture_basis_le_rpow hs2 (by positivity) (by norm_num)
      (fun j => by dsimp only [R₁]; cases e₁ j <;> assumption)
      (fun j => by
        dsimp only [R₁]; cases e₁ j
        · exact hVle.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
        · exact hRle.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
      hK_le hbig)
  let D₁ := F₁'.image fun ω => z₁ (p₁ ω)
  have hD₁_cov : D₁ ⊆
      ballOn B₁ B₁.card + ballOn (ballOn marks (4 * radius)) (2 * D₁.card) := by
    intro d hd; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd; exact hB₁cov ω hω
  obtain ⟨hF₁_sub, _, hF₁_diff, hD₁_ball⟩ := signedBall_absorb_capture hD₁_cov
  let F_mid := marks ∪ B₁
  let r_mid := max (4 * radius) (B₁.card + 2 * D₁.card * (4 * radius))
  have hr_mid_le : (r_mid : ℝ) ≤ s ^ (6.1 : ℝ) * (radius : ℝ) := by
    have hD1_le : (D₁.card : ℝ) ≤ s ^ (6 : ℝ) := by
      have hleft : (D₁.card : ℝ) ≤ (W.card : ℝ) := by
        exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card (hF₁'sub.trans hW₁_sub))
      have hcardrest_le : (rest.card : ℝ) ^ 3 ≤ s ^ (6 : ℝ) := by
        calc (rest.card : ℝ) ^ 3 ≤ (s ^ (2 : ℝ)) ^ 3 := pow_le_pow_left₀ hRpos.le hRle 3
          _ = s ^ (6 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
      exact hleft.trans (hWcard_le.trans hcardrest_le)
    have hrc : (1 : ℝ) ≤ (radius : ℝ) := by exact_mod_cast hradius
    have hs6 : (1 : ℝ) ≤ s ^ (6 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    have hB1_6 : (B₁.card : ℝ) ≤ s ^ (6 : ℝ) :=
      hB₁_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    have hconst_le : (9 : ℝ) ≤ s ^ (0.1 : ℝ) :=
      (by norm_num : (9 : ℝ) ≤ 100).trans
        (h100_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
    have hs_le : (9 : ℝ) * s ^ (6 : ℝ) ≤ s ^ (6.1 : ℝ) := by
      calc (9 : ℝ) * s ^ (6 : ℝ) ≤ s ^ (0.1 : ℝ) * s ^ (6 : ℝ) :=
            mul_le_mul_of_nonneg_right hconst_le (by positivity)
        _ = s ^ (6.1 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    dsimp only [r_mid]; rw [Nat.cast_max]; refine max_le ?_ ?_
    · push_cast; nlinarith only [hs_le, hs6, hrc]
    · have hBr : (B₁.card : ℝ) ≤ s ^ (6 : ℝ) * (radius : ℝ) :=
        hB1_6.trans (le_mul_of_one_le_right (by positivity) hrc)
      have hDr : (D₁.card : ℝ) * (radius : ℝ) ≤ s ^ (6 : ℝ) * (radius : ℝ) :=
        mul_le_mul_of_nonneg_right hD1_le (by positivity)
      have hfourth : (2 : ℝ) * (D₁.card : ℝ) * (4 * (radius : ℝ)) =
          8 * ((D₁.card : ℝ) * (radius : ℝ)) := by ring
      have h9r : 9 * s ^ (6 : ℝ) * (radius : ℝ) ≤ s ^ (6.1 : ℝ) * (radius : ℝ) :=
        mul_le_mul_of_nonneg_right hs_le (by positivity)
      have h9s : 9 * s ^ (6 : ℝ) * (radius : ℝ) =
          s ^ (6 : ℝ) * (radius : ℝ) + 8 * (s ^ (6 : ℝ) * (radius : ℝ)) := by ring
      push_cast; linarith only [hBr, hDr, hfourth, h9r, h9s]
  have hF₁'_ge_R : (c₃ / 256) * (rest.card : ℝ) ^ 3 ≤ (F₁'.card : ℝ) := by
    have hleft : (ρ₁ / 2) * (W.card : ℝ) = (1 / 2 : ℝ) * (W₁.card : ℝ) := by
      dsimp only [ρ₁]
      calc ((W₁.card : ℝ) / (W.card : ℝ) / 2) * (W.card : ℝ)
          = (1 / 2 : ℝ) * (((W₁.card : ℝ) / (W.card : ℝ)) * (W.card : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (W₁.card : ℝ) := by rw [div_mul_cancel₀ _ hWpos.ne']
    linarith only [hF₁'ge, hleft, hW₁_ge]
  -- Split on `J₁.card ≤ 2` vs `3 ≤ J₁.card`.
  exact cover_of_three_captures hc₃ rfl (le_max_left _ _) hs10 hradius
    (le_trans (hradius.trans (Nat.le_mul_of_pos_left radius (by decide : 0 < 4))) (le_max_left _ _))
    hCbig_rpow h100_le hRne hV0 hF₁_sub (le_max_left _ _)
    ((by exact_mod_cast hF₁_diff : ((F_mid \ marks).card : ℝ) ≤
      (B₁.card : ℝ)).trans hB₁_le)
    hr_mid_le hRle hVle hK1 hK_ge hK_le hV_ratio hWsub hcV hsumW
    (hF₁'sub.trans hW₁_sub) hF₁'_ge_R (fun ω hω => by
      have h := hD₁_ball (Finset.mem_image_of_mem _ hω)
      dsimp only [z₁, p₁] at h; rwa [Finset.sum_coe_sort J₁ (fun m => c ω m)] at h)

end

end TripleSums
