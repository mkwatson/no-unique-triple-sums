/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Transfer
public import TripleSums.Cover
import all TripleSums.RectangleMatching

/-!
The four tests of Section 9 use a common set of marks. We price the resulting rules and deduce
the lower bound from the binary and ternary tests.
-/

@[expose] public section

namespace TripleSums
open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ## Numerical bounds for two rectangles -/

private lemma logarithmic_price {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (h : 53 * w + 25 * z < 41 * 1.41) :
    w * Real.log 8 + z * Real.log (8 / 3) < Real.sqrt 2 * Real.log 5 := by
  have hlog := Real.log_lt_log (by positivity) (by norm_num :
    (8 : ℝ) ^ (41 : ℕ) < 5 ^ (53 : ℕ))
  have hlog' := Real.log_lt_log (by positivity) (by norm_num :
    ((8 : ℝ) / 3) ^ (41 : ℕ) < 5 ^ (25 : ℕ))
  rw [Real.log_pow, Real.log_pow] at hlog hlog'
  push_cast at hlog hlog'
  have hsqrt : (1.41 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlog'' := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  linarith only [mul_le_mul_of_nonneg_left hlog.le hw, mul_le_mul_of_nonneg_left hlog'.le hz,
    mul_lt_mul_of_pos_right h hlog'', mul_lt_mul_of_pos_right hsqrt hlog'']

private lemma second_width {w k i j : ℝ}
    (hw : 0 ≤ w) (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hn : 3.28 ≤ w + k + i + j) (hx : 1.09 ≤ w + k)
    (hdeg : w ^ 2 + k ^ 2 + w * i + k * j ≤ 2)
    (hint : 2 * w * i + k * (k + j) ≤ 2)
    (hind : w * i + max w k * j ≤ 1) : 2 * w < k := by
  have hx' : w + k ≤ 2 := by
    nlinarith [sq_nonneg (w - k), mul_nonneg hw hi, mul_nonneg hk hj]
  have hw' : w < k := by
    by_contra! h
    rw [max_eq_left h] at hind
    linarith only [hind, mul_le_mul_of_nonneg_right hn (add_nonneg hw hk),
      mul_le_mul_of_nonneg_right h (add_nonneg hi hj),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'), hx]
  rw [max_eq_right hw'.le] at hind
  by_contra! h
  have hcross : w * (3.28 - w - 2 * k) + k ^ 2 ≤ 1 := by
    have hn' := mul_le_mul_of_nonneg_left hn hw
    rcases le_total j k with hjk | hjk
    · linarith only [hn', hint, mul_nonneg (sub_nonneg.mpr hjk) (sub_nonneg.mpr h)]
    · linarith only [hn', hind, mul_nonneg (sub_nonneg.mpr hjk) (sub_nonneg.mpr hw'.le)]
  rcases le_total w 0.545 with hfst | hfst
  · linarith only [hcross, mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ k + 1.09 - 3 * w by linarith), sq_nonneg (w - 0.27)]
  · have hw_le : w ≤ 1 := by linarith
    linarith only [hcross, sq_nonneg (k - w),
      mul_nonneg (sub_nonneg.mpr hfst) (sub_nonneg.mpr hw_le), hfst]

/-- Bounds on the four part sizes and their logarithmic cost under the degree inequalities. -/
theorem two_rectangle_prices {w k i j : ℝ}
    (hw : 0 ≤ w) (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hn : 3.28 ≤ w + k + i + j) (hx : 1.09 ≤ w + k)
    (hdeg : w ^ 2 + k ^ 2 + w * i + k * j ≤ 2)
    (hint : 2 * w * i + k * (k + j) ≤ 2)
    (hind : w * i + max w k * j ≤ 1) :
    w < 0.323 ∧ 0.98 ≤ i ∧ k + j ≤ 2.30 - 2.13 * w ∧
    4 * w + 3 * j < 3.28 ∧ 2 * (w + k) + j < 3.28 ∧
    w * Real.log 8 + (k + j) * Real.log (8 / 3) < Real.sqrt 2 * Real.log 5 := by
  have hkw := second_width hw hk hi hj hn hx hdeg hint hind
  have hD : (k - 2 * w) * (k + j) ≤ 2 - 6.56 * w + 2 * w ^ 2 := by
    linarith only [hint, mul_le_mul_of_nonneg_left hn hw]
  have hK : k * (k - 2 * w) ≤ 2 - 6.56 * w + 2 * w ^ 2 := by
    linarith only [hD, mul_nonneg hj (sub_nonneg.mpr hkw.le)]
  have hsmall : w < 0.323 := by
    have hw1 : w ≤ 1 := by
      nlinarith only [hdeg, hkw, hw, mul_nonneg hw hi, mul_nonneg hk hj, sq_nonneg (w - 1),
        mul_nonneg (sub_nonneg.mpr hkw.le) (show 0 ≤ k + 2 * w by linarith)]
    have h := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ k - 3 * w + 1.09 by linarith)
    by_contra! hnw
    linarith only [hnw, hK, h, sq_nonneg (w - 0.323)]
  have hd : 0 < 1.09 - 3 * w := by linarith
  have hD' : (1.09 - 3 * w) * (k + j) ≤ 2 - 6.56 * w + 2 * w ^ 2 := by
    linarith only [hD, mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hk hj)]
  have hs : k + j ≤ 2.30 - 2.13 * w := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hD', sq_nonneg (w - 2.6617 / 8.78)]
  have hwing : 4 * w + 3 * j < 3.28 := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [hD', mul_le_mul_of_nonneg_left hx hd.le, sq_nonneg (w - 7.60 / 30)]
  have hcore : 2 * (w + k) + j < 3.28 := by
    have hb : w + k < 1.5 := by
      by_contra! h
      linarith only [hK, mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ k - 3 * w + 1.5 by linarith), hw, sq_nonneg w]
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hkw.le)
    linarith only [hD, mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ 2.19 - k + w by linarith), sq_nonneg (w - 0.55)]
  exact ⟨hsmall, by linarith, hs, hwing, hcore,
    logarithmic_price hw (add_nonneg hk hj) (by linarith)⟩

attribute [local irreducible] Cost2 cost2Ball

variable [Finite G]

/-- One set of at most `56 * q * c` marks gives binary rules for all four tests on separated
subsets of the two rectangles. -/
theorem two_rectangle_rules {A E V W K I J : Finset G}
    (hu : Uniform A 3 2) (hzero : 0 ∈ E) (hsym : -E = E)
    (hV : V = (W ∪ K) ∪ (I ∪ J)) (hW : 0 ∈ W)
    (hWK : Disjoint W K) (hIJ : Disjoint I J) (hXY : Disjoint (W ∪ K) (I ∪ J))
    (hcov : A ⊆ ((W + V) ∪ (K + (K ∪ J))) + E)
    {l : ℕ} (hl : 0 < l) (hdom : 2 ^ l * (l • E).card ^ 2 < 3 ^ l)
    (hsmall : ((3 * l) • E).card < (Nat.card G).minFac)
    {c d q : ℕ} (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q) :
    ∃ P : Finset G, P.card ≤ 56 * q * c ∧
      let F := cost2Ball E P 500
      let X := W ∪ K
      let m := 7 * (2 * (7 * d ^ 7) + 1) ^ 6
      let nbr (S : Finset G) (x : G) :=
        nbhdIn S (fun a b => (A ∩ ({a + b} + E)).Nonempty) x
      let test (x : G) (D B T : Finset G) :=
        m < (nbr D x).card ∧ m < (B.filter fun b => m < (nbr T b).card).card
      let rule (x u v : G) := x + x - (u + v) ∈ F ∧ (u ≠ x ∨ v ≠ x)
      ∀ W' ⊆ W, ∀ K' ⊆ K, ∀ I' ⊆ I, ∀ J' ⊆ J,
        (∀ y ∈ (W' ∪ K') ∪ (I' ∪ J'), ∀ z ∈ V, y - z ∈ F → y = z) →
        let loss := ∃ y ∈ I' ∪ J', y ∈ X + X + F
        (∀ a ∈ W, a ≠ 0 → test a I' K' J' →
          ∃ u ∈ V, ∃ v ∈ V, rule a u v ∧
            ((u ∈ W ∧ v ∈ W) ∨ v = 0) ∧ (u ∈ I ∪ J → loss)) ∧
        (∀ b ∈ K, test b J' W' I' →
          ∃ u ∈ V, ∃ v ∈ V, rule b u v ∧
            ((u ∈ X ∧ v ∈ X) ∨ v = 0) ∧ (u ∈ I ∪ J → loss)) ∧
        (∀ i ∈ I, test i W' K' J' →
          ∃ u ∈ V, ∃ v ∈ V, rule i u v) ∧
        (∀ j ∈ J, test j K' W' I' →
          ∃ u ∈ V, ∃ v ∈ V, rule j u v ∧ (u ∈ I → v ∈ W) ∧
            (v ∈ I → u ∈ W)) := by
  have h : Parts V W K I J := ⟨hV, hW, hWK, hIJ, hXY⟩
  have hs (x) (hx : x ∈ E) : -x ∈ E := by
    rw [← hsym]
    exact neg_mem_neg hx
  have zV : 0 ∈ V := by rw [hV]; simp [hW]
  obtain ⟨P, hP, hp⟩ := four_passes hzero hs zV hc hd hcd hq
  obtain ⟨hc', hv'⟩ := h.cover hcov
  have he := project_exit hu hs hc' hv' hl hdom hsmall
  refine ⟨P, hP, ?_⟩
  intro F X m nbr test rule W' hW' K' hK' I' hI' J' hJ' hsep loss
  let S := (W' ∪ K') ∪ (I' ∪ J')
  have hS : S ⊆ V := by
    rw [hV]
    exact union_subset_union (union_subset_union hW' hK') (union_subset_union hI' hJ')
  have hW_sub : W' ⊆ S := Subset.trans subset_union_left subset_union_left
  have hK_sub : K' ⊆ S := Subset.trans subset_union_right subset_union_left
  have hI_sub : I' ⊆ S := Subset.trans subset_union_left subset_union_right
  have hJ_sub : J' ⊆ S := Subset.trans subset_union_right subset_union_right
  have hw0 : 0 ∉ K := disjoint_left.mp hWK hW
  have hy0 : 0 ∉ I ∪ J := disjoint_left.mp hXY (mem_union_left _ hW)
  obtain ⟨w, k, i, j⟩ := h.weights 4 3
  have run := fun {x : G} (hx : x ∈ V) {D B T : Finset G} (hD : D ⊆ S) (hB : B ⊆ S)
    (hT : T ⊆ S) (ht : test x D B T) =>
      four_cancellations hzero zV he hp hx hS hD hB hT hsep ht
  have hloss {y z t : G} (hy : y ∈ I' ∪ J') (hz : z ∈ I' ∪ J') (ht : t ∈ I' ∪ J')
      (h' : y ∈ X + X + F ∨ z ∈ X + X + F ∨ t ∈ X + X + F) : loss := by
    rcases h' with e | e | e
    · exact ⟨y, hy, e⟩
    · exact ⟨z, hz, e⟩
    · exact ⟨t, ht, e⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hx0 ht
    obtain ⟨y, hy, z, hz, b, hb, t, ht, hr⟩ :=
      run (x := x) (by rw [hV]; simp [hx]) hI_sub hK_sub hJ_sub ht
    have ey := i _ (hI' hy)
    have ez := i _ (hI' hz)
    have eb := k _ (hK' hb)
    have et := j _ (hJ' ht)
    obtain ⟨a, ha, v, hv, er, es⟩ := h.slot_rule hx0 hr (by norm_num [w x hx, ey, ez, eb, et])
    refine ⟨a, ha, v, hv, er, ?_⟩
    rcases es with es | ⟨e, es⟩
    · have hh := es 4 3 (by decide)
      have hab := first_slots (W := W) (K := K) (I := I) (a := a) (c := v) (by omega)
      exact ⟨Or.inl hab, fun h' => (disjoint_left.mp hXY (mem_union_left _ hab.1) h').elim⟩
    · exact ⟨Or.inr e, fun h' => hloss (mem_union_left _ hy) (mem_union_left _ hz)
        (mem_union_right _ ht) (es (mem_union_left _ (hI' hy)) (mem_union_left _ (hI' hz))
          (mem_union_right _ (hJ' ht)) h')⟩
  · intro x hx ht
    have hx0 : x ≠ 0 := fun e => hw0 (e ▸ hx)
    obtain ⟨y, hy, z, hz, b, hb, t, ht, hr⟩ :=
      run (x := x) (by rw [hV]; simp [hx]) hJ_sub hW_sub hI_sub ht
    have ey := j _ (hJ' hy)
    have ez := j _ (hJ' hz)
    have eb := w _ (hW' hb)
    have et := i _ (hI' ht)
    obtain ⟨a, ha, v, hv, er, es⟩ := h.slot_rule hx0 hr (by norm_num [k x hx, ey, ez, eb, et])
    refine ⟨a, ha, v, hv, er, ?_⟩
    rcases es with es | ⟨e, es⟩
    · have hh := es 4 3 (by decide)
      have hab := core_slots (W := W) (K := K) (I := I) (a := a) (c := v) (by omega)
      exact ⟨Or.inl hab, fun h' => (disjoint_left.mp hXY hab.1 h').elim⟩
    · exact ⟨Or.inr e, fun h' => hloss (mem_union_right _ hy) (mem_union_right _ hz)
        (mem_union_left _ ht) (es (mem_union_right _ (hJ' hy)) (mem_union_right _ (hJ' hz))
          (mem_union_left _ (hI' ht)) h')⟩
  · intro x hx ht
    have hx0 : x ≠ 0 := fun e => hy0 (mem_union_left _ (e ▸ hx))
    obtain ⟨y, hy, z, hz, b, hb, t, ht, hr⟩ :=
      run (x := x) (by rw [hV]; simp [hx]) hW_sub hK_sub hJ_sub ht
    obtain ⟨a, ha, v, hv, er, _⟩ := h.slot_rule hx0 hr (by
      norm_num [i x hx, w _ (hW' hy), w _ (hW' hz), k _ (hK' hb), j _ (hJ' ht)])
    exact ⟨a, ha, v, hv, er⟩
  · intro x hx ht
    have hx0 : x ≠ 0 := fun e => hy0 (mem_union_right _ (e ▸ hx))
    obtain ⟨y, hy, z, hz, b, hb, t, ht, hr⟩ :=
      run (x := x) (by rw [hV]; simp [hx]) hK_sub hW_sub hI_sub ht
    obtain ⟨a, ha, v, hv, er, es⟩ := h.slot_rule hx0 hr (by
      norm_num [j x hx, k _ (hK' hy), k _ (hK' hz), w _ (hW' hb), i _ (hI' ht)])
    refine ⟨a, ha, v, hv, er, ?_⟩
    rcases es with es | ⟨e, _⟩
    · obtain ⟨hw, hk, hi, _⟩ := h.weights 2 1
      have hh := es 2 1 (by decide)
      simp only [hk _ (hK' hy), hk _ (hK' hz), hw _ (hW' hb), hi _ (hI' ht)] at hh
      exact extra_partner (K := K) (by omega) hi
    · subst v
      exact ⟨fun _ => hW, fun hv => (hy0 (mem_union_left _ hv)).elim⟩

/-- The least prime factor times the product of prices on `B` is bounded in terms of the radix,
the number of roots in `V` and the two error sets. -/
theorem priced_rule_bound {A V B R D₀ D₁ : Finset G} {r₀ r₁ b : ℕ}
    (hA : A.Nonempty) (hu : Uniform A 3 2) (hb : 2 ≤ b)
    (hB : B ⊆ V) (_hR : R ⊆ V)
    (rule word : G → Multiset G) (price : G → ℝ)
    (hpos : ∀ a ∈ B, 0 < price a ∧ price a ≤ 1)
    (hbase : ∀ a ∈ B, word a = {a})
    (hsupp : ∀ v ∈ V, ∀ a ∈ word v, a ∈ B)
    (hprice : ∀ v ∈ V, ((word v).map price).sum ≤ 1)
    (hlen : ∀ v ∈ V \ R, (rule v).card = b)
    (hout : ∀ v ∈ V \ R, ∀ u ∈ rule v, u ∈ V)
    (hpath : ∀ S ⊆ V \ R, S.Nonempty → ∃ v ∈ S, ∃ u ∈ rule v, u ∉ S)
    (hcov : A ⊆ V + V + (signedBall r₀ D₀ + signedBall r₁ D₁))
    (hexp : ∀ v ∈ V, v - (word v).sum ∈ signedBall r₀ D₀ + signedBall r₁ D₁)
    (heq : ∀ v ∈ V \ R,
      b • v - (rule v).sum ∈ signedBall r₀ D₀ + signedBall r₁ D₁) :
    let e := D₀.card + D₁.card
    ((Nat.card G).minFac : ℝ) * ∏ a ∈ B, price a ≤
      (b : ℝ) ^ B.card * 6 ^ (R.card + e) *
        (((B.card : ℝ) + e + 1) * (2 * b + 18)) ^ e *
        (1 + (r₀ : ℝ)) ^ D₀.card * (1 + (r₁ : ℝ)) ^ D₁.card := by
  refine weighted_rule_bound hA hu hb hB rule word price (fun _ => 1) (fun _ _ => le_rfl)
    hpos hbase hsupp hprice ?_ ?_ ?_ hout hpath hcov hexp ?_
  · intro x hx; rw [hlen _ hx]; omega
  · intro x hx; simp [hlen _ hx]
  · intro x hx; simp [Multiset.map_const', hlen _ hx]
  intro x hx
  rw [hlen _ hx]
  exact heq _ hx

/-! ## Costs for a separated alphabet -/

section Estimates

variable {A V W K I J R F D₀ D₁ : Finset G} {t r₀ r₁ : ℕ} {B : Finset G}

lemma log_price_of_radix {b : ℕ} (hb : 2 ≤ b) (hb3 : b ≤ 3)
    (hA : A.Nonempty) (hu : Uniform A 3 2)
    (hF_mem : 0 ∈ F) (hs : ∀ x ∈ F, -x ∈ F) (zV : 0 ∈ V)
    (zR : 0 ∈ R) (ht : 0 < t) (hm : ∀ x ∈ V \ R,
        ∃ a ∈ V, a ≠ x ∧ ∃ z ∈ (b - 1) • V,
          b • x - (a + z) ∈ F) (hsf : Apart V R F t)
    (herr : F ⊆ signedBall r₀ D₀ + signedBall r₁ D₁) (hcov : A ⊆ V + V + F)
    (hB : B ⊆ V) (word : G → Multiset G) (price : G → ℝ)
    (hpos : ∀ a ∈ B, 0 < price a ∧ price a ≤ 1)
    (hbase : ∀ a ∈ B, word a = {a})
    (hsupp : ∀ v ∈ V, ∀ a ∈ word v, a ∈ B)
    (hprice : ∀ v ∈ V, ((word v).map price).sum ≤ 1)
    (hexp : ∀ v ∈ V, v - (word v).sum ∈ F) :
    Real.log ((Nat.card G).minFac : ℝ) ≤
      (∑ a ∈ B, Real.log (b / price a)) +
        coverCharge V.card R.card t D₀.card D₁.card r₀ r₁ := by
  obtain ⟨U, f, hU, hcard, hlen, hout, hpath, heq⟩ :=
    radix_paths (b := b) (by omega) (by omega) hF_mem hs zV zR ht hm hsf
  have hp := priced_rule_bound hA hu hb hB hU f word price hpos hbase hsupp hprice
    hlen hout hpath (hcov.trans (add_subset_add_left herr))
    (fun v hv => herr (hexp v hv)) (fun v hv => herr (heq v hv))
  exact price_log hb hb3 ht hB price hpos hcard hp

/-- Use one family of binary rules with four choices of the base and its prices. -/
lemma binary_costs (hA : A.Nonempty) (hu : Uniform A 3 2)
    (hF_mem : 0 ∈ F) (hs : ∀ x ∈ F, -x ∈ F) (zV : 0 ∈ V)
    (zR : 0 ∈ R) (ht : 0 < t) (hm : BinaryMoves V R F) (hsf : Apart V R F t)
    (herr : F ⊆ signedBall r₀ D₀ + signedBall r₁ D₁) (hcov : A ⊆ V + V + F) :
    let P := Real.log ((Nat.card G).minFac : ℝ) -
      coverCharge V.card R.card t D₀.card D₁.card r₀ r₁
    P ≤ V.card * Real.log 2 ∧
    (∀ B ⊆ V, V ⊆ (4 : ℕ) • B + F → P ≤ B.card * Real.log 8) ∧
    (∀ X J : Finset G, Disjoint X J → X ∪ J ⊆ V → V ⊆ X ∪ J ∪ (X + X + F) →
      P ≤ (2 * (X.card : ℝ) + J.card) * Real.log 2) ∧
    (∀ W B : Finset G, Disjoint W B → W ∪ B ⊆ V →
      V ⊆ W ∪ B ∪ ((2 : ℕ) • W + (W ∪ B) + F) →
      P ≤ W.card * Real.log 16 + B.card * Real.log (8 / 3)) := by
  intro P
  have applyPrice (B : Finset G) (hB : B ⊆ V) (p : G → ℝ)
      (hp : ∀ a ∈ B, 0 < p a ∧ p a ≤ 1)
      (w : ∀ v ∈ V, v ∉ B → ∃ u : Multiset G, (∀ a ∈ u, a ∈ B) ∧
        (u.map p).sum ≤ 1 ∧ v - u.sum ∈ F) :
      P ≤ ∑ a ∈ B, Real.log (2 / p a) := by
    have all (v) (hv : v ∈ V) : ∃ u : Multiset G, (v ∈ B → u = {v}) ∧
        (∀ a ∈ u, a ∈ B) ∧ (u.map p).sum ≤ 1 ∧ v - u.sum ∈ F := by
      by_cases vb : v ∈ B
      · exact ⟨{v}, fun _ => rfl, by simpa using vb, by simpa using (hp v vb).2, by simpa⟩
      obtain ⟨u, hu⟩ := w v hv vb
      exact ⟨u, fun h => (vb h).elim, hu⟩
    choose! word hbase hsupp hp' he using all
    exact sub_le_iff_le_add.mpr (log_price_of_radix (b := 2) le_rfl
      (by decide) hA hu hF_mem hs zV zR ht hm.changed hsf herr hcov hB
      word p hp (fun a ha => hbase a (hB ha) ha) hsupp hp' he)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using applyPrice V (Subset.refl _) (fun _ => 1) (by simp)
      (fun v hv hv' => (hv' hv).elim)
  · intro B hB hexp
    rw [show (4 : ℕ) • B = B + B + (B + B) by rw [show 4 = 2 + 2 by decide, add_smul, two_smul]]
      at hexp
    have h := applyPrice B hB (fun _ => 1/4) (by norm_num) (by
      intro v hv _
      obtain ⟨s, hs, e, he, rfl⟩ := mem_add.mp (hexp hv)
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hs
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
      obtain ⟨c, hc, d, hd, rfl⟩ := mem_add.mp hy
      refine ⟨{a,b,c,d}, ?_, ?_, ?_⟩
      · simp [Multiset.insert_eq_cons, ha, hb, hc, hd]
      · norm_num [Multiset.insert_eq_cons]
      · simpa [Multiset.insert_eq_cons, add_assoc, add_left_comm, add_comm] using he)
    norm_num at h
    exact h
  · intro X J hdis hB hexp
    let p (a : G) : ℝ := if a ∈ X then 1/2 else 1
    have h := applyPrice (X ∪ J) hB p (by intro a _; unfold p; split <;> norm_num) (by
      intro v hv hn
      obtain ⟨s, hs, e, he, rfl⟩ := mem_add.mp ((mem_union.mp (hexp hv)).resolve_left hn)
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
      refine ⟨{a,b}, ?_, ?_, ?_⟩
      · simp [Multiset.insert_eq_cons, ha, hb]
      · norm_num [Multiset.insert_eq_cons, p, ha, hb]
      · simpa [Multiset.insert_eq_cons] using he)
    rw [sum_union hdis] at h
    have hlog_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [add_mul, mul_comm 2 (X.card : ℝ), mul_assoc, ← hlog_eq]
    refine h.trans_eq (congrArg₂ (· + ·) ?_ ?_)
    · rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun a ha => by norm_num [p, ha]
    · rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun a ha => by norm_num [p, disjoint_left.mp hdis.symm ha]
  · intro W B hdis hB hexp
    let p (a : G) : ℝ := if a ∈ W then 1/8 else 3/4
    have h := applyPrice (W ∪ B) hB p (by intro a _; unfold p; split <;> norm_num) (by
      intro v hv hn
      obtain ⟨s, hs, e, he, rfl⟩ := mem_add.mp ((mem_union.mp (hexp hv)).resolve_left hn)
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
      rw [two_smul] at ha
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp ha
      refine ⟨{x,y,b}, ?_, ?_, ?_⟩
      · simpa [Multiset.insert_eq_cons] using
          And.intro (mem_union_left B hx) (And.intro (mem_union_left B hy) hb)
      · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton, p, ite_eq_left hx, ite_eq_left hy]
        split <;> norm_num
      · simpa [Multiset.insert_eq_cons, add_assoc] using he)
    rw [sum_union hdis] at h
    refine h.trans_eq (congrArg₂ (· + ·) ?_ ?_)
    · rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun a ha => by norm_num [p, ha]
    · rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun a ha => by norm_num [p, disjoint_left.mp hdis.symm ha]

/-- Remove the prescribed roots from the four sets of test neighbours. -/
theorem rectangle_moves {A E V W K I J : Finset G}
    (hu : Uniform A 3 2) (hzero : 0 ∈ E) (hsym : -E = E)
    (hV : V = (W ∪ K) ∪ (I ∪ J)) (hW : 0 ∈ W)
    (hWK : Disjoint W K) (hIJ : Disjoint I J) (hXY : Disjoint (W ∪ K) (I ∪ J))
    (hcov : A ⊆ ((W + V) ∪ (K + (K ∪ J))) + E)
    {l : ℕ} (hl : 0 < l) (hdom : 2 ^ l * (l • E).card ^ 2 < 3 ^ l)
    (hsmall : ((3 * l) • E).card < (Nat.card G).minFac)
    {c d q : ℕ} (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q) :
    ∃ P : Finset G, P.card ≤ 56 * q * c ∧
      let m := 7 * (2 * (7 * d ^ 7) + 1) ^ 6
      let nbr (S : Finset G) (x : G) :=
        nbhdIn S (fun a b => (A ∩ ({a + b} + E)).Nonempty) x
      let test (x : G) (D B T : Finset G) :=
        m < (nbr D x).card ∧ m < (B.filter fun b => m < (nbr T b).card).card
      ∀ (R F : Finset G) (t : ℕ), 0 ∈ F → 0 ∈ R → cost2Ball E P 500 ⊆ F →
        Apart V R F t →
        (∀ a ∈ W \ R, test a (I \ R) (K \ R) (J \ R)) →
        (∀ b ∈ K \ R, test b (J \ R) (W \ R) (I \ R)) →
        (∀ i ∈ I \ R, test i (W \ R) (K \ R) (J \ R)) →
        (∀ j ∈ J \ R, test j (K \ R) (W \ R) (I \ R)) →
        BinaryMoves V R F := by
  obtain ⟨P, hP, hp⟩ := two_rectangle_rules hu hzero hsym hV hW hWK hIJ hXY hcov
    hl hdom hsmall hc hd hcd hq
  refine ⟨P, hP, ?_⟩
  intro m nbr test R F t hzeroBound zR hF hap tw tk ti tj
  have sep (y) (hy : y ∈ ((W \ R) ∪ (K \ R)) ∪ ((I \ R) ∪ (J \ R)))
      (z) (hz : z ∈ V) (h : y - z ∈ cost2Ball E P 500) : y = z := by
    have hy' : y ∈ V \ R := by rw [hV]; simp only [mem_union, mem_sdiff] at hy ⊢; tauto
    by_contra hne
    apply hap y hy' z hz hne 1 one_pos (Nat.one_le_pow _ _ (by decide))
    rw [one_smul]
    apply nsmul_subset_nsmul_of_zero hzeroBound (r := 1) (Nat.one_le_iff_ne_zero.mpr
      (by positivity))
    simpa using hF h
  obtain ⟨rw', rk, ri, rj⟩ := hp (W \ R) sdiff_subset (K \ R) sdiff_subset
    (I \ R) sdiff_subset (J \ R) sdiff_subset sep
  intro x hx
  obtain ⟨hx, hnr⟩ := mem_sdiff.mp hx
  rw [hV, mem_union, mem_union, mem_union] at hx
  rcases hx with (h | h) | h | h
  · obtain ⟨a, ha, b, hb, ⟨he, hn⟩, _⟩ :=
      rw' x h (fun h => hnr (h.symm ▸ zR)) (tw x (mem_sdiff.mpr ⟨h, hnr⟩))
    exact ⟨a, ha, b, hb, hF he, hn⟩
  · obtain ⟨a, ha, b, hb, ⟨he, hn⟩, _⟩ := rk x h (tk x (mem_sdiff.mpr ⟨h, hnr⟩))
    exact ⟨a, ha, b, hb, hF he, hn⟩
  · obtain ⟨a, ha, b, hb, he, hn⟩ := ri x h (ti x (mem_sdiff.mpr ⟨h, hnr⟩))
    exact ⟨a, ha, b, hb, hF he, hn⟩
  · obtain ⟨a, ha, b, hb, ⟨he, hn⟩, _⟩ := rj x h (tj x (mem_sdiff.mpr ⟨h, hnr⟩))
    exact ⟨a, ha, b, hb, hF he, hn⟩

lemma triple_lower_of_log {P : ℕ} {s ε : ℝ} (hp : 0 < P) (he : 0 < ε)
    (h : Real.log (P : ℝ) ≤ (Real.sqrt 2 + ε) * Real.log 5 * s) :
    (1 / 2 - ε) * (Real.log (P : ℝ) / Real.log 5) ^ 2 ≤ s ^ 2 := by
  have hlog' := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  have hP : 1 ≤ (P : ℝ) := by exact_mod_cast hp
  have hlog := div_nonneg (Real.log_nonneg hP) hlog'.le
  have hb := (div_le_iff₀ hlog').mpr (h.trans_eq (mul_right_comm _ _ _))
  rcases le_total (1 / 2 - ε) 0 with hε | hε
  · exact (mul_nonpos_of_nonpos_of_nonneg hε (sq_nonneg _)).trans (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog hb 2) hε).trans ?_
  rw [mul_pow, ← mul_assoc]
  apply mul_le_of_le_one_left (sq_nonneg _)
  have hbound := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlt : Real.sqrt 2 ≤ 2 := by nlinarith [sq_nonneg (Real.sqrt 2 - 2)]
  have hge : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  linarith only [hbound, mul_le_mul_of_nonneg_right hlt he.le, congrArg (· * ε) hbound,
    mul_le_mul_of_nonneg_right hge (sq_nonneg ε), sq_nonneg ε, pow_nonneg he.le 3]

private lemma double_core_price {w k i j : ℝ}
    (hw : 0 ≤ w) (hk : 0 ≤ k) (hj : 0 ≤ j) (hw' : w < 0.323)
    (hn : 3.28 ≤ w + k + i + j) (hx : 1.09 ≤ w + k)
    (hint : 2 * w * i + k * (k + j) ≤ 2) :
    (1.0001 * w + 0.0001) * Real.log 16 +
      (1.0001 * (k + j) + 0.0001) * Real.log (8 / 3) < Real.sqrt 2 * Real.log 5 := by
  have hD : (1.09 - 3 * w) * (k + j) ≤ 2 - 6.56 * w + 2 * w ^ 2 := by
    linarith only [hint, mul_le_mul_of_nonneg_left hn hw,
      mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hk hj)]
  have line : 71 * w + 25 * (k + j) ≤ 56 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1.09 - 3 * w by linarith)
    linarith only [hD, sq_nonneg (w - 3.2556 / 13.04)]
  have hlog := Real.log_lt_log (by positivity) (by norm_num :
    (16 : ℝ) ^ (41 : ℕ) < 5 ^ (71 : ℕ))
  have hlog' := Real.log_lt_log (by positivity) (by norm_num :
    ((8 : ℝ) / 3) ^ (41 : ℕ) < 5 ^ (25 : ℕ))
  rw [Real.log_pow, Real.log_pow] at hlog hlog'
  push_cast at hlog hlog'
  have hsqrt : (1.41 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlog'' := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  linarith only [mul_le_mul_of_nonneg_left hlog.le (show 0 ≤ 1.0001 * w + 0.0001 by positivity),
    mul_le_mul_of_nonneg_left hlog'.le (show 0 ≤ 1.0001 * (k + j) + 0.0001 by positivity),
    mul_le_mul_of_nonneg_right line hlog''.le, mul_lt_mul_of_pos_right hsqrt hlog'', hlog'']
/-- Sharp lower bound for the binary cases of the expansion argument. -/
theorem sharp_of_binary (hA : A.Nonempty) (hu : Uniform A 3 2)
    (hF_mem : 0 ∈ F) (hs : ∀ x ∈ F, -x ∈ F) (zV : 0 ∈ V)
    (zR : 0 ∈ R) (ht : 0 < t) (hm : BinaryMoves V R F) (hsf : Apart V R F t)
    (herr : F ⊆ signedBall r₀ D₀ + signedBall r₁ D₁) (hcov : A ⊆ V + V + F)
    {ε : ℝ} (hε : 0 < ε)
    (hsize : SmallExpansion V F (Real.sqrt (A.card : ℝ)))
    (hc : coverCharge V.card R.card t D₀.card D₁.card r₀ r₁ ≤
      ε * Real.log 5 * Real.sqrt (A.card : ℝ)) :
    (1 / 2 - ε) * (Real.log ((Nat.card G).minFac : ℝ) / Real.log 5) ^ 2 ≤ (A.card : ℝ) := by
  let s := Real.sqrt (A.card : ℝ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hlog_nn' : 0 ≤ Real.log 2 := by positivity
  have hlog_nn : 0 ≤ Real.log 8 := by positivity
  have hLogRatio := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8 / 3)
  have hnonneg_eighth' : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hnonneg_right' := mul_le_mul_of_nonneg_right log2_threshold.le hs0
  obtain ⟨base, four, pair, wing⟩ := binary_costs hA hu hF_mem hs zV zR ht hm hsf herr hcov
  refine (triple_lower_of_log (Nat.minFac_pos _) hε ?_).trans_eq (Real.sq_sqrt (by positivity))
  rcases hsize with h | ⟨B, hb, h, hx⟩ | ⟨X, J, hd, hb, hx, h⟩ |
    ⟨W, B, hd, hb, hx, w, k, i, j, hw, hk, hi, hj,
      hw', hb', hn, hX, hdg, hint, hind⟩
  · linarith only [base, mul_le_mul_of_nonneg_right h hlog_nn', hc, hnonneg_right']
  · have h8s : 1.091 * Real.log 8 ≤ 3.281 * Real.log 2 := by linarith only [hlog_nn',
      hnonneg_eighth']
    linarith only [four B hb hx, mul_le_mul_of_nonneg_right h hlog_nn, hc, hnonneg_right',
      mul_le_mul_of_nonneg_right h8s hs0]
  · linarith only [pair X J hd hb hx, mul_le_mul_of_nonneg_right h hlog_nn', hc, hnonneg_right']
  · have hsmall := (two_rectangle_prices hw hk hi hj hn hX hdg hint hind).1
    have h := double_core_price hw hk hj hsmall hn hX hint
    have hLogSixteen := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)
    linarith only [wing W B hd hb hx, mul_le_mul_of_nonneg_right hw' hLogSixteen, hc,
      mul_le_mul_of_nonneg_right hb' hLogRatio, mul_le_mul_of_nonneg_right h.le hs0]

/-- The lower bound for ternary rules with a base of size at most `1.03 * √|A|`. -/
theorem sharp_of_ternary (hA : A.Nonempty) (hu : Uniform A 3 2)
    (hF_mem : 0 ∈ F) (hs : ∀ x ∈ F, -x ∈ F) (zV : 0 ∈ V)
    (zR : 0 ∈ R) (ht : 0 < t) (hm : TernaryMoves V R F) (hsf : Apart V R F t)
    (herr : F ⊆ signedBall r₀ D₀ + signedBall r₁ D₁) (hcov : A ⊆ V + V + F)
    {ε : ℝ} (hε : 0 < ε)
    (hB : B ⊆ V) (hsize : (B.card : ℝ) ≤ 1.03 * Real.sqrt (A.card : ℝ))
    (hexp : V ⊆ (3 : ℕ) • B + F)
    (hc : coverCharge V.card R.card t D₀.card D₁.card r₀ r₁ ≤
      ε * Real.log 5 * Real.sqrt (A.card : ℝ)) :
    (1 / 2 - ε) * (Real.log ((Nat.card G).minFac : ℝ) / Real.log 5) ^ 2 ≤ (A.card : ℝ) := by
  let p (_ : G) : ℝ := 1 / 3
  have all (v) (hv : v ∈ V) : ∃ u : Multiset G, (v ∈ B → u = {v}) ∧
      (∀ a ∈ u, a ∈ B) ∧ (u.map p).sum ≤ 1 ∧ v - u.sum ∈ F := by
    by_cases vb : v ∈ B
    · exact ⟨{v}, fun _ => rfl, by simpa using vb, by norm_num [p], by simpa⟩
    obtain ⟨x, hx, e, he, rfl⟩ := mem_add.mp (hexp hv)
    rw [show 3 = 2 + 1 by decide, add_smul, two_smul, one_smul] at hx
    obtain ⟨y, hy, c, hc, rfl⟩ := mem_add.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
    refine ⟨{a,b,c}, fun h => (vb h).elim, ?_, ?_, ?_⟩
    · simp [Multiset.insert_eq_cons, ha, hb, hc]
    · norm_num [Multiset.insert_eq_cons, p]
    · simpa [Multiset.insert_eq_cons, add_assoc, add_left_comm, add_comm] using he
  choose! word hbase hsupp hp he using all
  have price := log_price_of_radix (b := 3) (by decide) le_rfl hA hu hF_mem hs zV zR ht hm hsf
    herr hcov hB word p (by norm_num [p]) (fun a ha => hbase a (hB ha) ha) hsupp hp he
  norm_num [p] at price
  have h := Real.log_lt_log (by positivity) (by norm_num : (9 : ℝ) ^ (41 : ℕ) < 5 ^ (56 : ℕ))
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  have hsq : (1.414 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  have hle : 1.03 * Real.log 9 ≤ Real.sqrt 2 * Real.log 5 := by
    linarith [mul_lt_mul_of_pos_right hsq hlog]
  refine (triple_lower_of_log (Nat.minFac_pos _) hε ?_).trans_eq (Real.sq_sqrt (by positivity))
  linarith only [price, hc, mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg (A.card : ℝ)),
    mul_le_mul_of_nonneg_right hsize (show (0 : ℝ) ≤ Real.log 9 by positivity)]

end Estimates
end TripleSums
