/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Main

/-!
This file records the five statements as first fixed. They are Theorems 1 and 3
of the paper and the estimates for rules and prices in Sections 4 and 9.
-/

public section

namespace TripleSums

open Finset
open scoped Pointwise

theorem original_linear_cover_sharp_triple_lower (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ P₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P₀ ≤ (Nat.card G).minFac →
      let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
      ∀ (A V D₀ S₁ : Finset G) (R₀ R₁ : ℕ),
        A.Nonempty → Uniform A 3 2 →
        let s : ℝ := Real.sqrt (A.card : ℝ)
        let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
        A ⊆ V + V + signedBall R₀ D₀ + signedBall R₁ S₁ →
        (V.card : ℝ) ≤ C * s →
        (D₀.card : ℝ) ≤ s * Real.exp (-9 * s₀) →
        Real.log (2 + (R₀ : ℝ)) ≤ Real.exp (4 * s₀) →
        (S₁.card : ℝ) ≤ s * Real.exp (-u₀ / 4) →
        Real.log (2 + (R₁ : ℝ)) ≤ Real.exp (u₀ / 8) →
        (1 / 2 - ε) * T ^ 2 ≤ (A.card : ℝ) :=
  linear_cover_sharp_triple_lower C ε hC hε

theorem original_sharp_triple_minimum (ε : ℝ) (hε : 0 < ε) :
    ∃ P₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P₀ ≤ (Nat.card G).minFac →
      let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
      (∀ A : Finset G, A.Nonempty → Uniform A 3 2 →
        (1 / 2 - ε) * T ^ 2 ≤ (A.card : ℝ)) ∧
      (∃ A : Finset G, A.Nonempty ∧ Uniform A 3 2 ∧
        (A.card : ℝ) ≤ (1 / 2 + ε) * T ^ 2) :=
  sharp_triple_minimum ε hε

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]

-- Preserve the spelling of the error ball in the original rule statement.
local notation "TwoPoolAbsorb.cost2Ball" => cost2Ball

theorem original_two_rectangle_rules {A E V W K I J : Finset G}
    (hu : Uniform A 3 2) (hzero : 0 ∈ E) (hsym : -E = E)
    (hV : V = (W ∪ K) ∪ (I ∪ J)) (hW : 0 ∈ W)
    (hWK : Disjoint W K) (hIJ : Disjoint I J) (hXY : Disjoint (W ∪ K) (I ∪ J))
    (hcov : A ⊆ ((W + V) ∪ (K + (K ∪ J))) + E)
    {l : ℕ} (hl : 0 < l) (hdom : 2 ^ l * (l • E).card ^ 2 < 3 ^ l)
    (hsmall : ((3 * l) • E).card < (Nat.card G).minFac)
    {c d q : ℕ} (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q) :
    ∃ P : Finset G, P.card ≤ 56 * q * c ∧
      let F := TwoPoolAbsorb.cost2Ball E P 500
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
            (v ∈ I → u ∈ W)) :=
  two_rectangle_rules hu hzero hsym hV hW hWK hIJ hXY hcov
    hl hdom hsmall hc hd hcd hq

theorem original_priced_rule_bound {A V B R D₀ D₁ : Finset G} {r₀ r₁ b : ℕ}
    (hA : A.Nonempty) (hu : Uniform A 3 2) (hb : 2 ≤ b)
    (hB : B ⊆ V) (hR : R ⊆ V)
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
        (1 + (r₀ : ℝ)) ^ D₀.card * (1 + (r₁ : ℝ)) ^ D₁.card :=
  priced_rule_bound hA hu hb hB hR rule word price hpos hbase hsupp
    hprice hlen hout hpath hcov hexp heq

theorem original_two_rectangle_prices {w k i j : ℝ}
    (hw : 0 ≤ w) (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hn : 3.28 ≤ w + k + i + j) (hx : 1.09 ≤ w + k)
    (hdeg : w ^ 2 + k ^ 2 + w * i + k * j ≤ 2)
    (hint : 2 * w * i + k * (k + j) ≤ 2)
    (hind : w * i + max w k * j ≤ 1) :
    w < 0.323 ∧ 0.98 ≤ i ∧ k + j ≤ 2.30 - 2.13 * w ∧
    4 * w + 3 * j < 3.28 ∧ 2 * (w + k) + j < 3.28 ∧
    w * Real.log 8 + (k + j) * Real.log (8 / 3) < Real.sqrt 2 * Real.log 5 :=
  two_rectangle_prices hw hk hi hj hn hx hdeg hint hind

end TripleSums
