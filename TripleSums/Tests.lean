/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Clique
import all TripleSums.CostGraph

/-!
We apply the binary tests at the new pivots and obtain a short representation for a double.
(Section 9 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A E U W K I J X : Finset G} {s ε ζ θ : ℝ} {Δ D t c q : ℕ}

/-- The same cover can be tested at every intermediate tolerance. The smallest tolerance is
used to choose pivots and the largest to test one rectangle after removing rows with too many
missing incidences. -/
structure PivotTests (A U E : Finset G) (s ε ζ θ : ℝ) (c q t D : ℕ) : Prop where
  uniform : Uniform A 3 2
  zero : 0 ∈ E
  neg : -E = E
  scale : 1000000 ≤ s
  card : (A.card : ℝ) = s ^ 2
  depth : 363 ≤ D
  pos : 0 < c
  size : U.card ≤ c * q ^ 3
  large : 7 * 15 ^ 6 ≤ q
  decay : U.card ^ 12 * (q ^ 3) ^ 7 < 4 ^ q
  growth : (q : ℝ) ^ 50000 ≤ s
  small : 0 < ζ
  separate : 1000 * ζ ≤ θ
  ratio : ζ ≤ θ ^ 6 / 10 ^ 12
  cap : θ ≤ 1 / 1000000
  width : θ * U.card ≤ s / 1000000
  tiny : 8 * θ ≤ min (ε / 40) (1 / 10000)
  total : θ * U.card ≤ min (ε / 40) (1 / 10000) * s
  inv : 1 / ζ ≤ q
  reserve : ((7 * (2 * (7 * (q ^ 3) ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ ζ * s
  absorbs : Absorbs A E (Nat.floor s) (U.card + Nat.floor s) c q
  block : CliqueBlock A U E s ζ t (3000 * q * c) D
  obstruct : ∀ ξ : ℝ, ζ ≤ ξ → ξ ≤ θ → Obstruction A U E s ε ξ t (3000 * q * c) D
  wide : ∀ (M X : Finset G), M.card ≤ 3000 * q * c → X ⊆ U →
    A ⊆ X + X + cost2Ball E M (testRadius s D) → 2.07 * s < X.card
  single : ∀ (X H M W I : Finset G) (r Δ : ℕ), X ⊆ U → 0 ∈ H → -H = H →
    M.card ≤ 1800 * q * c → 500 * r + 500 ≤ testRadius s D →
    H ⊆ cost2Ball E M r → X = W ∪ I → 0 ∈ W → Disjoint W I →
    A ⊆ W + X + H → NearFull A H W I Δ → 4 * (Δ : ℝ) ≤ θ * s / 2 →
    8 * (θ * s / 2) < W.card → 8 * (θ * s / 2) < I.card →
    1.02 * s < W.card ∧ 2.07 * s < X.card ∧ 2.11 * s ^ 2 < (W.card : ℝ) * X.card
  test : ∀ {X W K I J P₀ M : Finset G} {b e : ℕ} {ξ : ℝ}, ζ ≤ ξ → ξ ≤ θ →
    P₀.card ≤ 1200 * q * c → M.card ≤ 900 * q * c →
    1 ≤ b → b ≤ Nat.floor s ^ 362 →
    X ⊆ U → RectParts X W K I J →
    ((W ∪ K).card : ℝ) ≤ 3.2 * s →
    4 * (e : ℝ) ≤ ξ * s → 8 * (ξ * s) < W.card → 8 * (ξ * s) < K.card →
    A ⊆ ((W + X) ∪ (K + (K ∪ J))) + cost2Ball E M b →
    NearFull A (cost2Ball E M b) W I e → NearFull A (cost2Ball E M b) K J e →
    ∃ L : Finset G, P₀ ⊆ L ∧ M ⊆ L ∧ L.card ≤ P₀.card + 1200 * q * c ∧
      Tested A X W K I J U (cost2Ball E M b) E L s ε ξ (3000 * q * c) D

/-- Both cores are large. The first pivot has few twins. -/
def Reduced (A U E : Finset G) (s ζ ε : ℝ) (c q D : ℕ) : Prop :=
  ∃ (M P X W K I J : Finset G) (b Δ : ℕ),
    let H := cost2Ball E M b
    let d := 24 * Δ + Δ + 1
    M ⊆ P ∧ P.card ≤ 1200 * q * c ∧ 1 ≤ b ∧ b ≤ (Nat.floor s) ^ 362 ∧
    1 ≤ Δ ∧ 100 * Δ ≤ q ^ 824 ∧ 4 * (d : ℝ) ≤ ζ * s ∧
    X ⊆ U ∧ RectParts X W K I J ∧ PivotCounts W K I J A.card U.card Δ ∧
    ((W ∪ K).card : ℝ) ≤ 3.2 * s ∧ A ⊆ ((W + X) ∪ (K + (K ∪ J))) + H ∧
    NearFull A H W I d ∧ NearFull A H K J d ∧ NearFull A H (insert 0 K) K (J.card + d) ∧
    PivotSource A U E H X W K I J Δ c q (Nat.floor s) ∧
    8 * (ζ * s) < W.card ∧ 8 * (ζ * s) < K.card ∧
    Tested A X W K I J U H E P s ε ζ (3000 * q * c) D ∧
    (I.card : ℝ) ≤ 8 * (ζ * s)

/-- In a second partition no lower bounds on the two minimum degrees are needed. Once the
alphabet is long, a short total width suffices. -/
theorem PivotTests.short_double {inner : Bool} {M : Finset G} {b e : ℕ} {ξ : ℝ}
    (a : PivotTests A U E s ε ζ θ c q t D) (hξ : ζ ≤ ξ) (hθ : ξ ≤ θ)
    (hM : M.card ≤ 900 * q * c) (hb : 1 ≤ b) (hb' : b ≤ Nat.floor s ^ 362)
    (hx : X ⊆ U) (p : RectParts X W K I J)
    (hd : 1 ≤ Δ) (hd' : 100 * Δ ≤ q ^ 850)
    (hsw : 4 * ((4 * (24 * Δ + e) + Δ + 1 : ℕ) : ℝ) ≤ ξ * s)
    (hw : 8 * (ξ * s) < W.card) (hk : 8 * (ξ * s) < K.card)
    (hi : 8 * (ξ * s) < I.card) (hj : 8 * (ξ * s) < J.card)
    (width : ((W ∪ K).card : ℝ) ≤ 3.2 * s)
    (short : 3.281 * s < X.card → ((W ∪ K).card : ℝ) ≤ 0.93 * s)
    (data : let H := cost2Ball E M b
            let d := 24 * Δ + e + Δ + 1
            A ⊆ ((W + X) ∪ (K + (K ∪ J))) + H ∧ NearFull A H W I d ∧
              NearFull A H K J d ∧
            PivotSource A U E H X W K I J Δ c q (Nat.floor s) false e inner) : False := by
  obtain ⟨cov, rows, cols, src⟩ := data
  have hs := a.scale
  have hs₀ : 0 < s := by linarith
  have hr := (mul_le_mul_of_nonneg_right (hθ.trans a.cap) hs₀.le)
  have hzs : ξ * s ≤ s / 1000000 := by linarith only [hr]
  have hδ : 4 * ((24 * Δ + e + Δ + 1 : ℕ) : ℝ) ≤ ξ * s := by
    apply le_trans _ hsw
    gcongr
    omega
  have hξ_one : 1 ≤ ξ * s := by
    push_cast at hδ
    linarith only [hδ, Nat.cast_nonneg (α := ℝ) Δ, Nat.cast_nonneg (α := ℝ) e]
  obtain ⟨L, _, hML, hL, tests⟩ := a.test hξ hθ (P₀ := ∅) (by simp)
    hM hb hb' hx p width hδ hw hk cov rows cols
  rw [card_empty, zero_add] at hL
  have persist := tests.persist hi hj
  have fail := persist L Subset.rfl (by linarith only [hL, Nat.zero_le (q * c)])
  have small := short (lt_of_not_ge fun h => fail (Or.inl h))
  have hb₁ : b ≤ testRadius s D := by
    have h := doubled_radius a.depth hs hb hb'
    omega
  have pr := p.projectable (s := s) (δ := min (ε / 40) (1 / 10000)) (r := 16 * (ξ * s))
    hx cov cols (cost_increase a.zero hML hb₁) (by linarith only [hδ, hξ_one])
    (by
      rw [card_union_of_disjoint p.wk, Nat.cast_add] at small
      linarith only [small, min_le_left (K.card : ℝ) (J.card : ℝ), hs,
        Nat.cast_nonneg (α := ℝ) W.card])
    (Or.inl (by rw [card_union_of_disjoint p.wk, Nat.cast_add] at small; linarith only [small, hs]))
  obtain ⟨few, deep, T, hT, large, holes⟩ :=
    tests.sparse_witness p hs₀ hzs hξ_one cols hδ hk fail pr (by linarith only [small, hs])
  have hi₀ : I.Nonempty := card_pos.mp (by
    exact_mod_cast (show 0 < (I.card : ℝ) by linarith only [hi, hξ_one]))
  obtain ⟨W', K', I', J', M', b', hm', hfst, hsnd, p', cov', rows', cols',
    kw, k'w, wide, sub, size, subJ, count⟩ :=
    src.turn a.zero hd hd' a.absorbs hi₀ hsw hT sdiff_subset large deep holes
  have small' : ((W' ∪ K').card : ℝ) ≤ 1.0906 * s := by
    linarith only [size, small, hzs, hs₀]
  have hw' := hk.trans_le (Nat.cast_le.mpr (card_le_card kw))
  have hk' : (K'.card : ℝ) ≤ 0.93 * s :=
    (Nat.cast_le.mpr (card_le_card (k'w.trans subset_union_left))).trans small
  obtain ⟨P, hLP, hMP, hP, alt⟩ :=
    a.test hξ hθ hL hm' hfst hsnd hx p' (by linarith only [small',
      hs₀]) hsw hw' wide cov' rows' cols'
  have hb₂ : b' ≤ testRadius s D := by
    have h := doubled_radius a.depth hs hfst hsnd
    omega
  exact alt.after_turn p' a.zero hx cov' cols' hsw (cost_increase a.zero hMP hb₂)
    hξ_one hzs small' (Or.inr hk') persist hLP (by linarith only [hL, hP, Nat.zero_le (q * c)])
    subJ sub few count

end TripleSums
