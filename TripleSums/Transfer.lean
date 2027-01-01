/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Incidence
import all TripleSums.CostGraph

/-!
We carry the error bounds from the marked cover to the graph and apply the price inequalities
to the pivot tests. (Section 11 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A E U W K I J X : Finset G} {s ε ζ θ : ℝ} {Δ D t c q : ℕ}

variable {n m h u e l b : ℕ}

/-- Rounded tolerances. The parameter h pays for the omission count, and u for the rows removed
in a single rectangle. -/
structure ScaleBounds (s ζ θ : ℝ) (q Δ n e h u : ℕ) : Prop where
  first : 1 ≤ Δ
  sub : 2 * (24 * Δ) ≤ e
  limit : 100 * e ≤ q ^ 850
  trim : 4 * (24 * Δ) * n ≤ e * h
  small : 100 * e ≤ h
  pos : 100 ≤ h
  gap : 200000 * h ≤ u
  few : (u : ℝ) ≤ 0.000001 * s
  low : (u : ℝ) * n ≤ 0.000001 * s ^ 2
  budget : 200000 * (h : ℝ) * n ^ 2 ≤ (u : ℝ) ^ 3
  lower : (h : ℝ) ≤ ζ * s
  upper : ζ * s < h + (1 : ℝ)
  lower' : (u : ℝ) ≤ θ * s / 64
  upper' : θ * s / 64 < u + (1 : ℝ)

/-- Bound the incidence loss from trimming in terms of the packing parameter. -/
lemma PivotTests.trim_incidence_bound (a : PivotTests A U E s ε ζ θ c q t D)
    (hv : n ≤ U.card) (hd : 100 * Δ ≤ q ^ 824)
    (h' : ζ * s ≤ 2 * (h : ℝ)) : 4 * (24 * Δ) * n ≤ q ^ 840 * h := by
  have hz := a.small
  have hθ : ζ ≤ θ := by linarith only [a.separate, hz]
  have hU : ζ * n ≤ s := by
    have hn := mul_le_mul hθ (Nat.cast_le.mpr hv) (Nat.cast_nonneg _) (hz.le.trans hθ)
    linarith only [a.width, a.scale, hn]
  have hq : 2 ≤ (q : ℝ) := by exact_mod_cast ((by decide : 2 ≤ 7 * 15 ^ 6).trans a.large)
  have hq' : 1 ≤ (q : ℝ) := by linarith only [hq]
  have qz := (div_le_iff₀ hz).mp a.inv
  have hpow : 2 * (q : ℝ) ^ 826 ≤ (q : ℝ) ^ 840 := by
    apply le_trans _ (pow_le_pow_right₀ hq' (by decide : 827 ≤ 840))
    rw [pow_succ' (q : ℝ) 826]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  have step : (q : ℝ) ^ 824 * n ≤ (q : ℝ) ^ 840 * h := calc
    _ ≤ ((q : ℝ) * ζ) ^ 2 * (q ^ 824 * (n : ℝ)) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ qz)
    _ = (q : ℝ) ^ 826 * (ζ * (ζ * n)) := by
      rw [show 826 = 824 + 2 from rfl, pow_add]
      ring
    _ ≤ (q : ℝ) ^ 826 * (2 * h) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hU hz.le).trans h') (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm _ (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
  exact (Nat.mul_le_mul_right n (show 4 * (24 * Δ) ≤ q ^ 824 by omega)).trans
    (by exact_mod_cast step)

lemma PivotTests.coverage_scale (a : PivotTests A U E s ε ζ θ c q t D)
    (hv : n ≤ U.card) (hd : 1 ≤ Δ) (hd' : 100 * Δ ≤ q ^ 824) :
    ScaleBounds s ζ θ q Δ n (q ^ 840) ⌊ζ * s⌋₊ ⌊θ * s / 64⌋₊ := by
  let h := ⌊ζ * s⌋₊
  let u := ⌊θ * s / 64⌋₊
  have hz := a.small
  have hs : 0 < s := by linarith only [a.scale]
  have ht : 0 < θ := by linarith only [hz, a.separate]
  have hq : 100 ≤ q := (by decide : 100 ≤ 7 * 15 ^ 6).trans a.large
  have hq' : 0 < q := by omega
  have lift (i j : ℕ) (h : i ≤ j) : q ^ i ≤ q ^ j := Nat.pow_le_pow_right hq' h
  have q1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq'
  have high : 100 * q ^ 840 ≤ h := by
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ (q : ℝ) ^ 841 := by
        rw [pow_succ' (q : ℝ) 840]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
      _ ≤ ((q : ℝ) * ζ) * q ^ 841 :=
        le_mul_of_one_le_left (by positivity) ((div_le_iff₀ hz).mp a.inv)
      _ ≤ ζ * s := by
        rw [mul_comm (q : ℝ), mul_assoc, ← pow_succ']
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_right₀ q1 (by decide : 842 ≤ 50000)).trans a.growth) hz.le
  have hh : 100 ≤ h := by
    have grow (i : ℕ) (hi : i ≠ 0) : q ≤ q ^ i := Nat.le_self_pow hi _
    have := grow 840 (by decide)
    omega
  have one : (100 : ℝ) ≤ h := by exact_mod_cast hh
  have lo : (h : ℝ) ≤ ζ * s := Nat.floor_le (by positivity)
  have up : ζ * s < h + (1 : ℝ) := Nat.lt_floor_add_one _
  have lu : (u : ℝ) ≤ θ * s / 64 := Nat.floor_le (by positivity)
  have uu : θ * s / 64 < u + (1 : ℝ) := Nat.lt_floor_add_one _
  have hle : 100000000 * ζ ≤ θ := by
    have hθ := pow_le_of_le_one ht.le (show θ ≤
      1 by linarith only [a.cap]) (by decide : 6 ≠ 0)
    linarith only [hθ, a.ratio, ht]
  have big : 200000 * h ≤ u := by
    exact_mod_cast (show 200000 * (h : ℝ) ≤ u by
      linarith only [one, uu, lo, mul_le_mul_of_nonneg_right hle hs.le])
  have un := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) ht.le).trans a.width
  refine ⟨hd, ?_, ?_, a.trim_incidence_bound hv hd' (by linarith only [one, up]),
    high, hh, big, ?_, ?_, ?_,
    lo, up, lu, uu⟩
  · exact (show 2 * (24 * Δ) ≤ q ^ 824 by omega).trans
      (lift 824 840 (by decide))
  · apply le_trans _ (lift 841 850 (by decide))
    rw [pow_succ' q 840]
    exact Nat.mul_le_mul_right _ hq
  · linarith only [lu, hs, mul_le_mul_of_nonneg_right a.cap hs.le]
  · linarith only [mul_le_mul_of_nonneg_right lu (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left un hs.le, sq_nonneg s]
  have half : θ * s / 128 ≤ u := by
    have hbig : 200000 * (h : ℝ) ≤ u := by exact_mod_cast big
    linarith only [uu, hbig, one]
  have few : (h : ℝ) ≤ θ ^ 6 / 10 ^ 12 * s :=
    lo.trans (mul_le_mul_of_nonneg_right a.ratio hs.le)
  calc
    _ ≤ 200000 * (θ ^ 6 / 10 ^ 12 * s) * (n : ℝ) ^ 2 := by gcongr
    _ = (200000 / 10 ^ 12) * θ ^ 3 * s * (θ * (θ * n) ^ 2) := by ring
    _ ≤ (200000 / 10 ^ 12) * θ ^ 3 * s * (1 * s ^ 2) := by
      have hθ : θ ≤ 1 := by linarith only [a.cap]
      have hn : θ * n ≤ s := by linarith only [un, hs]
      gcongr
    _ ≤ (θ * s / 128) ^ 3 := by
      linarith only [show 0 ≤ θ ^ 3 * s ^ 3 by positivity]
    _ ≤ _ := by gcongr

variable {V W₀ I₀ K₀ J₀ : Finset (Finset G)} {M : Finset G} {r : ℕ} {inner : Bool}

/-- A partition after mapping the vertices to the group and restoring the zero letter. The mark
set M may depend on the partition. -/
structure Repartition (A U E X W K I J M : Finset G) (V W₀ I₀ K₀ J₀ : Finset (Finset G))
    (s : ℝ) (Δ c q b r : ℕ) (inner : Bool) : Prop where
  marks : M.card ≤ 900 * q * c
  pos : 1 ≤ b
  radius : b ≤ Nat.floor s ^ 362
  sub : X ⊆ U
  parts : RectParts X W K I J
  cover : A ⊆ ((W + X) ∪ (K + (K ∪ J))) + cost2Ball E M b
  rows : NearFull A (cost2Ball E M b) W I (24 * Δ + r + Δ + 1)
  cols : NearFull A (cost2Ball E M b) K J (24 * Δ + r + Δ + 1)
  source : PivotSource A U E (cost2Ball E M b) X W K I J Δ c q (Nat.floor s) false r inner
  alphabet : X.card ≤ V.card + 1
  first : W₀.card ≤ W.card ∧ W.card ≤ W₀.card + 1
  second : K.card ≤ K₀.card ∧ K₀.card ≤ K.card + 1
  left : I.card ≤ I₀.card ∧ I₀.card ≤ I.card + 1
  right : J.card ≤ J₀.card ∧ J₀.card ≤ J.card + 1

/-- The original fine witnesses, before any pivot-dependent choice of marks. -/
structure Reusable (A U E X : Finset G) (V : Finset (Finset G)) (f : Finset G → G)
    (N C : Finset G → Finset G → Prop) [DecidableRel N] [DecidableRel C]
    (Z P : Finset G) (l Δ c q m : ℕ) : Prop where
  letters : X = insert 0 (V.image f)
  sub : X ⊆ U
  size : V.card ≤ U.card
  inj : Set.InjOn f ↑V
  symm : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x
  conflict : ∀ x ∈ V, (nbhdIn V C x).card ≤ Δ
  cost : incidences N V V ≤ 2 * A.card + Δ * V.card
  three : ThreeWay V N (24 * Δ)
  singletons : Z.card ≤ 1 + U.card + 11 * Δ * U.card
  marks : P.card ≤ 300 * q * c
  pos : 1 ≤ l
  radius : l ≤ m
  cover : ∀ a ∈ A, (∃ z ∈ Z, a - z ∈ cost2Ball E P l) ∨
    ∃ u ∈ V, ∃ v ∈ V, N u v ∧ a - (f u + f v) ∈ cost2Ball E P l
  witness : ∀ x ∈ V, ∀ y ∈ V, N x y → ¬C x y →
    ∃ a ∈ A, a - (f x + f y) ∈ cost2Ball E P l

variable {f : Finset G → G} {N C : Finset G → Finset G → Prop}
    [DecidableRel N] [DecidableRel C] {Z P : Finset G} {Δ' : ℕ}

/-- A new pivot partition of the same graph induces a repartition of the alphabet. -/
lemma Reusable.exists_repartition (a : PivotTests A U E s ε ζ θ c q t D)
    (g : Reusable A U E X V f N C Z P l Δ c q (Nat.floor s))
    (hd : 1 ≤ Δ') (hle : Δ ≤ Δ') (limit : 100 * Δ' ≤ q ^ 850)
    (p : PivotParts V N (24 * Δ') W₀ I₀ K₀ J₀ 0 (if inner then K₀.card else 0) r) :
    ∃ (M W K I J : Finset G) (b : ℕ),
      Repartition A U E X W K I J M V W₀ I₀ K₀ J₀ s Δ' c q b r inner := by
  have hc (x) (hx : x ∈ V) := (g.conflict _ hx).trans hle
  have hz := g.singletons.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 11 hle)) _)
  have hcost := g.cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _)
  have three := g.three.weaken (Nat.mul_le_mul_left 24 hle)
  obtain ⟨S, hs, hp⟩ := p.sparse_cover g.symm f
  obtain ⟨M, b, hM, nb, lb, rb, parts, cover, rows, cols, wit⟩ :=
    p.frame.realize f g.inj hc a.zero g.marks g.pos g.radius limit hd g.size hz a.absorbs
      g.cover g.witness (hs.trans (by gcongr; decide)) hp
  have vw : W₀ ⊆ V := by rw [← p.cover]; exact subset_union_left.trans subset_union_left
  have vi : I₀ ⊆ V := by rw [← p.cover]; exact subset_union_right.trans subset_union_left
  have vk : K₀ ⊆ V := by rw [← p.cover]; exact subset_union_left.trans subset_union_right
  have vj : J₀ ⊆ V := by rw [← p.cover]; exact subset_union_right.trans subset_union_right
  have same (T : Finset (Finset G)) (ht : T ⊆ V) :
      (T.image f).card = T.card := card_image_of_injOn (g.inj.mono (coe_subset.mpr ht))
  have erased (T : Finset (Finset G)) (ht : T ⊆ V) :
      ((T.image f).erase 0).card ≤ T.card ∧ T.card ≤ ((T.image f).erase 0).card + 1 := by
    by_cases x : 0 ∈ T.image f
    · rw [card_erase_of_mem x, same T ht]; omega
    rw [erase_eq_of_notMem x, same T ht]; omega
  have hsub := g.sub
  rw [g.letters] at hsub ⊢
  refine ⟨M, _, _, _, _, b, nb, g.pos.trans lb, rb, hsub, parts, cover, rows, cols, ?_,
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _),
    ⟨(same _ vw).symm.trans_le (card_le_card (subset_insert 0 _)),
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)⟩,
    erased K₀ vk, erased I₀ vi, erased J₀ vj⟩
  refine ⟨V, W₀, K₀, I₀, J₀, f, N, C, Z, P, l, ?_⟩
  dsimp only
  rw [show Classical.decRel N = (inferInstance : DecidableRel N) from Subsingleton.elim _ _,
    show Classical.decRel C = (inferInstance : DecidableRel C) from Subsingleton.elim _ _]
  exact ⟨rfl, rfl, rfl, rfl, rfl, g.size, g.inj, p, g.symm, hc, hcost, wit, three,
    hz, g.marks, g.pos, g.radius, cost_increase a.zero hM lb, g.cover, g.witness⟩

lemma Repartition.single_test (a : PivotTests A U E s ε ζ θ c q t D)
    (z : ScaleBounds s ζ θ q Δ V.card e h u)
    (p : Repartition A U E X W K I J M V W₀ I₀ ∅ ∅ s e c q b (2 * u) false)
    (hw : 300 * u < W₀.card) (hi : 300 * u < I₀.card) : 1.019 * s < W₀.card := by
  have small := z.small
  have pos := z.pos
  have gap := z.gap
  have hs := a.scale
  have upper := z.upper'
  have large : (100 : ℝ) ≤ u := by exact_mod_cast (show 100 ≤ u by omega)
  have hw' : 300 * (u : ℝ) < W.card := by exact_mod_cast hw.trans_le p.first.1
  have hi' : 300 * (u : ℝ) ≤ I.card := by
    have hi'' := hi.trans_le p.left.2
    exact_mod_cast (show 300 * u ≤ I.card by omega)
  have hrad := doubled_radius a.depth hs p.pos p.radius
  have ek : K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using p.second.1))
  have ej : J = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using p.right.1))
  have cov : A ⊆ W + X + cost2Ball E M b := by simpa [ek] using p.cover
  have eq : X = W ∪ I := by simpa [ek, ej] using p.parts.cover
  have dis : Disjoint W I := p.parts.cross.mono subset_union_left subset_union_left
  have err : 4 * ((24 * e + 2 * u + e + 1 : ℕ) : ℝ) ≤ θ * s / 2 := by
    have bound : 4 * (24 * e + 2 * u + e + 1) ≤ 10 * u := by omega
    have hr : 4 * ((24 * e + 2 * u + e + 1 : ℕ) : ℝ) ≤ 10 * (u :
      ℝ) := by exact_mod_cast bound
    linarith only [z.lower', hr, large]
  have hM : M.card ≤ 1800 * q * c := p.marks.trans (by gcongr; decide)
  have hn : -cost2Ball E M b = cost2Ball E M b :=
    neg_cost2Ball (fun x h => by rw [← a.neg]; exact neg_mem_neg h) b
  have w := (a.single X _ M W I b _ p.sub (zero_mem_cost2Ball a.zero _ _) hn
    hM ((Nat.le_add_right _ _).trans hrad) Subset.rfl eq p.parts.zero dis cov p.rows err
    (by linarith only [hw', upper, large]) (by linarith only [hi', upper, large])).1
  have le : (W.card : ℝ) ≤ W₀.card + (1 : ℝ) := by exact_mod_cast p.first.2
  linarith only [le, w, hs]

lemma Repartition.double_test {ξ : ℝ} (a : PivotTests A U E s ε ζ θ c q t D)
    (p : Repartition A U E X W K I J M V W₀ I₀ K₀ J₀ s Δ c q b r inner)
    (hz : ζ ≤ ξ) (ht : ξ ≤ θ) (hd : 1 ≤ Δ) (limit : 100 * Δ ≤ q ^ 850)
    (hsw : 4 * ((4 * (24 * Δ + r) + Δ + 1 : ℕ) : ℝ) ≤ ξ * s)
    (hw : 8 * (ξ * s) < W.card) (hk : 8 * (ξ * s) < K.card)
    (hi : 8 * (ξ * s) < I.card) (hj : 8 * (ξ * s) < J.card)
    (wide : (W₀.card : ℝ) + K₀.card ≤ 3.1 * s) : WidthTests V W₀ K₀ s := by
  have hs := a.scale
  have long : (X.card : ℝ) ≤ V.card + (1 : ℝ) := by exact_mod_cast p.alphabet
  have hb : ((W ∪ K).card : ℝ) ≤ W₀.card + (K₀.card : ℝ) + 1 := by
    rw [card_union_of_disjoint p.parts.wk]
    exact_mod_cast (show W.card + K.card ≤ W₀.card + K₀.card + 1 by
      have := p.first.2
      have := p.second.1
      omega)
  by_contra no
  apply a.short_double hz ht p.marks p.pos p.radius p.sub p.parts hd limit hsw hw hk hi hj
    (by linarith only [hs, wide, hb]) _ (inner := inner) ⟨p.cover, p.rows, p.cols, p.source⟩
  intro hx
  have bound := mt (fun w => And.intro (show 3.28 * s < V.card by
    linarith only [hs, hx, long]) w) no
  linarith only [hs, hb, le_of_not_gt bound]

lemma Repartition.pair_test (a : PivotTests A U E s ε ζ θ c q t D)
    (z : ScaleBounds s ζ θ q Δ V.card e h u)
    (p : Repartition A U E X W K I J M V W₀ I₀ K₀ J₀ s e c q b (20 * h) false)
    (hw : 20000 * h < W₀.card) (hi : 20000 * h < I₀.card)
    (hk : 20000 * h < K₀.card) (hj : 20000 * h < J₀.card)
    (wide : (W₀.card : ℝ) + K₀.card ≤ 3.1 * s) : WidthTests V W₀ K₀ s := by
  have hz := a.small
  have pos := z.pos
  have small := z.small
  have hd : 1 ≤ e := by have := z.first; have := z.sub; omega
  have hHeightLower : (100 : ℝ) ≤ h := by exact_mod_cast pos
  have hsw : 4 * ((4 * (24 * e + 20 * h) + e + 1 : ℕ) : ℝ) ≤ 800 * ζ * s := by
    have bound : 4 * (4 * (24 * e + 20 * h) + e + 1) ≤ 800 * h := by omega
    apply le_trans (b := 800 * (h : ℝ)) (by exact_mod_cast bound)
    linarith only [z.lower]
  have big (x : ℕ) (hv : 20000 * h ≤ x) : 8 * (800 * ζ * s) < x := by
    have hv' : 20000 * (h : ℝ) ≤ x := by exact_mod_cast hv
    linarith only [hHeightLower, z.upper, hv']
  have wi := p.first.1
  have ik := p.left.2
  have kk := p.second.2
  have jj := p.right.2
  exact p.double_test a (by linarith only [hz]) (by linarith only [hz, a.separate])
    hd z.limit hsw (big _ (by omega)) (big _ (by omega)) (big _ (by omega))
    (big _ (by omega)) wide

variable [Finite G]

lemma Repartition.pivot_test (a : PivotTests A U E s ε ζ θ c q t D)
    (z : ScaleBounds s ζ θ q Δ V.card e h u)
    (p : Repartition A U E X W K I J M V W₀ I₀ K₀ J₀ s (2 * Δ) c q b 0 true)
    (hw : 20000 * h < W₀.card) (hi : 49000 * h ≤ I₀.card) (hk : 10 * h < K₀.card)
    (wide : (W₀.card : ℝ) + K₀.card ≤ 3.1 * s) :
    WidthTests V W₀ K₀ s ∨ (J₀.card ≤ 10 * h ∧
      3.27 * s < (V.card : ℝ) + 0.59 * (K₀.card + (J₀.card : ℝ)) ∧
      0.99 * s < (W₀.card : ℝ) + K₀.card) := by
  have hs := a.scale
  have hζ : ζ ≤ θ := by linarith only [a.small, a.separate]
  have pos := z.pos
  have small := z.small
  have sub := z.sub
  have hHeightLower : (100 : ℝ) ≤ h := by exact_mod_cast pos
  have big (x : ℕ) (hv : 10 * h ≤ x) : 8 * (ζ * s) < x := by
    have hv' : 10 * (h : ℝ) ≤ x := by exact_mod_cast hv
    linarith only [hHeightLower, z.upper, hv']
  have w := p.first.1
  have k := p.second.2
  have i := p.left.2
  have hw' := big W.card (by omega)
  have hk' := big K.card (by omega)
  have hi' := big I.card (by omega)
  have hd : 1 ≤ 2 * Δ := by have := z.first; omega
  have limit : 100 * (2 * Δ) ≤ q ^ 850 := (Nat.mul_le_mul_left 100
    (show 2 * Δ ≤ e by omega)).trans z.limit
  by_cases hj : 8 * (ζ * s) < J.card
  · have hsw : 4 * ((4 * (24 * (2 * Δ) + 0) + 2 * Δ + 1 : ℕ) : ℝ) ≤ ζ * s :=
      le_trans (by exact_mod_cast (show 4 * (4 * (24 * (2 * Δ) + 0) + 2 * Δ + 1) ≤ h by omega))
        z.lower
    exact Or.inl (p.double_test a le_rfl hζ hd limit hsw hw' hk' hi' hj wide)
  have hδ : 4 * ((24 * (2 * Δ) + 2 * Δ + 1 : ℕ) : ℝ) ≤ ζ * s :=
    le_trans (by exact_mod_cast (show 4 * (24 * (2 * Δ) + 2 * Δ + 1) ≤ h by omega)) z.lower
  have w' : (W.card : ℝ) ≤ W₀.card + (1 : ℝ) := by exact_mod_cast p.first.2
  have k' : (K.card : ℝ) ≤ K₀.card := Nat.cast_le.mpr p.second.1
  have j' : (J.card : ℝ) ≤ J₀.card := Nat.cast_le.mpr p.right.1
  have small' : ((W ∪ K).card : ℝ) ≤ 3.2 * s := by
    rw [card_union_of_disjoint p.parts.wk, Nat.cast_add]
    linarith only [wide, hs, w', k']
  obtain ⟨L, _, hML, hL, tests⟩ := a.test le_rfl hζ (P₀ := ∅) (by simp)
    p.marks p.pos p.radius p.sub p.parts small' hδ hw' hk' p.cover p.rows p.cols
  rw [card_empty, zero_add] at hL
  have hq : 0 < q := (by decide : 0 < 7 * 15 ^ 6).trans_le a.large
  obtain ⟨raw, exp⟩ := tests.clique_control (proper := false) (m := Nat.floor s)
    a.uniform a.zero a.neg hs a.depth a.pos (by positivity) a.size a.decay a.reserve
    (a.obstruct ζ le_rfl hζ) a.block hML hL p.pos p.radius p.sub p.parts hd hδ hw' hk' hi'
    (le_of_not_gt hj) ⟨p.cover, p.rows, p.cols, p.source⟩
  have kj : ((K ∪ J).card : ℝ) ≤ K.card + (J.card :
    ℝ) := by exact_mod_cast card_union_le _ _
  refine Or.inr ⟨?_, ?_, ?_⟩
  · have le : (J₀.card : ℝ) ≤ J.card + (1 : ℝ) := by exact_mod_cast p.right.2
    exact_mod_cast (show (J₀.card : ℝ) ≤ 10 * h by linarith only [le,
      hj, z.upper, hHeightLower])
  · have le : (X.card : ℝ) ≤ V.card + (1 : ℝ) := by exact_mod_cast p.alphabet
    linarith only [le, raw, kj, k', j', hs]
  by_contra! short
  have rad := doubled_radius a.depth hs p.pos p.radius
  have low := Nat.cast_nonneg (α := ℝ) W.card
  have pr := p.parts.projectable (s := s) (δ := min (ε / 40) (1 / 10000)) (r := 16 * (ζ * s))
    p.sub p.cover p.cols (cost_increase a.zero hML (show b ≤ testRadius s D by omega))
    (by push_cast at hδ ⊢; linarith only [hδ, z.lower, hHeightLower])
    (by linarith only [short, w', k', low, min_le_left (K.card : ℝ) (J.card : ℝ), hs])
    (Or.inl (by linarith only [short, w', k', hs]))
  have hg := mul_le_mul_of_nonneg_right (hζ.trans a.cap) (show 0 ≤ s by linarith only [hs])
  linarith only [exp pr, kj, short, w', k', hj, hg, hs, Nat.cast_nonneg (α := ℝ) K.card]

lemma Reusable.graph_costs (a : PivotTests A U E s ε ζ θ c q t D)
    (g : Reusable A U E X V f N C Z P l Δ c q (Nat.floor s))
    (z : ScaleBounds s ζ θ q Δ V.card e h u)
    (hmin : ∀ x ∈ V, 400 * u < (nbhdIn V N x).card) (size : 2.069 * s < V.card) :
    CostGraph V N (24 * Δ) e h u s := by
  have pos := z.pos
  have tiny := z.sub
  have small := z.small
  have gap := z.gap
  have hd := z.first
  have le : Δ ≤ e := by omega
  have big : 1 ≤ e := by omega
  refine ⟨g.symm, g.three, by omega, tiny, z.trim, by omega, gap, a.scale, z.few, z.low,
    z.budget, hmin, size, ?_, ?_, ?_, ?_⟩
  · have cost : (incidences N V V : ℝ) ≤ 2 * (A.card : ℝ) + (u : ℝ) * V.card := by
      exact_mod_cast g.cost.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right V.card (show Δ ≤ u by omega)) _)
    linarith only [cost, a.card, z.low]
  · intro W₀ I₀ p hw hi
    obtain ⟨M, W, K, I, J, b, r⟩ := g.exists_repartition a big le z.limit (inner := false) p
    exact r.single_test a z hw hi
  · intro W₀ I₀ K₀ J₀ p hw hi hk hj wide
    obtain ⟨M, W, K, I, J, b, r⟩ := g.exists_repartition a big le z.limit (inner := false) p
    exact r.pair_test a z hw hi hk hj wide
  intro W₀ I₀ K₀ J₀ p hw hi hk wide
  rw [show 2 * (24 * Δ) = 24 * (2 * Δ) by omega] at p
  have lim := (Nat.mul_le_mul_left 100 (show 2 * Δ ≤ e by omega)).trans z.limit
  obtain ⟨M, W, K, I, J, b, r⟩ := g.exists_repartition a (by omega : 1 ≤ 2 * Δ)
    (by omega) lim (inner := true) p
  exact r.pivot_test a z hw hi hk wide

/-- A small first wing leaves a large sparse second wing. Apply the finite graph result using
the same fine witnesses at both selections. -/
theorem PivotTests.price_contradiction (a : PivotTests A U E s ε ζ θ c q t D)
    (red : Reduced A U E s ζ ε c q D) : False := by
  classical
  obtain ⟨M, L, X, W, K, I, J, b, Δ, hML, hL, hb, hb', hd, hd', hδ, hx, parts, cnt, _,
    cover, _, cols, inner, src, _, _, _, small⟩ := red
  have hs := a.scale
  have hs₀ : 0 < s := by linarith only [hs]
  have hζ : ζ ≤ θ := by linarith only [a.small, a.separate]
  have hm : M.card ≤ 3000 * q * c := (card_le_card hML).trans (hL.trans (by gcongr; decide))
  have hr : b ≤ testRadius s D := by
    have := doubled_radius a.depth hs hb hb'
    omega
  have he := cost_increase a.zero (Subset.rfl (s := M)) hr
  obtain ⟨R, _, _, _, no, _⟩ := (a.obstruct θ hζ le_rfl M hm).2
  have wide := no.large_first_core parts hx cnt cover cols inner he
    (hδ.trans (mul_le_mul_of_nonneg_right hζ hs₀.le)) hs₀ a.card a.tiny a.total
  have wx : W ⊆ X := by rw [parts.cover]; exact subset_union_left.trans subset_union_left
  have kx : K ⊆ X := by rw [parts.cover]; exact subset_union_right.trans subset_union_left
  have jx : J ⊆ X := by rw [parts.cover]; exact subset_union_right.trans subset_union_right
  have long := a.wide M X hm hx (cover.trans (add_subset_add (union_subset
    (add_subset_add wx Subset.rfl) (add_subset_add kx (union_subset kx jx))) he))
  obtain ⟨V, W₀, K₀, I₀, J₀, f, N, C, Z, P, l, ex, ew, _, ei, _, hv, hf, p,
    symm, hc, cost, _, three, singles, marks, pos, rad, _, cov, wit⟩ := src
  have g : Reusable A U E X V f N C Z P l Δ c q (Nat.floor s) :=
    ⟨ex, hx, hv, hf, symm, hc, cost, three, singles, marks, pos, rad, cov, wit⟩
  have z := a.coverage_scale hv hd hd'
  have min (x) (hx : x ∈ V) : 400 * ⌊θ * s / 64⌋₊ < (nbhdIn V N x).card := by
    have w : W.card ≤ W₀.card + 1 := by
      rw [ew]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    have count : (W.card : ℝ) ≤ (nbhdIn V N x).card + (1 : ℝ) := by
      exact_mod_cast w.trans (Nat.add_le_add_right
        (show W₀.card ≤ (nbhdIn V N x).card from p.degree x hx) _)
    have gap : (1 : ℝ) ≤ ⌊θ * s / 64⌋₊ := by
      have := z.pos
      have := z.gap
      exact_mod_cast (show 1 ≤ ⌊θ * s / 64⌋₊ by omega)
    exact_mod_cast (show 400 * (⌊θ * s / 64⌋₊ : ℝ) < (nbhdIn V N x).card by
      linarith only [z.lower', count, wide, gap])
  have size : 2.069 * s < V.card := by
    have bound : X.card ≤ V.card + 1 := by
      rw [ex]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    have bound' : (X.card : ℝ) ≤ V.card + (1 : ℝ) := by exact_mod_cast bound
    linarith only [bound', long, hs]
  have graph := g.graph_costs a z min size
  apply graph.no_small_first_wing p
  have iv : I₀ ⊆ V := by rw [← p.cover]; exact subset_union_right.trans subset_union_left
  have same := card_image_of_injOn (hf.mono (coe_subset.mpr iv))
  have few : I₀.card ≤ I.card + 1 := by
    rw [ei]
    by_cases hz : 0 ∈ I₀.image f
    · rw [card_erase_of_mem hz, same]; omega
    rw [erase_eq_of_notMem hz, same]; omega
  have bound : (I₀.card : ℝ) ≤ I.card + (1 : ℝ) := by exact_mod_cast few
  have large : (100 : ℝ) ≤ ⌊ζ * s⌋₊ := by exact_mod_cast z.pos
  exact_mod_cast (show (I₀.card : ℝ) ≤ 10 * ⌊ζ * s⌋₊ by
    linarith only [z.upper, bound, small, large])

end TripleSums
