/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.PivotChange
import all TripleSums.RectangleMatching
import all TripleSums.MixedDigits
import all TripleSums.Words
import all TripleSums.Paths

/-!
Section 10 replaces one of the two rectangles by a clique. We apply the weighted bound to
substitutions of different lengths.
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

section Estimates

variable {w k i : ℝ}

/-- When binary rules on the rectangle and ternary rules on the clique are too expensive, the
first wing is large and the expanded price fits. -/
lemma clique_prices (hw : 0 ≤ w) (hk : 0 ≤ k) (hi : 0 ≤ i)
    (hw_le : w ^ 2 + k ^ 2 + w * i ≤ 2)
    (hw_le' : 2 * w * i + k ^ 2 ≤ 2) (hn : 3.27 ≤ w + i + 1.59 * k) :
    w < 0.45 ∧ 0.98 ≤ i ∧ 3 * w + 2 * k ≤ 3.27 := by
  have ha : w ≤ 1.42 := by
    linarith only [hw_le, mul_nonneg hw hi, sq_nonneg k, sq_nonneg (w - 1.42)]
  have hb : w < 0.8 := by
    by_contra! h
    linarith only [hw_le, mul_le_mul_of_nonneg_left hn hw, sq_nonneg (k - 0.795 * w),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha), h]
  have hw' : w < 0.45 := by
    by_contra! h
    linarith only [hw_le', mul_le_mul_of_nonneg_left hn hw, sq_nonneg (k - 1.59 * w),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb.le), h]
  refine ⟨hw', ?_, ?_⟩
  · by_contra! h
    have hs : 0 ≤ 6.54 - 2 * w - i - 0.98 - 2 * 1.59 ^ 2 * w := by linarith
    have ht : 0 ≤ 3.27 - w - i := by linarith
    linarith only [hw_le', sq_le_sq₀ ht (show 0 ≤ 1.59 * k by positivity) |>.mpr
      (show 3.27 - w - i ≤ 1.59 * k by linarith), mul_nonneg (sub_nonneg.mpr h.le) hs,
      sq_nonneg w, hw]
  · by_contra! h
    have hs : 0 ≤ k + (1.635 - 1.5 * w) - 3.18 * w := by linarith
    linarith only [hw_le', mul_le_mul_of_nonneg_left hn hw, sq_nonneg (w - 0.355),
      mul_nonneg (show 0 ≤ k - (1.635 - 1.5 * w) by linarith) hs, hw']

end Estimates

attribute [local irreducible] Cost2 cost2Ball

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {V F W K I J A E P D : Finset G} {x y z b t : G} {s u : Multiset G} {d : ℕ}

omit [DecidableEq G] in
private lemma weighted_pair_sums {a c e f : G} (w : G → ℕ)
    (h : ({a} : Multiset G) + {c} + ({e} + {f}) = {x} + {x} + {z} + {y})
    (ha : w a + w c = 2) (he : w e + w f = 2) (hx : w x ≠ 1 ∨ z = x) :
    ({a + c} : Multiset G) + {e + f} = {x + y} + {x + z} := by
  classical
  let r (v : G) : ℕ := if v = x then 1 else 0
  have cnt := congrArg (value r) h
  simp only [value_add, value_one, r, ite_true] at cnt
  have bound (q v : G) (h : w q + w v = 2) :
      (if q = x then 1 else 0 : ℕ) + (if v = x then 1 else 0) ≤
        1 + (if z = x then 1 else 0) := by
    split_ifs <;> grind
  let p (v : G) : Multiset G := {x + v}
  have key (q v : G) (h : 1 ≤ (if q = x then 1 else 0 : ℕ) + (if v = x then 1 else 0)) :
      p q + p v = {x + x} + {q + v} := by
    by_cases hq : q = x
    · simp [p, hq]
    have hv : v = x := by grind
    rw [hv, add_comm q x]
    exact add_comm _ _
  have h' := congrArg (value p) h
  simp only [value_add, value_one] at h'
  rw [key a c (by have := bound e f he; omega), key e f (by have := bound a c ha; omega)] at h'
  apply add_left_cancel (a := ({x + x} : Multiset G) + {x + x})
  calc
    _ = _ := add_add_add_comm _ _ _ _
    _ = _ := h'
    _ = _ := by unfold p; ac_rfl

omit [DecidableEq G] in
private lemma three_pairs {a c e f g l : G} (w : G → ℕ)
    (h : ({a} : Multiset G) + {c} + ({e} + {f}) + ({g} + {l}) =
      {x} + {x} + {z} + {y} + ({b} + {t}))
    (ha : w a + w c = 2) (he : w e + w f = 2) (hg : w g + w l = 2)
    (hx : w x ≠ 1 ∨ z = x) (hy : w x + w y = 2) (hz : w z = w y)
    (hb : w b + w t = 2) (hc : w b = 1 ↔ w x ≠ 1) :
    ({a + c} : Multiset G) + {e + f} + {g + l} = {x + y} + {x + z} + {b + t} := by
  let p (v : G) : Multiset G := if (w v = 1 ↔ w b = 1) then {v} else 0
  have tag (v u : G) (h : w v + w u = 2) :
      p v + p u = 0 ∨ p v + p u = {v} + {u} := by
    unfold p
    split_ifs <;> simp <;> omega
  have right : p x + p x + p z + p y + (p b + p t) = {b} + {t} := by
    have hp_eq : p x = 0 := ite_eq_right (by omega)
    have hp_eq' : p y = 0 := ite_eq_right (by omega)
    have hp_eq'' : p z = 0 := ite_eq_right (by omega)
    have hp_eqBound : p t = {t} := ite_eq_left (by omega)
    have hp_eqUpper : p b = {b} := ite_eq_left Iff.rfl
    rw [hp_eq, hp_eq', hp_eq'', hp_eqBound, hp_eqUpper]
    simp
  have h' := congrArg (value p) h
  simp only [value_add, value_one, right] at h'
  have cases : ({a} : Multiset G) + {c} = {b} + {t} ∨
      ({e} : Multiset G) + {f} = {b} + {t} ∨ ({g} : Multiset G) + {l} = {b} + {t} := by
    rcases tag _ _ ha with hp_eq | hp_eq <;> rcases tag _ _ he with hp_eq' | hp_eq' <;>
      rcases tag _ _ hg with hp_eq'' | hp_eq'' <;> rw [hp_eq, hp_eq', hp_eq''] at h' <;>
      try simp only [zero_add, add_zero] at h'
    all_goals first | exact Or.inl h' | exact Or.inr (Or.inl h') | exact Or.inr (Or.inr h') |
      (exfalso; simpa using congrArg Multiset.card h')
  have ctr (v u : G) (e : ({v} : Multiset G) + {u} = {b} + {t}) : v + u = b + t := by
    simpa using congrArg Multiset.sum e
  rcases cases with hp_eq | hp_eq | hp_eq
  · rw [hp_eq, add_comm ({b} + {t} : Multiset G) ({e} + {f}), add_right_comm] at h
    rw [ctr _ _ hp_eq, add_comm ({b + t} : Multiset G), add_right_comm]
    exact congrArg (· + ({b + t} : Multiset G)) (weighted_pair_sums w
      (add_right_cancel h) he hg hx)
  · rw [hp_eq, add_right_comm] at h
    rw [ctr _ _ hp_eq, add_right_comm]
    exact congrArg (· + ({b + t} : Multiset G)) (weighted_pair_sums w
      (add_right_cancel h) ha hg hx)
  rw [hp_eq] at h
  rw [ctr _ _ hp_eq, weighted_pair_sums w (add_right_cancel h) ha he hx]

private lemma Parts.clique_forced (h : Parts V W K I ∅)
    (he : Pairing (TestEdge V W K ∅ A E) s u)
    (hs : s = ({x} : Multiset G) + {x} + {b} + {t} + {z} + {y})
    (hx : let w := partWeight W K I 2 1
          (w x ≠ 1 ∨ z = x) ∧ w x + w y = 2 ∧ w z = w y ∧ w b + w t = 2 ∧
            (w b = 1 ↔ w x ≠ 1)) :
    u = {x + y, x + z, b + t} := by
  let w := partWeight W K I 2 1
  obtain ⟨hfst, hsnd, hother, hlast, hextra⟩ := hx
  have total : value w s = 6 := by
    simp only [hs, value_add, value_one, w]
    omega
  have bound (a c : G) (ha : TestEdge V W K ∅ A E a c) : 2 ≤ w a + w c := by
    obtain ⟨hw, hk, _, _⟩ := h.weights 2 1
    unfold w
    rcases ha.1 with ⟨ha, _⟩ | ⟨ha, hc⟩
    · rw [hw _ ha]; omega
    rw [hk _ ha, hk _ (by simpa using hc)]
  obtain ⟨a, c, e, f, g, l, ha, he, hg, rfl, rfl⟩ := he
  have ha' := bound _ _ ha
  have he' := bound _ _ he
  have hg' := bound _ _ hg
  simp [value, Multiset.insert_eq_cons] at total
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hs ⊢
  rw [← add_assoc ({a + c} : Multiset G), ← add_assoc ({x + y} : Multiset G)]
  apply three_pairs w _ (by omega) (by omega) (by omega) hfst hsnd hother hlast hextra
  exact (show _ = ({a} : Multiset G) + ({c} + ({e} + ({f} + ({g} + {l})))) by ac_rfl).trans
    (hs.trans (by ac_rfl))

private lemma Parts.clique_binary (h : Parts V W K I ∅) (hne : x ≠ 0)
    (hr : Residue V F (TestEdge V W K ∅ A E) x y z b t)
    (hc : (x ∈ W ∧ y ∈ I ∧ z ∈ I) ∨ (x ∈ I ∧ y ∈ W ∧ z ∈ W))
    (hb : b ∈ K) (ht : t ∈ K) :
    ∃ a ∈ V, ∃ c ∈ V, x + x - (a + c) ∈ F ∧ (a ≠ x ∨ c ≠ x) := by
  obtain ⟨s, u, R, Y, Z, B, T, he, hu, hv, hs, dy, dz, db, dt, herr⟩ := hr
  have n : s.card = 6 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, e, _⟩ := he
    simp [e, Multiset.insert_eq_cons]
  rw [hs] at n hv
  simp only [Multiset.card_add] at n
  have hR (a) (ha : a ∈ R) : a ∈ V := hv a (by simp [ha])
  have hV_mem : 0 ∈ V := by rw [h.parts]; simp [h.zero]
  have ly := dy.pos
  have lz := dz.pos
  have lb := db.pos
  have lt := dt.pos
  have hlen : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hlen with hn | hn | hn
  · rw [Multiset.card_eq_zero.mp hn] at herr
    exact ⟨0, hV_mem, 0, hV_mem, by simpa using herr, Or.inl hne.symm⟩
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hn
    exact ⟨a, hR a (by simp), 0, hV_mem, by simpa using herr, Or.inr hne.symm⟩
  obtain ⟨a, c, rfl⟩ := Multiset.card_eq_two.mp hn
  rw [dy.one (by omega), dz.one (by omega), db.one (by omega), dt.one (by omega)] at hs
  refine ⟨a, hR a (by simp), c, hR c (by simp),
    by simpa [Multiset.insert_eq_cons] using herr, ?_⟩
  by_contra! e
  rw [e.1, e.2, Multiset.insert_eq_cons, ← Multiset.singleton_add] at hs
  apply hu
  apply h.clique_forced he hs
  obtain ⟨hw, hk, hi, _⟩ := h.weights 2 1
  dsimp only
  rcases hc with ⟨hfst, hsnd, hother⟩ | ⟨hfst, hsnd, hother⟩
  · simp [hw _ hfst, hi _ hsnd, hi _ hother, hk _ hb, hk _ ht]
  simp [hi _ hfst, hw _ hsnd, hw _ hother, hk _ hb, hk _ ht]

/-- An alternative pairing at a loop, with the three discarded words and the
residual word representing three copies of the loop letter up to error. -/
private def CliqueLoopWitness (V F : Finset G) (L : G → G → Prop) (x y b t : G) : Prop :=
  ∃ (s u R Y B T : Multiset G), Pairing L s u ∧ u ≠ {x + y, x + x, b + t} ∧
    (∀ a ∈ s, a ∈ V) ∧ s = R + B + T + Y ∧
    Discard F y Y ∧ Discard F b B ∧ Discard F t T ∧ (3 : ℕ) • x - R.sum ∈ F

private lemma clique_loop {L : G → G → Prop} (hE_mem : 0 ∈ E) (zV : 0 ∈
    V) (hex : Exits A E V L)
    (hp : FourPasses E V P d) {x : G} (hx : x ∈ V) (hxx : Occupied A E x x) {D B T S : Finset G}
    (hS : S ⊆ V) (hD : D ⊆ S) (hB : B ⊆ S) (hT : T ⊆ S)
    (hsep : ∀ y ∈ S, Isolated V (cost2Ball E P 500) y)
    (htest : Test A E d x D B T) :
    ∃ y ∈ D, ∃ b ∈ B, ∃ t ∈ T, CliqueLoopWitness V (cost2Ball E P 500) L x y b t := by
  obtain ⟨P₁, P₂, P₃, hfst, hsnd, hother, hlast⟩ := hp
  let F := cost2Ball E P 500
  have mono {Q} (hq : Q ⊆ P) : cost2Ball E Q 500 ⊆ F := fun _ hh =>
    mem_cost2Ball_iff.mpr (Cost2.up hE_mem (mem_cost2Ball_iff.mp hh) hq le_rfl)
  have iso {Z : Finset G} (hz : Z ⊆ S) := fun y (hy : y ∈ Z) => hsep y (hz hy)
  have shift {h : G} {n : ℕ} (hh : h ∈ n • V) (hn : n ≤ 6) : h ∈ 6 • V :=
    nsmul_subset_nsmul_of_zero zV hn hh
  have step {h a : G} {n : ℕ} (hh : h ∈ n • V) (ha : a ∈ V) :
      h + a ∈ (n + 1) • V := by rw [succ_nsmul]; exact add_mem_add hh ha
  have hx₂ : x + x ∈ 2 • V := by rw [two_smul]; exact add_mem_add hx hx
  let N := nbhdIn D (Occupied A E) x
  have hN : N ⊆ S := (filter_subset _ _).trans hD
  let U := B.filter fun b => threshold d < (nbhdIn T (Occupied A E) b).card
  have hU : U ⊆ S := (filter_subset _ _).trans hB
  have hxb := step hx₂ hx
  obtain ⟨b, hb, eb⟩ := hother.2 F (mono hlast.1) _ (shift hxb (by decide)) U (hU.trans hS)
    htest.2 (iso hU)
  have hxbt := step hxb (hS (hU hb))
  have hM : nbhdIn T (Occupied A E) b ⊆ S := (filter_subset _ _).trans hT
  have h₂P := hother.1.trans hlast.1
  obtain ⟨t, ht, et⟩ := hsnd.2 F (mono h₂P) _ (shift hxbt (by decide))
    _ (hM.trans hS) (mem_filter.mp hb).2 (iso hM)
  obtain ⟨y, hy, ey⟩ := hfst.2 F (mono (hsnd.1.trans h₂P)) _
    (shift (step hxbt (hS (hM ht))) (by decide)) N (hN.trans hS) htest.1 (iso hN)
  obtain ⟨s, u, he, hne, hsv, herr⟩ :=
    hex x y x b t (mem_filter.mp hy).2 hxx (mem_filter.mp ht).2
  have hlen : s.card ≤ 6 := by
    obtain ⟨a, a', c, c', f, f', _, _, _, e, _⟩ := he
    simp [e, Multiset.insert_eq_cons]
  rw [show x + x + b + t + x + y = x + x + x + b + t + y by abel] at herr
  obtain ⟨s₁, Y, e₁, dy, hAfterY⟩ := ey s hlen hsv herr
  rw [e₁, Multiset.card_add] at hlen
  rw [e₁] at hsv
  have hv₁ := fun a (ha : a ∈ s₁) => hsv a (Multiset.mem_add.mpr (.inl ha))
  obtain ⟨s₂, T', e₂, dt, hAfterT⟩ := et s₁ (by omega) hv₁ hAfterY
  rw [e₂, Multiset.card_add] at hlen
  rw [e₂] at hv₁
  have hv₂ := fun a (ha : a ∈ s₂) => hv₁ a (Multiset.mem_add.mpr (.inl ha))
  obtain ⟨s₃, B', e₃, db, hAfterB⟩ := eb s₂ (by omega) hv₂ hAfterT
  refine ⟨y, (mem_filter.mp hy).1, b, (mem_filter.mp hb).1, t,
    (mem_filter.mp ht).1, s, u, s₃, Y, B', T', he, hne, e₁.symm ▸ hsv,
    by rw [e₁, e₂, e₃], dy, db, dt, mem_cost2Ball_iff.mpr ?_⟩
  rw [show (3 : ℕ) • x = x + x + x by rw [show 3 = 2 + 1 from rfl, succ_nsmul, two_smul]]
  exact Cost2.up hE_mem hAfterB hlast.1 (by decide)

private lemma Parts.clique_ternary (h : Parts V W K I ∅) (hx : x ∈ K)
    (hy : y ∈ K) {z : G}
    (ht : (z ∈ K ∧ t ∈ K ∧ ¬ TestEdge V W K ∅ A E x x ∧
        ThreeResidue V F (TestEdge V W K ∅ A E) x y z t) ∨
      (z ∈ W ∧ t ∈ I ∧ CliqueLoopWitness V F (TestEdge V W K ∅ A E) x y z t)) :
    ∃ r : Multiset G, r.card = 3 ∧ (∀ a ∈ r, a ∈ V) ∧ (∃ a ∈ r, a ≠ x) ∧
      (3 : ℕ) • x - r.sum ∈ F ∧ (0 ∈ r ∨ 3 ≤ value (partWeight W K I 2 1) r) := by
  let w := partWeight W K I 2 1
  obtain ⟨hw, hk, hi, _⟩ := h.weights 2 1
  have hn : x ≠ 0 := fun e => disjoint_left.mp h.wk h.zero (e ▸ hx)
  have hV_mem : 0 ∈ V := by rw [h.parts]; simp [h.zero]
  have ht' : ∃ (s u R Y Z T : Multiset G), Pairing (TestEdge V W K ∅ A E) s u ∧
      (∀ a ∈ s, a ∈ V) ∧ s = R + T + Z + Y ∧
      Discard F y Y ∧ Discard F z Z ∧ Discard F t T ∧ (3 : ℕ) • x - R.sum ∈ F ∧
      w t + w z + w y = 3 ∧ s ≠ ({x, x, x} : Multiset G) + {t} + {z} + {y} := by
    rcases ht with ⟨hz, ht, hl, s, u, R, Y, Z, T, he, hu, hv, hs, dy, dz, dt, hr⟩ |
      ⟨hz, ht, s, u, R, Y, Z, T, he, hu, hv, hs, dy, dz, dt, hr⟩
    · exact ⟨s, u, R, Y, Z, T, he, hv, hs, dy, dz, dt, hr,
        by simp [w, hk _ ht, hk _ hz, hk _ hy], fun e => hu (centred_pairs he e (.inl hl))⟩
    refine ⟨s, u, R, Y, Z, T, he, hv, by rw [hs, add_right_comm R], dy, dz, dt, hr,
      by simp [w, hi _ ht, hw _ hz, hk _ hy], ?_⟩
    intro hs'
    apply hu
    apply h.clique_forced he
    · rw [hs']
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl
    simp [hk _ hx, hk _ hy, hw _ hz, hi _ ht]
  obtain ⟨s, u, R, Y, Z, T, he, hv, hs, dy, dz, dt, herr, hw', hne⟩ := ht'
  have n : s.card = 6 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ := he
    simp [ha, Multiset.insert_eq_cons]
  rw [hs] at n hv
  simp only [Multiset.card_add] at n
  have ly := dy.pos
  have lz := dz.pos
  have lt := dt.pos
  have hr : ∀ a ∈ R, a ∈ V := fun a ha => hv a (by simp [ha])
  by_cases hshort : R.card < 3
  · let r := R + Multiset.replicate (3 - R.card) (0 : G)
    have hz : 0 ∈ r := Multiset.mem_add.mpr
      (.inr (Multiset.mem_replicate.mpr ⟨Nat.sub_ne_zero_of_lt hshort, rfl⟩))
    refine ⟨r, by simp [r]; omega, ?_, ⟨0, hz, hn.symm⟩, by simpa [r] using herr, .inl hz⟩
    intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact hr a ha
    rwa [(Multiset.mem_replicate.mp ha).2]
  have hR : R.card = 3 := by omega
  rw [dy.one (by omega), dz.one (by omega), dt.one (by omega)] at hs
  refine ⟨R, hR, hr, ?_, herr, .inr ?_⟩
  · by_contra! hall
    apply hne
    rw [hs, Multiset.eq_replicate_of_mem hall, hR]
    rfl
  have hout := h.output he 2 1 (by decide)
  change 3 * 2 ≤ value w s at hout
  rw [hs, value_add, value_add, value_add, value_one, value_one, value_one] at hout
  change 3 ≤ value w R
  omega

/-- Prices after expanding the wing. The empty word represents zero. -/
noncomputable def cliquePrice (W K : Finset G) (x : G) : ℝ :=
  if x = 0 then 0 else if x ∈ W then 1 / 4 else if x ∈ K then 1 / 2 else 1

/-- Binary moves on the rectangle and ternary moves on the clique. Every output has price at
most two in the expanded alphabet. -/
def CliqueMoves (V W K R F : Finset G) : Prop :=
  ∀ x ∈ V \ R, ∃ r : Multiset G, r.card = (if x ∈ K then 3 else 2) ∧
    (∀ y ∈ r, y ∈ V) ∧ (∃ y ∈ r, y ≠ x) ∧ r.card • x - r.sum ∈ F ∧
    (r.map (cliquePrice W K)).sum ≤ 2

lemma cliquePrice_le (W K : Finset G) (x : G) : cliquePrice W K x ≤ 1 := by
  unfold cliquePrice
  split_ifs <;> norm_num

private lemma Parts.clique_value (h : Parts V W K I ∅) {r : Multiset G}
    (hr : r.card = 3) (hv : ∀ y ∈ r, y ∈ V)
    (hh : 0 ∈ r ∨ 3 ≤ value (partWeight W K I 2 1) r) :
    (r.map (cliquePrice W K)).sum ≤ 2 := by
  have rate (y : G) (hy : y ∈ V) : cliquePrice W K y + 3 / 8 *
    (partWeight W K I 2 1 y : ℝ) ≤ 1 := by
    rw [h.parts] at hy
    simp only [mem_union, notMem_empty, or_false] at hy
    unfold cliquePrice partWeight
    split_ifs <;> norm_num
    tauto
  rcases hh with hz | hh
  · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hz
    rw [Multiset.card_cons] at hr
    obtain ⟨y, z, rfl⟩ := Multiset.card_eq_two.mp (show u.card = 2 by omega)
    simp [Multiset.insert_eq_cons, show cliquePrice W K 0 = 0 by simp [cliquePrice]]
    linarith only [cliquePrice_le W K y, cliquePrice_le W K z]
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp hr
  simp only [value, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hh ⊢
  have h' := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast at h'
  linarith only [rate a (hv _ (by simp)), rate b (hv _ (by simp)), rate c (hv _ (by simp)), h']

variable {R T : Finset G} {g : ℝ} {c q : ℕ}

private lemma clique_supply (B D T : Finset G) (hR : (R.card : ℝ) ≤ g)
    (hm : (threshold d : ℝ) ≤ g) (hB : 3 * g < (B \ T).card)
    (hd : ∀ x ∈ B \ T, 4 * g < (nbhdIn D (Occupied A E) x).card) :
    let good := fun x => threshold d < (nbhdIn (D \ R) (Occupied A E) x).card
    (∀ x ∈ B \ T, good x) ∧ threshold d < ((B \ R).filter good).card := by
  intro good
  have enough (U : Finset G) (hu : 3 * g < U.card) : threshold d < (U \ R).card := by
    have h : U.card ≤ (U \ R).card + R.card := card_le_card_sdiff_add_card
    have h' : (U.card : ℝ) ≤ (U \ R).card + (R.card : ℝ) := by exact_mod_cast h
    exact_mod_cast (show (threshold d : ℝ) < (U \ R).card by linarith)
  have all (x) (hx : x ∈ B \ T) : good x := by
    have h := enough (nbhdIn D (Occupied A E) x) (by
      linarith only [hd x hx, hR, Nat.cast_nonneg (α := ℝ) R.card])
    apply h.trans_le (card_le_card ?_)
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    obtain ⟨hd', e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hd', hn⟩, e⟩
  refine ⟨all, (enough _ hB).trans_le (card_le_card ?_)⟩
  intro x hx
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hn⟩, all x hx⟩

/-- A single set of marks certifies both rule lengths. The exceptional sources T may still be
used as neighbours. -/
theorem clique_rules [Finite G] (hu : Uniform A 3 2) (hzero : 0 ∈ E) (hsym : -E = E)
    (hv : V = (W ∪ K) ∪ I) (hW_mem : 0 ∈ W) (hwk : Disjoint W K) (hwi : Disjoint (W ∪ K) I)
    (hcov : A ⊆ ((W + V) ∪ (K + K)) + E)
    {l : ℕ} (hl : 0 < l) (hdom : 2 ^ l * (l • E).card ^ 2 < 3 ^ l)
    (hsmall : ((3 * l) • E).card < (Nat.card G).minFac)
    (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q)
    (hm : ((7 * (2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ g)
    (hw : 3 * g < (W \ T).card) (hi : 3 * g < (I \ T).card)
    (hk : 3 * g < (K \ T).card)
    (ht : let adj := fun a b => (A ∩ ({a + b} + E)).Nonempty
      ManyNeighbours adj g T W I ∧ ManyNeighbours adj g T I W ∧ ManyNeighbours adj g T K K) :
    ∃ P : Finset G, P.card ≤ 56 * q * c ∧
      ∀ (R F : Finset G) (t : ℕ), 0 ∈ F → 0 ∈ R → (R.card : ℝ) ≤ g →
        cost2Ball E P 500 ⊆ F → Apart V R F t → CliqueMoves V W K (R ∪ T) F := by
  have h : Parts V W K I ∅ := ⟨by simpa using hv, hW_mem, hwk, by simp, by simpa using hwi⟩
  have hs (x) (hx : x ∈ E) : -x ∈ E := by rw [← hsym]; exact neg_mem_neg hx
  have zv : 0 ∈ V := by rw [hv]; simp [hW_mem]
  have wv : W ⊆ V := by rw [hv]; exact subset_union_left.trans subset_union_left
  have kv : K ⊆ V := by rw [hv]; exact subset_union_right.trans subset_union_left
  have iv : I ⊆ V := by rw [hv]; exact subset_union_right
  obtain ⟨hfst, hsnd⟩ := h.cover (by simpa using hcov)
  have he := project_exit hu hs hfst hsnd hl hdom hsmall
  obtain ⟨P, hP, hp⟩ := four_passes hzero hs zv hc hd hcd hq
  refine ⟨P, hP, ?_⟩
  intro R F t zf zr hR hF hap
  obtain ⟨tw, sw⟩ := clique_supply (A := A) (E := E) (d := d) W I T hR hm hw ht.1.2
  obtain ⟨ti, _⟩ := clique_supply (A := A) (E := E) (d := d) I W T hR hm hi ht.2.1.2
  obtain ⟨tk, sk⟩ := clique_supply (A := A) (E := E) (d := d) K K T hR hm hk ht.2.2.2
  have iso (y) (hy : y ∈ V \ R) (z) (hz : z ∈ V) (e : y - z ∈ cost2Ball E P 500) : y = z := by
    by_contra hne
    apply hap y hy z hz hne 1 one_pos (Nat.one_le_pow _ _ (by decide))
    rw [one_smul]
    apply nsmul_subset_nsmul_of_zero zf (r := 1) (Nat.one_le_iff_ne_zero.mpr (by positivity))
    simpa using hF e
  have kw := sdiff_subset_sdiff kv (Subset.refl R)
  have ww := sdiff_subset_sdiff wv (Subset.refl R)
  have iw := sdiff_subset_sdiff iv (Subset.refl R)
  intro x hx
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  have hr : x ∉ R := fun h => hn (mem_union_left _ h)
  have nx : x ≠ 0 := fun e => hr (e.symm ▸ zr)
  have nt : x ∉ T := fun h => hn (mem_union_right _ h)
  by_cases hK : x ∈ K
  · have tk' := tk x (mem_sdiff.mpr ⟨hK, nt⟩)
    have mov : ∃ y ∈ K, ∃ z t, (z ∈ K ∧ t ∈ K ∧ ¬ TestEdge V W K ∅ A E x x ∧
          ThreeResidue V (cost2Ball E P 500) (TestEdge V W K ∅ A E) x y z t) ∨
        (z ∈ W ∧ t ∈ I ∧ CliqueLoopWitness V (cost2Ball E P 500)
          (TestEdge V W K ∅ A E) x y z t) := by
      by_cases hxx : Occupied A E x x
      · obtain ⟨y, hy, b, hb, a, ha, ht⟩ := clique_loop hzero zv he hp hx hxx
          sdiff_subset kw ww iw iso ⟨tk', sw⟩
        exact ⟨y, (mem_sdiff.mp hy).1, b, a, .inr ⟨(mem_sdiff.mp hb).1,
          (mem_sdiff.mp ha).1, ht⟩⟩
      obtain ⟨y, hy, z, hz, a, ha, ht⟩ := test_three hzero zv he hp zf hF hap hx kv tk'
      exact ⟨y, hy, z, a, .inl ⟨hz, ha, fun h => hxx h.2, ht⟩⟩
    obtain ⟨y, hy, z, a, htest⟩ := mov
    obtain ⟨r, len, out, diff, err, pay⟩ := h.clique_ternary hK hy htest
    exact ⟨r, by simpa [hK] using len, out, diff, by rw [len]; exact hF err,
      h.clique_value len out pay⟩
  have mov : ∃ a ∈ V, ∃ b ∈ V, x + x - (a + b) ∈ cost2Ball E P 500 ∧
    (a ≠ x ∨ b ≠ x) := by
    have h' : x ∈ W ∨ x ∈ I := by rw [hv, mem_union, mem_union] at hx; tauto
    rcases h' with h' | h'
    · obtain ⟨y, hy, z, hz, b, hb, a, ha, ht⟩ := four_cancellations hzero zv he hp hx
        sdiff_subset iw kw kw iso ⟨tw x (mem_sdiff.mpr ⟨h', nt⟩), sk⟩
      exact h.clique_binary nx ht (.inl ⟨h', (mem_sdiff.mp hy).1, (mem_sdiff.mp hz).1⟩)
        (mem_sdiff.mp hb).1 (mem_sdiff.mp ha).1
    obtain ⟨y, hy, z, hz, b, hb, a, ha, ht⟩ := four_cancellations hzero zv he hp hx
      sdiff_subset ww kw kw iso ⟨ti x (mem_sdiff.mpr ⟨h', nt⟩), sk⟩
    exact h.clique_binary nx ht (.inr ⟨h', (mem_sdiff.mp hy).1, (mem_sdiff.mp hz).1⟩)
      (mem_sdiff.mp hb).1 (mem_sdiff.mp ha).1
  obtain ⟨a, ha, b, hb, err, diff⟩ := mov
  refine ⟨{a, b}, by simp [hK, Multiset.insert_eq_cons], ?_, ?_, ?_, ?_⟩
  · simp [ha, hb]
  · rcases diff with h | h
    · exact ⟨a, by simp, h⟩
    exact ⟨b, by simp, h⟩
  · simpa [Multiset.insert_eq_cons, two_smul] using hF err
  simp [Multiset.insert_eq_cons]
  linarith only [cliquePrice_le W K a, cliquePrice_le W K b]

/-- A small additional root set suffices even when the word is fixed in advance. Restrict to a
closed set before applying the separation bound. -/
lemma CliqueMoves.paths {t : ℕ} (h : CliqueMoves V W K R F)
    (hF_mem : 0 ∈ F) (hs : ∀ x ∈ F, -x ∈ F) (zr : 0 ∈ R)
    (ht : 0 < t) (hap : Apart V R F t) :
    ∃ (S : Finset G) (rule : G → Multiset G),
      t * S.card ≤ V.card + t * R.card ∧ MixedRules V S F rule ∧
      (∀ x ∈ V \ S, (rule x).card = (if x ∈ K then 3 else 2)) ∧
      (∀ x ∈ V \ S, ((rule x).map (cliquePrice W K)).sum ≤ 2) := by
  choose! rule len out diff err cost using h
  let L (x y : G) := y ∈ rule x
  let k (x : G) := if x ∈ K then 3 else 2
  have big (U) (hu : U ⊆ V \ R) (hn : U.Nonempty) (hc : Trap L U) : t ≤ U.card := by
    have hm : ∀ x ∈ U \ R, ∃ y, y ≠ x ∧ Links k U F ∅ 1 x y := by
      intro x hx
      have hx' := (mem_sdiff.mp hx).1
      have hv := hu hx'
      obtain ⟨y, hy, ne⟩ := diff x hv
      refine ⟨y, ne, hc x hx' y hy, ?_⟩
      obtain ⟨r, eq⟩ := Multiset.exists_cons_of_mem hy
      have hl : (rule x).card = k x := len _ hv
      have he := err x hv
      rw [hl, eq, Multiset.sum_cons] at he
      rw [eq, Multiset.card_cons] at hl
      refine ⟨r.sum, ?_, by simpa only [cost_empty, one_smul] using he⟩
      rw [show k x - 1 = r.card by omega]
      exact sum_in_power fun a ha => hc x hx' a (by
        change a ∈ rule x
        rw [eq]
        exact Multiset.mem_cons_of_mem ha)
    have hsub : U ⊆ U \ R := fun x hx => mem_sdiff.mpr ⟨hx, (mem_sdiff.mp (hu hx)).2⟩
    refine trap_size hF_mem hs (fun x => ?_) (fun x => ?_) ht zr hm ?_ U hsub hn
      (fun _ _ _ h => h.1)
    · unfold k; split <;> decide
    · unfold k; split <;> decide
    intro x hx a ha ne j hj hj'
    simpa only [mul_one, cost_empty] using
      hap x (hu (mem_sdiff.mp hx).1) a (mem_sdiff.mp (hu ha)).1 ne j hj hj'
  obtain ⟨B, hb, hit⟩ := trap_roots L (V \ R) big
  have hsub : V \ (B ∪ R) ⊆ V \ R := sdiff_subset_sdiff Subset.rfl subset_union_right
  refine ⟨B ∪ R, rule, ?_, ⟨?_, fun x hx => out _ (hsub hx), ?_,
    fun x hx => err _ (hsub hx)⟩,
    fun x hx => len _ (hsub hx), fun x hx => cost _ (hsub hx)⟩
  · refine (Nat.mul_le_mul_left _ (card_union_le B R)).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add_right (hb.trans (card_le_card sdiff_subset)) _
  · intro x hx
    rw [len x (hsub hx)]
    split <;> decide
  intro U hu hn
  by_contra! h
  obtain ⟨x, hx, hB⟩ := hit U (hu.trans hsub) hn h
  exact (mem_sdiff.mp (hu hx)).2 (mem_union_left _ hB)

section Logarithms

variable [Finite G] {B U D₀ D₁ : Finset G} {t r₀ r₁ : ℕ}

omit [Finite G] [AddCommGroup G] [DecidableEq G] in
lemma price_log {b : ℕ} (hb : 2 ≤ b) (hb3 : b ≤ 3)
    (ht : 0 < t) (hB : B ⊆ V) (price : G → ℝ)
    (hpos : ∀ a ∈ B, 0 < price a ∧ price a ≤ 1)
    (hcard : t * U.card ≤ 2 * V.card + t * (R.card + 2))
    (hp : let e := D₀.card + D₁.card
    ((Nat.card G).minFac : ℝ) * ∏ a ∈ B, price a ≤
      (b : ℝ) ^ B.card * 6 ^ (U.card + e) *
        (((B.card : ℝ) + e + 1) * (2 * b + 18)) ^ e *
        (1 + (r₀ : ℝ)) ^ D₀.card * (1 + (r₁ : ℝ)) ^ D₁.card) :
    Real.log ((Nat.card G).minFac : ℝ) ≤
      (∑ a ∈ B, Real.log (b / price a)) +
        coverCharge V.card R.card t D₀.card D₁.card r₀ r₁ := by
  have hP : (0 : ℝ) < (Nat.card G).minFac := by exact_mod_cast Nat.minFac_pos _
  have hprod := prod_pos (s := B) (fun a ha => (hpos a ha).1)
  have h := Real.log_le_log (mul_pos hP hprod) hp
  rw [Real.log_mul hP.ne' hprod.ne', Real.log_prod (fun a ha => (hpos a ha).1.ne')] at h
  have hbb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  push_cast at h
  simp (disch := positivity) only [Real.log_mul, Real.log_pow] at h
  have he : (∑ a ∈ B, Real.log (b / price a)) =
      B.card * Real.log b - ∑ a ∈ B, Real.log (price a) := by
    simp only [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl fun a ha => Real.log_div hbb.ne' (hpos a ha).1.ne'
  rw [he]
  have hU' : (U.card : ℝ) ≤ 2 * V.card / (t : ℝ) + R.card + 2 := by
    have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
    have hc : (t : ℝ) * U.card ≤ 2 * V.card + t * ((R.card : ℝ) +
      2) := by exact_mod_cast hcard
    field_simp
    linarith
  have hB' : (B.card : ℝ) ≤ V.card := by exact_mod_cast card_le_card hB
  have hd : (0 : ℝ) ≤ D₀.card + (D₁.card : ℝ) := by positivity
  have hb3' : (b : ℝ) ≤ 3 := by exact_mod_cast hb3
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log
    (show (0 : ℝ) < (B.card + ((D₀.card : ℝ) + D₁.card) + 1) * (2 *
      (b : ℝ) + 18) by positivity)
    (mul_le_mul (add_le_add_left (add_le_add_left hB' ((D₀.card : ℝ) + D₁.card)) 1)
      (show 2 * (b : ℝ) + 18 ≤ 24 by linarith) (by positivity) (by positivity))) hd
  simp only [Nat.cast_add] at h
  simp only [coverCharge]
  simp (disch := positivity) only [Real.log_mul] at hlog ⊢
  linarith only [h, hlog, mul_le_mul_of_nonneg_right hU' (show 0 ≤ Real.log 6 by positivity)]

omit [Finite G] in
private lemma clique_words (hF_mem : 0 ∈ F) (hB : W ∪ K ∪ T ⊆ V)
    (hexp : V ⊆ W ∪ K ∪ T ∪ ((2 : ℕ) • W + (W ∪ K) + F)) :
    let B := (W ∪ K ∪ T).erase 0
    ∃ w : G → Multiset G, (∀ a ∈ B, w a = {a}) ∧
      (∀ x ∈ V, ∀ a ∈ w x, a ∈ B) ∧
      (∀ x ∈ V, ((w x).map (cliquePrice W K)).sum ≤ cliquePrice W K x) ∧
      ∀ x ∈ V, x - (w x).sum ∈ F := by
  intro B
  let p := cliquePrice W K
  let f (x : G) : Multiset G := if x = 0 then 0 else {x}
  have supp (x) (hx : x ∈ W ∪ K ∪ T) (a) (ha : a ∈ f x) : a ∈ B := by
    unfold f at ha
    split at ha
    · simp at ha
    exact (Multiset.mem_singleton.mp ha).symm ▸ mem_erase.mpr ⟨by assumption, hx⟩
  have val (x) : (f x).sum = x := by by_cases h : x = 0 <;> simp [f, h]
  have pay (x) : ((f x).map p).sum = p x := by
    by_cases h : x = 0 <;> simp [f, h, p, cliquePrice]
  have all (x) (hx : x ∈ V) : ∃ u : Multiset G, (x ∈ B → u = {x}) ∧
      (∀ a ∈ u, a ∈ B) ∧ (u.map p).sum ≤ p x ∧ x - u.sum ∈ F := by
    by_cases h : x ∈ W ∪ K ∪ T
    · exact ⟨f x, fun h => ite_eq_right (mem_erase.mp h).1, supp x h,
        (pay x).le, by simpa [val] using hF_mem⟩
    have hn (h' : x ∈ B) := h (mem_erase.mp h').2
    by_cases hz : x = 0
    · exact ⟨0, fun h => (hn h).elim, by simp, by simp [hz, p, cliquePrice], by simpa [hz]⟩
    obtain ⟨s, hs, e, he, heq⟩ := mem_add.mp ((mem_union.mp (hexp hx)).resolve_left h)
    obtain ⟨r, hr, c, hc, rfl⟩ := mem_add.mp hs
    rw [two_smul] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hr
    refine ⟨f a + f b + f c, fun h => (hn h).elim, ?_, ?_, ?_⟩
    · intro y hy
      rcases Multiset.mem_add.mp hy with hy | hy
      · rcases Multiset.mem_add.mp hy with hy | hy
        · exact supp _ (mem_union_left _ (mem_union_left _ ha)) y hy
        exact supp _ (mem_union_left _ (mem_union_left _ hb)) y hy
      exact supp _ (mem_union_left _ hc) y hy
    · simp only [Multiset.map_add, Multiset.sum_add, pay]
      have cheap (u) (hu : u ∈ W) : p u ≤ 1 / 4 := by
        simp only [p, cliquePrice, hu, ite_true]; split <;> norm_num
      have cheap' : p c ≤ 1 / 2 := by
        rcases mem_union.mp hc with hc | hc
        · exact (cheap _ hc).trans (by norm_num)
        simp only [p, cliquePrice, hc, ite_true]; split_ifs <;> norm_num
      simp only [mem_union, not_or] at h
      rw [show p x = 1 by simp [p, cliquePrice, hz, h.1.1, h.1.2]]
      linarith only [cheap a ha, cheap b hb, cheap']
    simp only [Multiset.sum_add, val, ← heq, add_sub_cancel_left]
    exact he
  choose! w base out budget err using all
  exact ⟨w, fun a ha => base a (hB (mem_erase.mp ha).2) ha, out, budget, err⟩

lemma CliqueMoves.expanded (hA : A.Nonempty) (hu : Uniform A 3 2)
    (hF_mem : 0 ∈ F) (hs : ∀ x ∈ F, -x ∈ F) (zr : 0 ∈ R)
    (ht : 0 < t) (hm : CliqueMoves V W K R F) (hap : Apart V R F t)
    (herr : F ⊆ signedBall r₀ D₀ + signedBall r₁ D₁) (hcov : A ⊆ V + V + F)
    (hB : W ∪ K ∪ T ⊆ V) (hd : Disjoint W K) (hd' : Disjoint (W ∪ K) T)
    (hexp : V ⊆ W ∪ K ∪ T ∪ ((2 : ℕ) • W + (W ∪ K) + F)) :
    Real.log ((Nat.card G).minFac : ℝ) ≤
      (3 * W.card + 2 * K.card + (T.card : ℝ)) * Real.log 2 +
        coverCharge V.card R.card t D₀.card D₁.card r₀ r₁ := by
  let B := (W ∪ K ∪ T).erase 0
  let p := cliquePrice W K
  have hb : B ⊆ V := (erase_subset _ _).trans hB
  have hp (x) (hx : x ∈ B) : 0 < p x ∧ p x ≤ 1 := by
    refine ⟨?_, cliquePrice_le _ _ _⟩
    simp only [p, cliquePrice, ite_eq_right (mem_erase.mp hx).1]
    split_ifs <;> norm_num
  obtain ⟨w, base, supp, pay, err⟩ := clique_words hF_mem hB hexp
  obtain ⟨S, rule, num, mix, len, cost⟩ := hm.paths hF_mem hs zr ht hap
  have bound := weighted_rule_bound hA hu (by decide : 2 ≤ 2) hb rule w p p
    (fun x _ => cliquePrice_le _ _ _) hp base supp pay
    (by intro x hx; rw [len x hx]; split <;> decide)
    (by
      intro x hx
      rw [len x hx]
      unfold p cliquePrice
      split_ifs <;> norm_num)
    (fun x hx => by simpa [p] using cost x hx) mix.out mix.path
    (hcov.trans (add_subset_add_left herr)) (fun x hx => herr (err x hx))
    (fun x hx => herr (mix.err x hx))
  have num' : t * S.card ≤ 2 * V.card + t * (R.card + 2) := by
    rw [Nat.mul_add]
    omega
  have hlog := price_log le_rfl (by decide) ht hb p hp num' bound
  refine hlog.trans (add_le_add_left ?_ _)
  let l (x : G) := Real.log (2 / p x)
  have hlog' := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hlog_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog_eq' : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have w' (x) (hx : x ∈ W) : l x ≤ 3 * Real.log 2 := by
    by_cases hz : x = 0 <;> norm_num [l, p, cliquePrice, hx, hz, hlog_eq']
    positivity
  have k' (x) (hx : x ∈ K) : l x ≤ 2 * Real.log 2 := by
    by_cases hz : x = 0 <;>
      norm_num [l, p, cliquePrice, hx, hz, disjoint_left.mp hd.symm hx, hlog_eq]
    positivity
  have t' (x) (hx : x ∈ T) : l x ≤ Real.log 2 := by
    have hn := disjoint_left.mp hd'.symm hx
    simp only [mem_union, not_or] at hn
    by_cases hz : x = 0 <;> simp [l, p, cliquePrice, hz, hn.1, hn.2, hlog']
  have step : ∑ x ∈ B, l x ≤ ∑ x ∈ W ∪ K ∪ T, l x := by
    apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    intro x hx hx'
    have e : x = 0 := by by_contra hn; exact hx' (mem_erase.mpr ⟨hn, hx⟩)
    simp [e, l, p, cliquePrice]
  push_cast
  refine step.trans ?_
  rw [sum_union hd', sum_union hd]
  have le := add_le_add (add_le_add (sum_le_sum w') (sum_le_sum k')) (sum_le_sum t')
  simp only [sum_const, nsmul_eq_mul] at le
  linarith only [le]

end Logarithms

open Filter

section Costs

variable {G : Type} [AddCommGroup G] [DecidableEq G] {V K R : Finset G}

/-- Neither way of paying for a rectangle and a clique can be cheap. -/
def CliqueExcluded (A U F R : Finset G) (s ζ : ℝ) : Prop :=
  ∀ V ⊆ U, ∀ T : Finset G, (T.card : ℝ) ≤ 32 * (ζ * s) →
    ∀ W K : Finset G, CliqueMoves V W K (R ∪ T) F → A ⊆ V + V + F →
      3.278 * s < (V.card : ℝ) + 0.59 * K.card ∧
      ∀ B : Finset G, W ∪ K ∪ B ⊆ V → Disjoint W K → Disjoint (W ∪ K) B →
        V ⊆ W ∪ K ∪ B ∪ ((2 : ℕ) • W + (W ∪ K) + F) →
        3.281 * s < 3 * W.card + 2 * K.card + (B.card : ℝ)
lemma log2_threshold : 3.281 * Real.log 2 < Real.sqrt 2 * Real.log 5 := by
  have h := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (65 : ℕ) < 5 ^ (28 : ℕ))
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  have hs : (1.414 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  linarith [mul_lt_mul_of_pos_right hs hlog]

omit [AddCommGroup G] in
lemma clique_ruleCost {r : G → Multiset G} {s : ℝ} (hs : 0 ≤ s)
    (len : ∀ x ∈ V \ R, (r x).card = (if x ∈ K then 3 else 2))
    (size : (V.card : ℝ) + 0.59 * K.card ≤ 3.278 * s) :
    ruleCost V R r (1 / 10000) ≤ 3.281 * Real.log 2 * s := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hlog_le : Real.log (3 + 1 / 10000) ≤ 1.59 * Real.log 2 := by
    have h := Real.log_le_log (by positivity)
      (by norm_num : (3 + 1 / 10000 : ℝ) ^ (100 : ℕ) ≤ 2 ^ (159 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith only [h]
  have h : Real.log (2 + 1 / 10000) ≤ 1.0005 * Real.log 2 := by
    have p := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have u := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 + 1 / 10000) / 2)
    rw [Real.log_div (by norm_num) (by norm_num)] at u
    linarith only [p, u]
  have price (x) (hx : x ∈ V \ R) :
      Real.log ((r x).card + 1 / 10000) ≤
        1.0005 * Real.log 2 + (if x ∈ K then 1 else 0 : ℝ) * (0.59 * Real.log 2) := by
    rw [len _ hx]
    split <;> push_cast <;> linarith only [hlog, hlog_le, h]
  have bound := sum_le_sum price
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_boole] at bound
  have le : ((V \ R).card : ℝ) ≤ V.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have le' : (((V \ R).filter (· ∈ K)).card : ℝ) ≤ K.card :=
    Nat.cast_le.mpr (card_le_card (fun _ hx => (mem_filter.mp hx).2))
  have hsize : 1.0005 * ((V \ R).card : ℝ) + 0.59 * ((V \ R).filter (· ∈ K)).card
      ≤ 3.281 * s := by
    linarith only [hs, size, le, le', Nat.cast_nonneg (α := ℝ) K.card]
  unfold ruleCost
  linarith only [bound, mul_le_mul_of_nonneg_right hsize hlog]

lemma eventual_clique_exclusion {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ (t₃ : ℕ) (σ : ℝ), 0 < σ ∧ ∀ᶠ s : ℝ in atTop,
      ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      ∀ (A U R X Y F : Finset G) (a b t : ℕ) (ζ : ℝ),
        let s₀ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ := (Real.log s) ^ ((1 : ℝ) / 4)
        A.Nonempty → Uniform A 3 2 → (U.card : ℝ) ≤ C * s →
        0 ∈ R → (R.card : ℝ) ≤ ζ * s → t₃ ≤ t → 0 < ζ → ζ ≤ σ →
        (X.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
        Real.log (2 + (a : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
        (Y.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
        Real.log (2 + (b : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
        0 ∈ F → F ⊆ signedBall a X + signedBall b Y →
        Apart U R (signedBall a X + signedBall b Y) t →
        (¬ Real.log ((Nat.card G).minFac : ℝ) ≤ (Real.sqrt 2 + ε) * Real.log 5 * s) →
        CliqueExcluded A U F R s ζ := by
  obtain ⟨t₀, δ, ht₀, hδ, small⟩ := eventual_charge hC hε
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  obtain ⟨σ, hσ, pre⟩ := eventual_projection hC (mul_pos hε hlog)
    (by norm_num : (0 : ℝ) < 1 / 10000) (by norm_num)
  obtain ⟨f, θ, hθ, _, pay⟩ := pre 1 one_pos
  let u := Nat.ceil (2 * C / σ)
  have hu' : 0 < u := Nat.ceil_pos.mpr (by positivity)
  have hcost : 2 * C ≤ (u : ℝ) * σ := (div_le_iff₀ hσ).mp (Nat.le_ceil _)
  refine ⟨max t₀ u, min δ σ / 70, by positivity, ?_⟩
  filter_upwards [small, pay, eventually_gt_atTop 0] with s charge price hs
  intro G _ _ _ A U R X Y F a b t ζ s₀ u₀ hA hu hU zR hR ht hz hζ hx ha hy hb zF he hap cut
    V hV T hT W K moves cov
  let E := signedBall a X + signedBall b Y
  have hzero := he zF
  have sym : ∀ x ∈ E, -x ∈ E := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    rw [neg_add]
    exact add_mem_add (neg_mem_signedBall hy) (neg_mem_signedBall hz)
  have root : ((R ∪ T).card : ℝ) ≤ min δ σ / 2 * s := by
    have hc : ((R ∪ T).card : ℝ) ≤ R.card + (T.card :
      ℝ) := by exact_mod_cast card_union_le _ _
    linarith only [hc, hR, hT, mul_le_mul_of_nonneg_right hζ hs.le, mul_pos hz hs]
  have hr := hap.restrict hV (subset_union_left (s₂ := T))
  have hv := (Nat.cast_le.mpr (card_le_card hV)).trans hU
  have z := mem_union_left T zR
  have move : CliqueMoves V W K (R ∪ T) E := by
    intro x hxx
    obtain ⟨w, n, supp, diff, err, cost⟩ := moves x hxx
    exact ⟨w, n, supp, diff, he err, cost⟩
  have cov' : A ⊆ V + V + E := cov.trans (add_subset_add_left he)
  have aim := mul_le_mul_of_nonneg_right log2_threshold.le hs.le
  constructor
  · apply lt_of_not_ge
    intro size
    obtain ⟨S, r, hS, mix, len, _⟩ := move.paths hzero sym z hu'
      (hr.shorten hzero ((le_max_right _ _).trans ht))
    have hs' : (S.card : ℝ) ≤ σ * s := by
      have hcardu_le : (u : ℝ) * S.card ≤ V.card + u * ((R ∪ T).card : ℝ) := by
        exact_mod_cast hS
      have hcardR_le : ((R ∪ T).card : ℝ) ≤ σ / 2 * s := root.trans
        (mul_le_mul_of_nonneg_right (by gcongr; exact min_le_right _ _) hs.le)
      have hu_pos : 0 < (u : ℝ) := by exact_mod_cast hu'
      apply le_of_mul_le_mul_left _ hu_pos
      linarith only [hcardu_le, hv, mul_le_mul_of_nonneg_left hcardR_le hu_pos.le,
        mul_le_mul_of_nonneg_right hcost hs.le]
    have empty : MixedRules (∅ : Finset G) ∅ E (fun _ => 0) := by
      constructor <;> simp
    have p := (price G A ∅ ∅ X Y ∅ a b 1 _ hA hu
      (by simp only [card_empty, Nat.cast_zero]; positivity)
      (by simp only [card_empty, Nat.cast_zero]; positivity) (by simp) hx ha hy hb empty).1
    have sub : E ⊆ cost2Ball (signedBall 1 (∅ : Finset G) + E) ∅ 1 :=
      Subset.trans (fun x h => mem_add.mpr ⟨0, zero_mem_signedBall _ _,
        x, h, zero_add _⟩)
        (subset_cost_of_pos _ (by
          simpa using add_mem_add (zero_mem_signedBall 1 (∅ : Finset G)) hzero) one_pos)
    have h := p V S V r (.inl (cov'.trans (add_subset_add_left sub))) hv hs'
      (.inl {mix with err := fun x hx => sub (mix.err x hx)})
    have e : ruleCost (∅ : Finset G) ∅ (fun _ => 0) (1 / 10000) = 0 := by simp [ruleCost]
    rw [e] at h
    apply cut
    linarith only [aim, h, clique_ruleCost hs.le len size]
  intro B hB hd hd' hexp
  apply lt_of_not_ge
  intro size
  have hr' : ((R ∪ T).card : ℝ) ≤ δ * s := by
    linarith only [root, mul_le_mul_of_nonneg_right (min_le_left δ σ) hs.le, mul_pos hδ hs]
  have hc := charge _ _ _ _ _ _ hv hr' hx ha
    (by rw [show -1 / 4 * u₀ = -u₀ / 4 by ring]; exact hy)
    (by rw [show 1 / 8 * u₀ = u₀ / 8 by ring]; exact hb)
  have h := CliqueMoves.expanded hA hu hzero sym z ht₀ move
    (hr.shorten hzero ((le_max_left _ _).trans ht)) (Subset.refl E) cov' hB hd hd'
    (hexp.trans (union_subset_union Subset.rfl (add_subset_add_left he)))
  apply cut
  linarith only [aim, h, hc, mul_le_mul_of_nonneg_right size (show 0 ≤ Real.log 2 by positivity)]

end Costs

section Frame
variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A U E H F W K I J X R L : Finset G} {Δ c q m d : ℕ} {s ε ζ r : ℝ}

lemma PivotSource.clique_near {proper : Bool} (h : PivotSource A U E H X W K I J Δ c q m proper)
    (hΔ : 1 ≤ Δ) : NearFull A H (K ∪ J) K (J.card + (24 * Δ + Δ + 1)) := by
  classical
  obtain ⟨V, W, K, I, J, f, N, C, M, Q, a, rfl, rfl, rfl, rfl, rfl, _, hf, p, _,
    hc, _, hwit, _⟩ := h
  have hr : K ∪ J ⊆ V := by rw [← p.cover]; exact subset_union_right
  have hk := subset_union_left.trans hr
  have hj := subset_union_right.trans hr
  have miss (x) (hx : x ∈ K) : ((K ∪ J) \ nbhdIn V N x).card ≤ J.card := by
    have sub : (K ∪ J) \ nbhdIn V N x ⊆ (K ∪ J) \ nbhdIn (K ∪ J) N x :=
      sdiff_subset_sdiff Subset.rfl (filter_subset_filter _ hr)
    have hdeg : K.card ≤ (nbhdIn (K ∪ J) N x).card := p.internal x (mem_union_left _ hx)
    refine (card_le_card sub).trans ?_
    rw [card_sdiff_of_subset (show nbhdIn (K ∪ J) N x ⊆ K ∪ J from filter_subset _ _)]
    have := card_union_le K J
    omega
  have sub : (K.image f).erase 0 ∪ (J.image f).erase 0 ⊆ insert 0 ((K ∪ J).image f) := by
    rw [image_union]
    exact (union_subset_union (erase_subset _ _) (erase_subset _ _)).trans (subset_insert _ _)
  have hnear := near_of_witnesses hk hr f sub hc miss hwit
  have hj' : J.card ≤ ((J.image f).erase 0).card + 1 := by
    have eq := card_image_of_injOn (hf.mono (show (↑J : Set (Finset G)) ⊆ ↑V from hj))
    by_cases hz : 0 ∈ J.image f
    · rw [card_erase_of_mem hz, eq]
      omega
    rw [erase_eq_of_notMem hz, eq]
    omega
  exact fun x hx => (hnear x hx).trans (by omega)

lemma RectParts.clique_many (p : RectParts X W K I J)
    (hi : NearFull A H W I d) (hk : NearFull A H (K ∪ J) K (J.card + d))
    (hd : 4 * (d : ℝ) ≤ r) (hw : 8 * r < W.card) (hi' : 8 * r < I.card)
    (hk' : 8 * r < K.card) (hj : (J.card : ℝ) ≤ 8 * r) :
    let adj := fun a b => (A ∩ ({a + b} + H)).Nonempty
    ∃ T : Finset G, (T.card : ℝ) ≤ 32 * r ∧
      3 * r < (W \ T).card ∧ 3 * r < (I \ T).card ∧ 3 * r < ((K ∪ J) \ T).card ∧
      ManyNeighbours adj r T W I ∧ ManyNeighbours adj r T I W
        ∧ ManyNeighbours adj r T (K ∪ J) (K ∪ J) := by
  intro adj
  obtain ⟨S, hs, mw, mi⟩ := hi.many_neighbours hd hw hi'
  have hS : (S.card : ℝ) ≤ 2 * d := by exact_mod_cast hs
  have hr : 0 ≤ r := le_trans (by positivity) hd
  have hT : ((S ∪ J).card : ℝ) ≤ 32 * r := by
    have h : ((S ∪ J).card : ℝ) ≤ S.card + (J.card :
      ℝ) := by exact_mod_cast card_union_le _ _
    linarith only [h, hS, hj, hd, hr]
  have many (Y) (hY : Disjoint Y J) (h : 8 * r < Y.card) :
      3 * r < (Y \ (S ∪ J)).card := by
    have sub : Y \ S ⊆ Y \ (S ∪ J) := by
      intro x hx
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hx, fun he => (mem_union.mp he).elim hn (disjoint_left.mp hY hx)⟩
    have h' : (Y.card : ℝ) ≤ (Y \ S).card + (S.card : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    exact lt_of_lt_of_le (by linarith only [h, hd, h', hr, hS]) (Nat.cast_le.mpr (card_le_card sub))
  have dq : Disjoint (W ∪ K) J := p.cross.mono_right subset_union_right
  have dk := dq.mono_left subset_union_right
  have mono {Y : Finset G} : Y \ (S ∪ J) ⊆ Y \ S :=
    sdiff_subset_sdiff Subset.rfl subset_union_left
  have eq : ((K ∪ J).card : ℝ) = K.card + (J.card : ℝ) := by
    rw [card_union_of_disjoint dk, Nat.cast_add]
  refine ⟨S ∪ J, hT, many W (dq.mono_left subset_union_left) hw, many I p.ij hi',
    (many K dk hk').trans_le (Nat.cast_le.mpr (card_le_card
      (sdiff_subset_sdiff subset_union_left Subset.rfl))),
    ⟨mw.1, fun x hx => mw.2 x (mono hx)⟩, ⟨mi.1, fun x hx => mi.2 x (mono hx)⟩,
    by linarith only [eq, hk', hr, Nat.cast_nonneg (α := ℝ) J.card], ?_⟩
  intro x hx
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  have h := hk x ((mem_union.mp hx).resolve_right fun e => hn (mem_union_right _ e))
  have n : (K ∪ J).card ≤ (nbhdIn (K ∪ J) adj x).card + (J.card + d) := by
    rw [← card_filter_add_card_filter_not (s := K ∪ J) (adj x)]
    exact Nat.add_le_add_left h _
  have n' : ((K ∪ J).card : ℝ) ≤ (nbhdIn (K ∪ J) adj x).card + (J.card + (d : ℝ)) := by
    exact_mod_cast n
  linarith only [n', eq, hk', hd, hr]

lemma RectParts.clique_projection {δ w k i j : ℝ}
    (p : RectParts X W K I J) (hx : X ⊆ U) (h : PivotCounts W K I J A.card U.card Δ)
    (hcov : A ⊆ ((W + X) ∪ (K + (K ∪ J))) + H)
    (hj : NearFull A H K J (24 * Δ + Δ + 1))
    (inner : NearFull A H (insert 0 K) K (J.card + (24 * Δ + Δ + 1)))
    (hE : H ⊆ F) (hb : 4 * ((24 * Δ + Δ + 1 : ℕ) : ℝ) ≤ r)
    (hs : 1000000 ≤ s) (ha : (A.card : ℝ) = s ^ 2)
    (hr : 8 * r ≤ δ * s) (hV : r * U.card ≤ δ * s ^ 2)
    (deg : NormalizedDegrees W K I J s w k i j) (hr' : r ≤ s / 1000000)
    (hJ : (J.card : ℝ) ≤ 8 * r) (long : 3.278 * s < (X.card : ℝ) + 0.59 * (K ∪ J).card) :
    Projectable A U W F s δ (16 * r) ∧
      3 * (W.card : ℝ) + 2 * (K ∪ J).card + 8 * r ≤ 3.281 * s := by
  have hs₀ : 0 < s := by linarith only [hs]
  have hk : ((K ∪ J).card : ℝ) ≤ K.card + (J.card :
    ℝ) := by exact_mod_cast card_union_le K J
  have xc : (X.card : ℝ) ≤ W.card + (K.card : ℝ) + (I.card + (J.card : ℝ)) := by
    rw [p.cover]
    exact_mod_cast (card_union_le (W ∪ K) (I ∪ J)).trans
      (Nat.add_le_add (card_union_le W K) (card_union_le I J))
  have hn : 3.27 ≤ w + i + 1.59 * k := by
    apply le_of_mul_le_mul_right _ hs₀
    linarith only [xc, hk, long, hr', hJ, deg.highW, deg.highK, deg.highI, hs]
  have hw_le : w ^ 2 + k ^ 2 + w * i ≤ 2 := by
    linarith only [deg.degree, mul_nonneg deg.nk deg.nj]
  have hw_le' : 2 * w * i + k ^ 2 ≤ 2 := by
    linarith only [deg.inner, mul_nonneg deg.nk deg.nj]
  obtain ⟨hw, hi, pay⟩ := clique_prices deg.nw deg.nk deg.ni hw_le hw_le' hn
  have hw' : (W.card : ℝ) ≤ 0.5 * s := by
    linarith only [deg.highW, mul_lt_mul_of_pos_right hw hs₀, hs]
  have hk₀ : k ≤ 1.42 := by
    linarith only [hw_le', mul_nonneg deg.nw deg.ni, sq_nonneg (k - 1.42)]
  have hcardW_le : (W.card : ℝ) + K.card + min (K.card : ℝ) J.card + 2 ≤ 2.03 * s := by
    linarith only [hw', deg.highK, mul_le_mul_of_nonneg_right hk₀ hs₀.le, hJ, hr',
      min_le_right (K.card : ℝ) (J.card : ℝ), hs]
  have hcast := Nat.cast_nonneg (α := ℝ) Δ
  have hr_one : 1 ≤ r := by push_cast at hb; linarith only [hb, hcast]
  have hcardΔ_le : 25 * (Δ : ℝ) * U.card ≤ δ * s ^ 2 := by
    have le : 25 * (Δ : ℝ) ≤ r := by push_cast at hb; linarith only [hb, hcast]
    exact (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans hV
  have hi' : 0.98 * s ≤ I.card := by
    linarith only [deg.lowI, mul_le_mul_of_nonneg_right hi hs₀.le, hs]
  refine ⟨p.projectable hx hcov hj hE (by linarith only [hb, hr_one]) hcardW_le
    (.inr ⟨hw', inner, (h.tangent hs₀ ha (by linarith only [hr,
      hr_one]) hcardΔ_le (.inr hi')).1⟩),
      ?_⟩
  linarith only [deg.highW, deg.highK, hk, hr', hJ, mul_le_mul_of_nonneg_right pay hs₀.le, hs]

/-- The clique price tests remain available after marking additional letters. -/
def CliqueBlock (A U E : Finset G) (s ζ : ℝ) (t n D : ℕ) : Prop :=
  ∀ L : Finset G, L.card ≤ n →
    let F := cost2Ball E L (testRadius s D)
    ∃ R : Finset G, 0 ∈ R ∧ (R.card : ℝ) ≤ ζ * s ∧ Apart U R F t ∧
      CliqueExcluded A U F R s ζ

/-- Under the clique hypotheses the tests give a lower bound on the weighted sum of the part
sizes. -/
theorem Tested.clique_control [Finite G] {proper : Bool} {D t b : ℕ} {M : Finset G}
    (tests : Tested A X W K I J U (cost2Ball E M b) E L s ε ζ (3000 * q * c) D)
    (hu : Uniform A 3 2) (ze : 0 ∈ E) (he : -E = E) (hs : 1000000 ≤ s)
    (hD : 363 ≤ D) (hc : 0 < c) (hd : 0 < q ^ 3)
    (hcd : U.card ≤ c * q ^ 3) (hq : U.card ^ 12 * (q ^ 3) ^ 7 < 4 ^ q)
    (hm : ((7 * (2 * (7 * (q ^ 3) ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ ζ * s)
    (bad : Obstruction A U E s ε ζ t (3000 * q * c) D)
    (block : CliqueBlock A U E s ζ t (3000 * q * c) D)
    (hML : M ⊆ L) (hL : L.card ≤ 1200 * q * c) (hb : 1 ≤ b) (hb' : b ≤ (Nat.floor s) ^ 362)
    (hx : X ⊆ U) (p : RectParts X W K I J)
    (hΔ : 1 ≤ Δ) (hδ : 4 * ((24 * Δ + Δ + 1 : ℕ) : ℝ) ≤ ζ * s)
    (hw : 8 * (ζ * s) < W.card) (hk : 8 * (ζ * s) < K.card)
    (hi' : 8 * (ζ * s) < I.card) (hj' : (J.card : ℝ) ≤ 8 * (ζ * s))
    (data : let H := cost2Ball E M b
            let d := 24 * Δ + Δ + 1
            A ⊆ ((W + X) ∪ (K + (K ∪ J))) + H ∧ NearFull A H W I d ∧
              NearFull A H K J d ∧
            PivotSource A U E H X W K I J Δ c q m proper) :
    3.278 * s < (X.card : ℝ) + 0.59 * (K ∪ J).card ∧
    (Projectable A U W (cost2Ball E L (testRadius s D)) s
      (min (ε / 40) (1 / 10000)) (16 * (ζ * s)) →
      3.281 * s < 3 * (W.card : ℝ) + 2 * (K ∪ J).card + 8 * (ζ * s)) := by
  let H := cost2Ball E M b
  let F := cost2Ball E L (testRadius s D)
  have hl : L.card ≤ 3000 * q * c := by linarith only [hL, Nat.zero_le (q * c)]
  have hrad : 500 * b + 500 ≤ testRadius s D :=
    (Nat.le_add_right _ _).trans (doubled_radius hD hs hb hb')
  have hHF : H ⊆ F := cost_increase ze hML (by omega)
  have hz : 0 ∈ H := zero_mem_cost2Ball ze M b
  have hn : -H = H := neg_cost2Ball (fun x h => by rw [← he]; exact neg_mem_neg h) b
  obtain ⟨l, hl', hdom, hsmall⟩ := (bad L hl).1 H hz hHF
  obtain ⟨hcov, hi, _, src⟩ := data
  obtain ⟨T, ht, wt, it, kt, many⟩ := p.clique_many hi (src.clique_near hΔ) hδ hw hi' hk hj'
  have hcu := card_le_card hx
  have hq' := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcu 12)) hq
  have cover : X = W ∪ (K ∪ J) ∪ I := by rw [p.cover]; ac_rfl
  have dw : Disjoint W (K ∪ J) :=
    disjoint_union_right.mpr ⟨p.wk, p.cross.mono subset_union_left subset_union_right⟩
  have di : Disjoint (W ∪ (K ∪ J)) I := by
    rw [← union_assoc]
    exact disjoint_union_left.mpr ⟨p.cross.mono_right subset_union_left, p.ij.symm⟩
  have cover' : A ⊆ ((W + X) ∪ ((K ∪ J) + (K ∪ J))) + H :=
    hcov.trans (add_subset_add (union_subset_union Subset.rfl
      (add_subset_add subset_union_left Subset.rfl)) Subset.rfl)
  obtain ⟨P, hp, rules⟩ := clique_rules hu hz hn cover p.zero dw di cover' hl' hdom hsmall
    hc hd (hcu.trans hcd) hq' hm wt it kt many
  have hcap : (L ∪ P).card ≤ 3000 * q * c := by
    linarith only [card_union_le L P, hp, hL, Nat.zero_le (q * c)]
  let F' := cost2Ball E (L ∪ P) (testRadius s D)
  have hf : F ⊆ F' := cost_increase ze subset_union_left le_rfl
  obtain ⟨R, zr, hR, ap, no⟩ := block (L ∪ P) hcap
  have h' : H ⊆ cost2Ball E L b := cost_increase ze hML le_rfl
  have mv := rules R F' t (zero_mem_cost2Ball ze _ _) zr hR (cost_nested ze h' hrad)
    (ap.restrict hx Subset.rfl)
  have u : W ∪ (K ∪ J) ⊆ X := by rw [cover]; exact subset_union_left
  have v := subset_union_right.trans u
  obtain ⟨raw, exp⟩ := no X hx T ht W (K ∪ J) mv
    (cover'.trans (add_subset_add (union_subset
      (add_subset_add (subset_union_left.trans u) Subset.rfl)
      (add_subset_add v v)) (hHF.trans hf)))
  refine ⟨raw, fun pr => ?_⟩
  obtain ⟨H', zh, small, _, few⟩ := tests.tests
  let B := I \ ((2 : ℕ) • W + (W ∪ (K ∪ J)) + H')
  have hB : B ⊆ I := sdiff_subset
  have sub : H' ⊆ F' := fun a ha => hf (small (by simpa using add_mem_add ha zh))
  refine (exp B (by rw [cover]; exact union_subset_union Subset.rfl hB) dw
    (di.mono_right hB) ?_).trans_le (by linarith only [few pr])
  rw [cover]
  apply union_subset (subset_union_left.trans subset_union_left)
  intro a ha
  by_cases e : a ∈ (2 : ℕ) • W + (W ∪ (K ∪ J)) + H'
  · exact mem_union_right _ (add_subset_add_left sub e)
  exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨ha, e⟩))

/-- The stated covering and incidence conditions on a rectangle and a clique contradict the
tests. -/
theorem Tested.exclude_clique [Finite G] {D t b : ℕ} {M : Finset G}
    (tests : Tested A X W K I J U (cost2Ball E M b) E L s ε ζ (3000 * q * c) D)
    (hu : Uniform A 3 2) (ze : 0 ∈ E) (he : -E = E) (hs : 1000000 ≤ s)
    (ha : (A.card : ℝ) = s ^ 2) (hD : 363 ≤ D) (hc : 0 < c) (hd : 0 < q ^ 3)
    (hcd : U.card ≤ c * q ^ 3) (hq : U.card ^ 12 * (q ^ 3) ^ 7 < 4 ^ q)
    (hm : ((7 * (2 * (7 * (q ^ 3) ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ ζ * s)
    (bad : Obstruction A U E s ε ζ t (3000 * q * c) D)
    (block : CliqueBlock A U E s ζ t (3000 * q * c) D)
    (hML : M ⊆ L) (hL : L.card ≤ 1200 * q * c) (hb : 1 ≤ b) (hb' : b ≤ (Nat.floor s) ^ 362)
    (hx : X ⊆ U) (p : RectParts X W K I J) (h : PivotCounts W K I J A.card U.card Δ)
    (hΔ : 1 ≤ Δ) (hδ : 4 * ((24 * Δ + Δ + 1 : ℕ) : ℝ) ≤ ζ * s)
    (hζ : ζ * s ≤ s / 1000000) (hU : ζ * U.card ≤ s / 1000000)
    (hr : 8 * ζ ≤ min (ε / 40) (1 / 10000))
    (hwide : ζ * U.card ≤ min (ε / 40) (1 / 10000) * s)
    (hw : 8 * (ζ * s) < W.card) (hk : 8 * (ζ * s) < K.card)
    (hi' : 8 * (ζ * s) < I.card) (hj' : (J.card : ℝ) ≤ 8 * (ζ * s))
    (data : let H := cost2Ball E M b
            let d := 24 * Δ + Δ + 1
            A ⊆ ((W + X) ∪ (K + (K ∪ J))) + H ∧ NearFull A H W I d ∧
              NearFull A H K J d ∧
            NearFull A H (insert 0 K) K (J.card + d) ∧ PivotSource A U E H X W K I J Δ c q m) :
    False := by
  let H := cost2Ball E M b
  let F := cost2Ball E L (testRadius s D)
  have hs₀ : 0 < s := by linarith
  have hl : L.card ≤ 3000 * q * c := by linarith only [hL, Nat.zero_le (q * c)]
  have hrad : 500 * b + 500 ≤ testRadius s D :=
    (Nat.le_add_right _ _).trans (doubled_radius hD hs hb hb')
  have hHF : H ⊆ F := cost_increase ze hML (by omega)
  obtain ⟨hcov, hi, hj, inner, src⟩ := data
  obtain ⟨raw, exp⟩ := tests.clique_control (m := m) (proper := true) hu ze he hs hD hc hd
    hcd hq hm bad block hML hL hb hb' hx p hΔ hδ hw hk hi' hj' ⟨hcov, hi, hj, src⟩
  obtain ⟨w, k, i, j, deg⟩ := h.normalized hs₀ ha hδ hU
  obtain ⟨pr, pay⟩ := p.clique_projection hx h hcov hj inner hHF hδ hs ha
    (show 8 * (ζ * s) ≤ min (ε / 40) (1 / 10000) * s by
      linarith only [mul_le_mul_of_nonneg_right hr hs₀.le])
    (by linarith only [mul_le_mul_of_nonneg_right hwide hs₀.le]) deg hζ hj' raw
  exact (exp pr).not_ge pay

end Frame

end TripleSums
