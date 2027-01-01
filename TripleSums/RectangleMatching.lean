/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Paths

/-!
We cancel the common letters in the four binary tests and derive the residual rules for loops.
(Section 9 of the paper.)
-/

@[expose] public section

namespace TripleSums
open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ## Matching the four varying letters -/

attribute [local irreducible] Cost2 cost2Ball

section Matching

variable [Finite G]

/-- The output slots removed when cancelling one input letter. -/
def Discard (F : Finset G) (y : G) (t : Multiset G) : Prop :=
  t = {y} ∨ 2 ≤ t.card ∧ y - t.sum ∈ F

private def Isolated (V F : Finset G) (y : G) : Prop :=
  ∀ z ∈ V, y - z ∈ F → y = z

private def threshold (d : ℕ) : ℕ := 7 * (2 * (7 * d ^ 7) + 1) ^ 6

/-- One pass selects a letter before the output multiset is known. -/
private def MatchPass (E V P Q : Finset G) (r r' d : ℕ) : Prop :=
  P ⊆ Q ∧ ∀ F : Finset G, cost2Ball E Q 500 ⊆ F →
    ∀ h ∈ 6 • V, ∀ Z ⊆ V, threshold d < Z.card →
    (∀ y ∈ Z, Isolated V F y) →
    ∃ y ∈ Z, ∀ s : Multiset G, s.card ≤ 6 → (∀ a ∈ s, a ∈ V) →
      Cost2 E P r (h + y - s.sum) →
      ∃ w t : Multiset G, s = w + t ∧ Discard F y t ∧ Cost2 E Q r' (h - w.sum)

variable {E V : Finset G} {c d q : ℕ}

omit [Finite G] in
private lemma prepare_pass (hE_mem : 0 ∈ E) (hs : ∀ x ∈ E, -x ∈ E) (z : 0 ∈ V)
    (P : Finset G) (hc : 0 < c) (hd : 0 < d) (hv : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q) (r : ℕ) (hr : r ≤ 97) :
    ∃ Q, Q.card ≤ P.card + 14 * q * c ∧ MatchPass E V P Q r (2 * r + 6 + 1) d := by
  classical
  have hpow : (6 • V - 6 • V).card * d ^ (6 + 1) < 4 ^ q := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) hq
    exact card_sub_le.trans ((Nat.mul_le_mul card_nsmul_le card_nsmul_le).trans
      (by rw [← pow_add]))
  obtain ⟨D, hD, test⟩ := matching 6 V (6 • V) E P (r := r) hE_mem hs z hv hc hd hpow
  refine ⟨P ∪ D, (card_union_le _ _).trans (Nat.add_le_add_left (hD.trans ?_) _),
    subset_union_left, ?_⟩
  · exact le_of_eq (by ring)
  intro F hF h hh Z hZ hsize hsep
  let R := 2 * r + 6 + 1
  have hR : 2 * R ≤ 500 := by unfold R; omega
  choose X sizeX useX using fun n : Fin 7 => test h hh n.val (by omega)
  let B := univ.biUnion X
  have hB : B.card ≤ threshold d := by
    refine (card_biUnion_le_card_mul _ _ ((2 * (7 * d ^ 7) + 1) ^ 6) ?_).trans ?_
    · exact fun n _ => (sizeX n).trans (Nat.pow_le_pow_right (by omega) (by omega))
    · simp [threshold]
  have hclose (x) (hx : Cost2 E (P ∪ D) (2 * R) x) : x ∈ F :=
    hF (mem_cost2Ball_iff.mpr (Cost2.up hE_mem hx Subset.rfl hR))
  let Bad := Z.filter (fun y => ∃ a ∈ B, Cost2 E (P ∪ D) R (y - a))
  have hbad : Bad.card ≤ B.card :=
    twoPool_card_near_exceptional_le hs (fun a ha b hb hab =>
      hsep a ha b (hZ hb) (hclose _ hab))
  obtain ⟨y, hy, hgood⟩ := not_subset.mp
    (fun e : Z ⊆ Bad => (not_lt.mpr (card_le_card e)) ((hbad.trans hB).trans_lt hsize))
  refine ⟨y, hy, ?_⟩
  intro s hn hv' he
  let n : Fin 7 := ⟨s.card, by omega⟩
  rcases useX n y (hZ hy) s rfl hv' he with ⟨a, ha, hya⟩ | ⟨a, ha,
    hya⟩ | ⟨w, hw, hlen, herr⟩
  · exact (hgood (mem_filter.mpr ⟨hy, a, mem_biUnion.mpr ⟨n, mem_univ _, ha⟩, hya⟩)).elim
  · have hmatch := hsep y hy a (hv' a ha)
      (hF (mem_cost2Ball_iff.mpr (Cost2.up hE_mem hya Subset.rfl (by unfold R at hR; omega))))
    subst a
    obtain ⟨w, e⟩ := Multiset.le_iff_exists_add.mp (Multiset.singleton_le.mpr ha)
    refine ⟨w, {y}, e.trans (add_comm _ _), Or.inl rfl, ?_⟩
    rw [e, Multiset.sum_add, Multiset.sum_singleton,
      show h + y - (y + w.sum) = h - w.sum by abel] at he
    exact Cost2.up hE_mem he subset_union_left
  · obtain ⟨t, e⟩ := Multiset.le_iff_exists_add.mp hw
    refine ⟨w, t, e, Or.inr ⟨?_, ?_⟩, herr⟩
    · change w.card + 2 ≤ s.card at hlen
      rw [e, Multiset.card_add] at hlen
      omega
    have hdif := Cost2.minus hs (Cost2.up hE_mem he (subset_union_left (s₂ := D)) le_rfl) herr
    rw [e, Multiset.sum_add, show h + y - (w.sum + t.sum) - (h - w.sum) = y - t.sum by abel] at hdif
    exact hF (mem_cost2Ball_iff.mpr (Cost2.up hE_mem hdif Subset.rfl (by omega)))

private abbrev Occupied (A E : Finset G) (x y : G) : Prop :=
  (A ∩ ({x + y} + E)).Nonempty

private def Test (A E : Finset G) (d : ℕ) (x : G) (D B T : Finset G) : Prop :=
  threshold d < (nbhdIn D (Occupied A E) x).card ∧
  threshold d < (B.filter fun b => threshold d < (nbhdIn T (Occupied A E) b).card).card

/-- Keep both the slots and their pairing, so that each residual letter can be traced to an
occupied output. -/
private def Pairing (L : G → G → Prop) (s z : Multiset G) : Prop :=
  ∃ a b c e f g : G, L a b ∧ L c e ∧ L f g ∧
    s = {a, b, c, e, f, g} ∧ z = {a + b, c + e, f + g}

private def Exits (A E V : Finset G) (L : G → G → Prop) : Prop :=
  ∀ x y z b t, Occupied A E x y → Occupied A E x z → Occupied A E b t →
    ∃ s u : Multiset G, Pairing L s u ∧ u ≠ {x + y, x + z, b + t} ∧
      (∀ a ∈ s, a ∈ V) ∧ Cost2 E ∅ 6 (x + x + b + t + z + y - s.sum)

variable {A : Finset G} {L : G → G → Prop}

private def FourPasses (E V P : Finset G) (d : ℕ) : Prop :=
  ∃ P₁ P₂ P₃, MatchPass E V ∅ P₁ 6 19 d ∧ MatchPass E V P₁ P₂ 19 45 d ∧
    MatchPass E V P₂ P₃ 45 97 d ∧ MatchPass E V P₃ P 97 201 d

omit [Finite G] in
private lemma project_exit_of_no_box (hu : Uniform A 3 2) (hs : ∀ x ∈ E, -x ∈ E)
    (hcov : ∀ x ∈ A, ∃ a b, L a b ∧ x ∈ {a + b} + E)
    (hv : ∀ a b, L a b → a ∈ V ∧ b ∈ V)
    (hbox : ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G), (∀ i, (U i).Nonempty) →
      (∀ i, U i ⊆ {x i} + E) → ClosedBox U → False) : Exits A E V L := by
  classical
  let R := (V + V).filter fun z => ∃ a b, L a b ∧ z = a + b
  have hE : cost2Ball E ∅ 1 = E := by
    rw [cost2Ball, signedBall, one_nsmul, one_nsmul]
    rw [neg_empty, union_empty]
    exact add_zero E
  have hR : A ⊆ R + cost2Ball E ∅ 1 := by
    rw [hE]
    intro x hx
    obtain ⟨a, b, hab, h⟩ := hcov x hx
    have hm : a + b ∈ R := mem_filter.mpr
      ⟨add_mem_add (hv _ _ hab).1 (hv _ _ hab).2, a, b, hab, rfl⟩
    exact add_subset_add_right (singleton_subset_iff.mpr hm) h
  have hn (U : Fin 3 → Finset G) (c : Fin 3 → G) (hne : ∀ i, (U i).Nonempty)
      (hsub : ∀ i, U i ⊆ {c i} + cost2Ball E ∅ 1) (h : ClosedBox U) : False := by
    rw [hE] at hsub
    exact hbox U c hne hsub h
  intro x y z b t hfst hsnd hother
  unfold Occupied at hfst hsnd hother
  rw [← hE] at hfst hsnd hother
  obtain ⟨u, v, w, hu', hv', hw', hne, he⟩ :=
    proj_constant_radius_twoPool hs hu hR hn hfst hsnd hother
  obtain ⟨a₁, a₂, ha, rfl⟩ := (mem_filter.mp hu').2
  obtain ⟨b₁, b₂, hb, rfl⟩ := (mem_filter.mp hv').2
  obtain ⟨c₁, c₂, hc, rfl⟩ := (mem_filter.mp hw').2
  refine ⟨_, _, ⟨a₁, a₂, b₁, b₂, c₁, c₂, ha, hb, hc, rfl, rfl⟩, hne, ?_, ?_⟩
  · have := hv _ _ ha
    have := hv _ _ hb
    have := hv _ _ hc
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    grind
  · rw [mul_one] at he
    convert he using 1
    simp [Multiset.insert_eq_cons]
    abel

private lemma project_exit (hu : Uniform A 3 2) (hs : ∀ x ∈ E, -x ∈ E)
    (hcov : ∀ x ∈ A, ∃ a b, L a b ∧ x ∈ {a + b} + E)
    (hv : ∀ a b, L a b → a ∈ V ∧ b ∈ V)
    {l : ℕ} (hl : 0 < l) (hdom : 2 ^ l * (l • E).card ^ 2 < 3 ^ l)
    (hsmall : ((3 * l) • E).card < (Nat.card G).minFac) : Exits A E V L := by
  refine project_exit_of_no_box hu hs hcov hv ?_
  intro U c hne hsub h
  exact hsmall.not_ge
    (closedBox_minFac_le (by decide : 2 ≤ 3) E U c hne hsub h hl hdom)

omit [Finite G] in
private lemma four_passes (hE_mem : 0 ∈ E) (hs : ∀ x ∈ E, -x ∈ E) (z : 0 ∈ V)
    (hc : 0 < c) (hd : 0 < d) (hv : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q) :
    ∃ P, P.card ≤ 56 * q * c ∧ FourPasses E V P d := by
  have step := fun P => prepare_pass hE_mem hs z P hc hd hv hq
  obtain ⟨P₁, hfst, e₁⟩ := step ∅ 6 (by decide)
  obtain ⟨P₂, hsnd, e₂⟩ := step P₁ 19 (by decide)
  obtain ⟨P₃, hother, e₃⟩ := step P₂ 45 (by decide)
  obtain ⟨P, h, e⟩ := step P₃ 97 (by decide)
  refine ⟨P, ?_, P₁, P₂, P₃, e₁, e₂, e₃, e⟩
  rw [card_empty] at hfst
  linarith

private def Residue (V F : Finset G) (L : G → G → Prop) (x y z b t : G) : Prop :=
  ∃ (s u R Y Z B T : Multiset G), Pairing L s u ∧ u ≠ {x + y, x + z, b + t} ∧
    (∀ a ∈ s, a ∈ V) ∧ s = R + B + T + Z + Y ∧
    Discard F y Y ∧ Discard F z Z ∧ Discard F b B ∧ Discard F t T ∧ x + x - R.sum ∈ F

variable {P : Finset G}

omit [Finite G] in
private lemma four_cancellations (hE_mem : 0 ∈ E) (zV : 0 ∈ V) (hex : Exits A E V L)
    (hp : FourPasses E V P d) {x : G} (hx : x ∈ V) {D B T S : Finset G}
    (hS : S ⊆ V) (hD : D ⊆ S) (hB : B ⊆ S) (hT : T ⊆ S)
    (hsep : ∀ y ∈ S, Isolated V (cost2Ball E P 500) y)
    (htest : Test A E d x D B T) :
    ∃ y ∈ D, ∃ z ∈ D, ∃ b ∈ B, ∃ t ∈ T,
      Residue V (cost2Ball E P 500) L x y z b t := by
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
  obtain ⟨b, hb, eb⟩ := hlast.2 F Subset.rfl _ (shift hx₂ (by decide)) U (hU.trans hS)
    htest.2 (iso hU)
  have hxb := step hx₂ (hS (hU hb))
  have hM : nbhdIn T (Occupied A E) b ⊆ S := (filter_subset _ _).trans hT
  obtain ⟨t, ht, et⟩ := hother.2 F (mono hlast.1) _ (shift hxb (by decide))
    _ (hM.trans hS) (mem_filter.mp hb).2 (iso hM)
  have hxbt := step hxb (hS (hM ht))
  have h₂P := hother.1.trans hlast.1
  obtain ⟨z, hz, ez⟩ := hsnd.2 F (mono h₂P) _ (shift hxbt (by decide)) N
    (hN.trans hS) htest.1 (iso hN)
  obtain ⟨y, hy, ey⟩ := hfst.2 F (mono (hsnd.1.trans h₂P)) _
    (shift (step hxbt (hS (hN hz))) (by decide)) N (hN.trans hS) htest.1 (iso hN)
  obtain ⟨s, u, he, hne, hsv, herr⟩ :=
    hex x y z b t (mem_filter.mp hy).2 (mem_filter.mp hz).2 (mem_filter.mp ht).2
  have hlen : s.card ≤ 6 := by
    obtain ⟨a, a', c, c', f, f', _, _, _, e, _⟩ := he
    simp [e, Multiset.insert_eq_cons]
  obtain ⟨s₁, Y, e₁, dy, hAfterY⟩ := ey s hlen hsv herr
  rw [e₁, Multiset.card_add] at hlen
  rw [e₁] at hsv
  have hv₁ := fun a (ha : a ∈ s₁) => hsv a (Multiset.mem_add.mpr (.inl ha))
  obtain ⟨s₂, Z, e₂, dz, hAfterZ⟩ := ez s₁ (by omega) hv₁ hAfterY
  rw [e₂, Multiset.card_add] at hlen
  rw [e₂] at hv₁
  have hv₂ := fun a (ha : a ∈ s₂) => hv₁ a (Multiset.mem_add.mpr (.inl ha))
  obtain ⟨s₃, T', e₃, dt, hAfterT⟩ := et s₂ (by omega) hv₂ hAfterZ
  rw [e₃, Multiset.card_add] at hlen
  rw [e₃] at hv₂
  obtain ⟨R, B', e₄, db, hAfterB⟩ := eb s₃ (by omega)
    (fun a ha => hv₂ a (Multiset.mem_add.mpr (.inl ha))) hAfterT
  exact ⟨y, (mem_filter.mp hy).1, z, (mem_filter.mp hz).1, b, (mem_filter.mp hb).1, t,
    (mem_filter.mp ht).1, s, u, R, Y, Z, B', T', he, hne, e₁.symm ▸ hsv,
    by rw [e₁, e₂, e₃, e₄], dy, dz, db, dt,
    mem_cost2Ball_iff.mpr (Cost2.up hE_mem hAfterB Subset.rfl (by decide))⟩

end Matching

/-! ## Counting output slots -/

section Slots

variable {V F W K I J A E : Finset G} {x y z b t : G} {s u : Multiset G}

private structure Parts (V W K I J : Finset G) : Prop where
  parts : V = (W ∪ K) ∪ (I ∪ J)
  zero : 0 ∈ W
  wk : Disjoint W K
  ij : Disjoint I J
  xy : Disjoint (W ∪ K) (I ∪ J)

private def TestEdge (V W K J A E : Finset G) (a c : G) : Prop :=
  ((a ∈ W ∧ c ∈ V) ∨ (a ∈ K ∧ c ∈ K ∪ J)) ∧ Occupied A E a c

private def partWeight (W K I : Finset G) (m n : ℕ) (a : G) :=
  if a ∈ W then m else if a ∈ K then n else if a ∈ I then 0 else m - n

private def value {M : Type*} [AddCommMonoid M] (p : G → M) (s : Multiset G) :=
  (s.map p).sum

omit [AddCommGroup G] [DecidableEq G] in
private lemma value_add {M : Type*} [AddCommMonoid M] (p : G → M) (s u : Multiset G) :
    value p (s + u) = value p s + value p u := by simp [value]

omit [AddCommGroup G] [DecidableEq G] in
private lemma value_one {M : Type*} [AddCommMonoid M] (p : G → M) (x : G) :
    value p {x} = p x := by simp [value]

private lemma Parts.weights (h : Parts V W K I J) (m n : ℕ) :
    let p := partWeight W K I m n
    (∀ a ∈ W, p a = m) ∧ (∀ a ∈ K, p a = n) ∧
    (∀ a ∈ I, p a = 0) ∧ (∀ a ∈ J, p a = m - n) := by
  have wk := disjoint_left.mp h.wk
  have ij := disjoint_left.mp h.ij
  have xy := disjoint_left.mp h.xy
  simp only [mem_union] at xy
  dsimp [partWeight]
  grind

private lemma Parts.output (h : Parts V W K I J)
    (he : Pairing (TestEdge V W K J A E) s u) (m n : ℕ) (hn : m ≤ n + n) :
    3 * m ≤ value (partWeight W K I m n) s := by
  obtain ⟨hw, hk, _, hj⟩ := h.weights m n
  have pair (a c) (ha : TestEdge V W K J A E a c) :
      m ≤ partWeight W K I m n a + partWeight W K I m n c := by
    rcases ha.1 with ⟨ha, _⟩ | ⟨ha, hc⟩
    · rw [hw _ ha]; omega
    rw [hk _ ha]
    rcases mem_union.mp hc with h' | h'
    · rw [hk _ h']; exact hn
    rw [hj _ h']; omega
  obtain ⟨a, a', c, c', f, f', ha, hc, hf, rfl, _⟩ := he
  simp [value, Multiset.insert_eq_cons]
  linarith only [pair _ _ ha, pair _ _ hc, pair _ _ hf]

private lemma Parts.rigid (h : Parts V W K I J)
    (he : Pairing (TestEdge V W K J A E) s u) (hs : value (partWeight W K I 4 3) s = 12)
    (p : G → Multiset G)
    (hw : ∀ a ∈ W, a ∈ s → ∀ c ∈ I, c ∈ s → p a + p c = {a + c})
    (hk : ∀ a ∈ K, a ∈ s → ∀ c ∈ J, c ∈ s → p a + p c = {a + c}) :
    value p s = u := by
  let w := partWeight W K I 4 3
  have pair (a c) (ha : TestEdge V W K J A E a c) :
      4 ≤ w a + w c ∧ (w a + w c = 4 → (a ∈ W ∧ c ∈ I) ∨ (a ∈ K ∧ c ∈ J)) := by
    obtain ⟨hW, hK, hI, hJ⟩ := h.weights 4 3
    rcases ha.1 with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · rw [h.parts, mem_union, mem_union, mem_union] at hc
      unfold w
      rcases hc with (e | e) | (e | e) <;> grind
    unfold w
    rcases mem_union.mp hc with e | e <;> grind
  have tight (a c) (ha : TestEdge V W K J A E a c) (heq : w a + w c = 4)
      (hs_mem : a ∈ s) (hs_mem' : c ∈ s) : p a + p c = {a + c} := by
    rcases (pair a c ha).2 heq with h' | h'
    · exact hw a h'.1 hs_mem c h'.2 hs_mem'
    exact hk a h'.1 hs_mem c h'.2 hs_mem'
  obtain ⟨a, a', c, c', f, f', ha, hc, hf, rfl, rfl⟩ := he
  change value w _ = _ at hs
  simp [value, Multiset.insert_eq_cons] at hs
  have ha' := (pair _ _ ha).1
  have hc' := (pair _ _ hc).1
  have hf' := (pair _ _ hf).1
  have ea := tight _ _ ha (by omega) (by simp) (by simp)
  have ec := tight _ _ hc (by omega) (by simp) (by simp)
  have ef := tight _ _ hf (by omega) (by simp) (by simp)
  simp only [value, Multiset.insert_eq_cons, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_add, Multiset.sum_add, ← Multiset.singleton_add]
  rw [← add_assoc, ea, ← add_assoc (p c), ec, ef]

omit [DecidableEq G] in
private lemma forced_pair {w : G → ℕ} {a c : G}
    (ha : a = x ∨ a = b ∨ a = t ∨ a = z ∨ a = y)
    (hc : c = x ∨ c = b ∨ c = t ∨ c = z ∨ c = y)
    (h : (w a = 4 ∧ w c = 0) ∨ (w a = 3 ∧ w c = 1))
    (hx : w x + w y = 4) (hz : w z = w y) (ht : w b + w t = 4)
    (hb : (w b = 3 ∧ (w x = 0 ∨ w x = 4)) ∨ (w b = 4 ∧ (w x = 1 ∨ w x = 3))) :
    let p (v : G) : Multiset G :=
      if w v = w y then {x + v} else if w v = w b then {v + t} else 0
    p a + p c = {a + c} := by
  have cases : (a = x ∧ w c = w y) ∨ (c = x ∧ w a = w y) ∨ (a = b ∧ c = t) := by
    rcases ha with ha | ha | ha | ha | ha <;> grind
  have hxy : w x ≠ w y := by omega
  have hxb : w x ≠ w b := by omega
  have hby : w b ≠ w y := by omega
  have hty : w t ≠ w y := by omega
  have htb : w t ≠ w b := by omega
  rcases cases with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, rfl⟩
  · simp [hxy, hxb, h']
  · simp [hxy, hxb, h', add_comm]
  · simp [hby, hty, htb]

private lemma Parts.forced (h : Parts V W K I J)
    (he : Pairing (TestEdge V W K J A E) s u)
    (hs : s = ({x} : Multiset G) + {x} + {b} + {t} + {z} + {y})
    (hx : let w := partWeight W K I 4 3
          w x + w y = 4 ∧ w z = w y ∧ w b + w t = 4 ∧
          ((w b = 3 ∧ (w x = 0 ∨ w x = 4)) ∨ (w b = 4 ∧ (w x = 1 ∨ w x = 3)))) :
    u = {x + y, x + z, b + t} := by
  let w := partWeight W K I 4 3
  obtain ⟨hxy, hz, ht, hb⟩ := hx
  let p (v : G) : Multiset G :=
    if w v = w y then {x + v} else if w v = w b then {v + t} else 0
  have mem (a : G) (ha : a ∈ s) : a = x ∨ a = b ∨ a = t ∨ a = z ∨ a = y := by
    simp only [hs, Multiset.mem_add, Multiset.mem_singleton] at ha
    tauto
  have total : value w s = 12 := by
    simp only [hs, value_add, value_one, w]
    omega
  obtain ⟨hW, hK, hI, hJ⟩ := h.weights 4 3
  rw [← h.rigid he total p
    (fun a ha ha' c hc hc' => forced_pair (mem _ ha') (mem _ hc')
      (Or.inl ⟨hW a ha, hI c hc⟩) hxy hz ht hb)
    (fun a ha ha' c hc hc' => forced_pair (mem _ ha') (mem _ hc')
      (Or.inr ⟨hK a ha, hJ c hc⟩) hxy hz ht hb)]
  have hw_ne : w x ≠ w y := by unfold w; omega
  have hw_ne' : w x ≠ w b := by unfold w; omega
  have hw_ne'' : w b ≠ w y := by unfold w; omega
  have hw_neBound : w t ≠ w y := by unfold w; omega
  have hw_neUpper : w t ≠ w b := by unfold w; omega
  have hw_eq : w z = w y := hz
  simp only [hs, value_add, value_one, p, ite_eq_right hw_ne, ite_eq_right hw_ne',
    ite_eq_right hw_ne'',
    ite_eq_right hw_neBound, ite_eq_right hw_neUpper, ite_eq_left hw_eq, ite_true,
      zero_add, add_zero,
    Multiset.insert_eq_cons, ← Multiset.singleton_add]
  ac_rfl

omit [DecidableEq G] in
private lemma Discard.pos {Y : Multiset G} (h : Discard F y Y) : 1 ≤ Y.card := by
  rcases h with rfl | h
  · simp
  exact le_trans (by decide) h.1

omit [DecidableEq G] in
private lemma Discard.one {Y : Multiset G} (h : Discard F y Y) (hc : Y.card ≤ 1) :
    Y = {y} := by
  exact h.resolve_right (fun h' => by omega)

omit [AddCommGroup G] in
private lemma core_count (W K I : Finset G) (s : Multiset G) :
    value (partWeight W K I 1 1) s ≤ s.card := by
  have bound (v : G) : partWeight W K I 1 1 v ≤ 1 := by unfold partWeight; split_ifs <;> decide
  have hh := Multiset.sum_le_card_nsmul (s.map (partWeight W K I 1 1)) 1
    (by simp only [Multiset.mem_map]; rintro _ ⟨v, _, rfl⟩; exact bound v)
  simpa [value] using hh

private lemma Parts.wing_discount (h : Parts V W K I J) {Y : Multiset G}
    (hy : y ∈ I ∪ J) (hd : Discard F y Y) (hlen : Y.card ≤ 2)
    (hmiss : y ∉ (W ∪ K) + (W ∪ K) + F) :
    value (partWeight W K I 1 1) Y < Y.card := by
  rcases hd with rfl | ⟨hc, hy'⟩
  · obtain ⟨_, _, hi, hj⟩ := h.weights 1 1
    rw [value_one, Multiset.card_singleton]
    rcases mem_union.mp hy with e | e
    · rw [hi y e]; decide
    rw [hj y e]; decide
  obtain ⟨a, c, rfl⟩ := Multiset.card_eq_two.mp (le_antisymm hlen hc)
  have hnc : ¬(a ∈ W ∪ K ∧ c ∈ W ∪ K) := by
    rintro ⟨ha, hb⟩
    rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hy'
    exact hmiss (mem_add.mpr ⟨_, add_mem_add ha hb, _, hy', add_sub_cancel _ _⟩)
  simp only [mem_union] at hnc
  simp only [value, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton,
    Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
      partWeight]
  split_ifs <;> first | decide | tauto

private lemma Parts.singleton_loss (h : Parts V W K I J)
    (he : Pairing (TestEdge V W K J A E) s u)
    {a : G} {Y Z B T : Multiset G} (hs : s = {a} + B + T + Z + Y)
    (dy : Discard F y Y) (dz : Discard F z Z) (db : Discard F b B) (dt : Discard F t T)
    (hy : y ∈ I ∪ J) (hz : z ∈ I ∪ J) (ht : t ∈ I ∪ J) (ha : a ∈ I ∪ J) :
    let U := (W ∪ K) + (W ∪ K) + F
    y ∈ U ∨ z ∈ U ∨ t ∈ U := by
  have n : s.card = 6 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, e, _⟩ := he
    simp [e, Multiset.insert_eq_cons]
  have l := h.output he 1 1 (by decide)
  rw [hs] at n l
  simp only [Multiset.card_add, Multiset.card_singleton] at n
  simp only [value_add, value_one] at l
  have w : partWeight W K I 1 1 a = 0 := by
    rcases mem_union.mp ha with h' | h'
    · exact (h.weights 1 1).2.2.1 a h'
    exact (h.weights 1 1).2.2.2 a h'
  have := db.pos
  have := dt.pos
  have := dz.pos
  have := dy.pos
  dsimp only
  by_contra! hn
  have ly := h.wing_discount hy dy (by omega) hn.1
  have lz := h.wing_discount hz dz (by omega) hn.2.1
  have lt := h.wing_discount ht dt (by omega) hn.2.2
  have lb := core_count W K I B
  omega

private lemma Parts.slot_rule (h : Parts V W K I J) (hne : x ≠ 0)
    (hr : Residue V F (TestEdge V W K J A E) x y z b t)
    (hx : let w := partWeight W K I 4 3
          w x + w y = 4 ∧ w z = w y ∧ w b + w t = 4 ∧
          ((w b = 3 ∧ (w x = 0 ∨ w x = 4)) ∨ (w b = 4 ∧ (w x = 1 ∨ w x = 3)))) :
    ∃ a ∈ V, ∃ c ∈ V, (x + x - (a + c) ∈ F ∧ (a ≠ x ∨ c ≠ x)) ∧
      ((∀ m n : ℕ, m ≤ n + n → let p := partWeight W K I m n
        3 * m ≤ p a + p c + p b + p t + p z + p y) ∨
      (c = 0 ∧ (y ∈ I ∪ J → z ∈ I ∪ J → t ∈ I ∪ J → a ∈ I ∪ J →
        let U := (W ∪ K) + (W ∪ K) + F
        y ∈ U ∨ z ∈ U ∨ t ∈ U))) := by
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
    have h' : 0 ∉ I ∪ J := disjoint_left.mp h.xy (mem_union_left _ h.zero)
    exact ⟨0, hV_mem, 0, hV_mem, ⟨by simpa using herr, Or.inl hne.symm⟩,
      Or.inr ⟨rfl, fun _ _ _ ha => (h' ha).elim⟩⟩
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hn
    exact ⟨a, hR a (by simp), 0, hV_mem, ⟨by simpa using herr, Or.inr hne.symm⟩,
      Or.inr ⟨rfl, h.singleton_loss he hs dy dz db dt⟩⟩
  · obtain ⟨a, c, rfl⟩ := Multiset.card_eq_two.mp hn
    rw [dy.one (by omega), dz.one (by omega), db.one (by omega), dt.one (by omega)] at hs
    refine ⟨a, hR a (by simp), c, hR c (by simp),
      ⟨by simpa [Multiset.insert_eq_cons] using herr, ?_⟩, Or.inl ?_⟩
    · by_contra! e
      rw [e.1, e.2] at hs
      exact hu (h.forced he hs hx)
    · intro m n hn
      have hh := h.output he m n hn
      rw [hs, Multiset.insert_eq_cons, ← Multiset.singleton_add] at hh
      simpa only [value_add, value_one] using hh

private lemma Parts.cover (h : Parts V W K I J)
    (hcov : A ⊆ ((W + V) ∪ (K + (K ∪ J))) + E) :
    (∀ x ∈ A, ∃ a b, TestEdge V W K J A E a b ∧ x ∈ {a + b} + E) ∧
      (∀ a b, TestEdge V W K J A E a b → a ∈ V ∧ b ∈ V) := by
  constructor
  · intro x hx
    obtain ⟨z, hz, e, he, rfl⟩ := mem_add.mp (hcov hx)
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      have hm := add_mem_add (mem_singleton_self (a + b)) he
      exact ⟨a, b, ⟨Or.inl ⟨ha, hb⟩, _, mem_inter.mpr ⟨hx, hm⟩⟩, hm⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      have hm := add_mem_add (mem_singleton_self (a + b)) he
      exact ⟨a, b, ⟨Or.inr ⟨ha, hb⟩, _, mem_inter.mpr ⟨hx, hm⟩⟩, hm⟩
  · intro a b hab
    have := hab.1
    rw [h.parts] at this ⊢
    simp only [mem_union] at this ⊢
    tauto

omit [AddCommGroup G] in
private lemma core_slots {a c : G} (hbound : 6 ≤ partWeight W K I 4 3 a +
    partWeight W K I 4 3 c) :
    a ∈ W ∪ K ∧ c ∈ W ∪ K := by
  simp only [mem_union]
  unfold partWeight at hbound
  split_ifs at hbound <;> first | omega | tauto

omit [AddCommGroup G] in
private lemma first_slots {a c : G} (hbound : 8 ≤ partWeight W K I 4 3 a +
    partWeight W K I 4 3 c) :
    a ∈ W ∧ c ∈ W := by
  unfold partWeight at hbound
  split_ifs at hbound <;> first | omega | tauto

omit [AddCommGroup G] in
private lemma extra_partner {a c : G} (hbound : 2 ≤ partWeight W K I 2 1 a +
    partWeight W K I 2 1 c)
    (hi : ∀ z ∈ I, partWeight W K I 2 1 z = 0) : (a ∈ I → c ∈ W) ∧
      (c ∈ I → a ∈ W) := by
  constructor
  · intro ha
    rw [hi a ha] at hbound
    unfold partWeight at hbound
    split_ifs at hbound <;> first | assumption | omega
  · intro hc
    rw [hi c hc] at hbound
    unfold partWeight at hbound
    split_ifs at hbound <;> first | assumption | omega

end Slots

/-! ## The three-neighbour test on a rectangle -/

section Triple

variable {A E V W K I J B D F P H : Finset G} {L : G → G → Prop} {x y z t : G}
  {c d q : ℕ}

private def ThreeResidue (V F : Finset G) (L : G → G → Prop) (x y z t : G) : Prop :=
  ∃ (s u R Y Z T : Multiset G), Pairing L s u ∧ u ≠ {x + y, x + z, x + t} ∧
    (∀ a ∈ s, a ∈ V) ∧ s = R + T + Z + Y ∧
    Discard F y Y ∧ Discard F z Z ∧ Discard F t T ∧ (3 : ℕ) • x - R.sum ∈ F

private lemma three_cancellations (hE_mem : 0 ∈ E) (zV : 0 ∈ V) (hex : Exits A E V L)
    (hp : FourPasses E V P d) (hx : x ∈ V) (hD : D ⊆ V)
    (hsep : ∀ y ∈ D, Isolated V (cost2Ball E P 500) y)
    (htest : threshold d < (nbhdIn D (Occupied A E) x).card) :
    ∃ y ∈ D, ∃ z ∈ D, ∃ t ∈ D, ThreeResidue V (cost2Ball E P 500) L x y z t := by
  obtain ⟨P₁, P₂, P₃, hfst, hsnd, hother, hlast⟩ := hp
  let F := cost2Ball E P 500
  have mono {Q} (hq : Q ⊆ P) : cost2Ball E Q 500 ⊆ F := fun _ hh =>
    mem_cost2Ball_iff.mpr (Cost2.up hE_mem (mem_cost2Ball_iff.mp hh) hq le_rfl)
  have shift {h : G} {n : ℕ} (hh : h ∈ n • V) (hn : n ≤ 6) : h ∈ 6 • V :=
    nsmul_subset_nsmul_of_zero zV hn hh
  have step {h a : G} {n : ℕ} (hh : h ∈ n • V) (ha : a ∈ V) :
      h + a ∈ (n + 1) • V := by rw [succ_nsmul]; exact add_mem_add hh ha
  have hx₂ : x + x ∈ 2 • V := by rw [two_smul]; exact add_mem_add hx hx
  let N := nbhdIn D (Occupied A E) x
  have hN : N ⊆ D := filter_subset _ _
  have iso := fun y (hy : y ∈ N) => hsep y (hN hy)
  have hxb := step hx₂ hx
  obtain ⟨t, ht, et⟩ := hother.2 F (mono hlast.1) _ (shift hxb (by decide))
    N (hN.trans hD) htest iso
  have hxbt := step hxb (hD (hN ht))
  have h₂P := hother.1.trans hlast.1
  obtain ⟨z, hz, ez⟩ := hsnd.2 F (mono h₂P) _ (shift hxbt (by decide)) N
    (hN.trans hD) htest iso
  obtain ⟨y, hy, ey⟩ := hfst.2 F (mono (hsnd.1.trans h₂P)) _
    (shift (step hxbt (hD (hN hz))) (by decide)) N (hN.trans hD) htest iso
  obtain ⟨s, u, he, hne, hsv, herr⟩ :=
    hex x y z x t (mem_filter.mp hy).2 (mem_filter.mp hz).2 (mem_filter.mp ht).2
  have hlen : s.card ≤ 6 := by
    obtain ⟨a, a', c, c', f, f', _, _, _, e, _⟩ := he
    simp [e, Multiset.insert_eq_cons]
  obtain ⟨s₁, Y, e₁, dy, hAfterY⟩ := ey s hlen hsv herr
  rw [e₁, Multiset.card_add] at hlen
  rw [e₁] at hsv
  have hv₁ := fun a (ha : a ∈ s₁) => hsv a (Multiset.mem_add.mpr (.inl ha))
  obtain ⟨s₂, Z, e₂, dz, hAfterZ⟩ := ez s₁ (by omega) hv₁ hAfterY
  rw [e₂, Multiset.card_add] at hlen
  rw [e₂] at hv₁
  have hv₂ := fun a (ha : a ∈ s₂) => hv₁ a (Multiset.mem_add.mpr (.inl ha))
  obtain ⟨s₃, T', e₃, dt, hAfterT⟩ := et s₂ (by omega) hv₂ hAfterZ
  refine ⟨y, hN hy, z, hN hz, t, hN ht, s, u, s₃, Y, Z, T', he, hne, e₁.symm ▸ hsv,
    by rw [e₁, e₂, e₃], dy, dz, dt, mem_cost2Ball_iff.mpr ?_⟩
  rw [show (3 : ℕ) • x = x + x + x by rw [show 3 = 2 + 1 from rfl, succ_nsmul, two_smul]]
  exact Cost2.up hE_mem hAfterT hlast.1 (by decide)

private lemma Parts.three_rigid (h : Parts V W K I J)
    {s u : Multiset G} (he : Pairing (TestEdge V W K J A E) s u)
    (hs : s = ({x, x, x} : Multiset G) + {t} + {z} + {y})
    (hc : (x ∈ W ∧ y ∈ I ∧ z ∈ I ∧ t ∈ I) ∨ (x ∈ I ∧
      y ∈ W ∧ z ∈ W ∧ t ∈ W)) :
    u = {x + y, x + z, x + t} := by
  let p (a : G) : Multiset G := if a = x then 0 else {x + a}
  have hwi : Disjoint W I := h.xy.mono subset_union_left subset_union_left
  have f := disjoint_left.mp hwi
  have f' := disjoint_left.mp hwi.symm
  have hv : value (partWeight W K I 4 3) s = 12 := by
    obtain ⟨hw, _, hi, _⟩ := h.weights 4 3
    rw [hs, value_add, value_add, value_add]
    rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · norm_num [value, Multiset.insert_eq_cons, hw x a, hi y b, hi z c, hi t d]
    norm_num [value, Multiset.insert_eq_cons, hi x a, hw y b, hw z c, hw t d]
  have houtput : value p s = u := by
    have no (a) (ha : a ∈ K) (ha' : a ∈ s) : False := by
      have nwa := disjoint_left.mp h.wk.symm ha
      have nia := disjoint_left.mp (h.xy.mono subset_union_right subset_union_left) ha
      rw [hs] at ha'
      simp only [Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton, or_self] at ha'
      grind
    refine h.rigid he hv p ?_ (fun a ha ha' => (no a ha ha').elim)
    intro a ha ha' b hb hb'
    rw [hs] at ha' hb'
    simp only [Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton, or_self] at ha' hb'
    have hne : a ≠ b := fun e => f ha (e.symm ▸ hb)
    have hor : a = x ∨ b = x := by grind
    rcases hor with rfl | rfl
    · simp [p, hne.symm]
    simp [p, hne, add_comm a]
  have ne : y ≠ x ∧ z ≠ x ∧ t ≠ x := by grind
  rw [← houtput, hs, value_add, value_add, value_add]
  simp [value, Multiset.insert_eq_cons, p, ne.1, ne.2.1, ne.2.2]
  simp only [← Multiset.singleton_add]
  ac_rfl

omit [AddCommGroup G] in
private lemma double_weight (W K I : Finset G) (Y : Multiset G) :
    value (partWeight W K I 2 1) Y ≤ 2 * Y.card := by
  induction Y using Multiset.induction_on with
  | empty => simp [value]
  | @cons a s ih =>
    rw [← Multiset.singleton_add, value_add, value_one, Multiset.card_add,
      Multiset.card_singleton]
    have h : partWeight W K I 2 1 a ≤ 2 := by unfold partWeight; split_ifs <;> decide
    omega

omit [AddCommGroup G] in
private lemma double_full {Y : Multiset G}
    (h : 2 * Y.card ≤ value (partWeight W K I 2 1) Y) : ∀ a ∈ Y, a ∈ W := by
  intro a ha
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [← Multiset.singleton_add, value_add, value_one, Multiset.card_add,
    Multiset.card_singleton] at h
  by_contra hn
  have hlow : partWeight W K I 2 1 a ≤ 1 := by
    simp only [partWeight, ite_eq_right hn]
    split_ifs <;> decide
  have := double_weight W K I s
  omega

private lemma sum_in_power {Y : Multiset G} (h : ∀ y ∈ Y, y ∈ W) :
    Y.sum ∈ Y.card • W := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, succ_nsmul, add_comm a]
    exact add_mem_add (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)))
      (h a (Multiset.mem_cons_self _ _))

private def Discount (V F W K I : Finset G) (y : G) : Prop :=
  ∀ Y : Multiset G, (∀ a ∈ Y, a ∈ V) → Discard F y Y → Y.card ≤ 3 →
    value (partWeight W K I 2 1) Y + 2 ≤ 2 * Y.card

private lemma Parts.triple_discount (h : Parts V W ∅ I ∅)
    (hy : y ∈ I) (hmiss : y ∉ (3 : ℕ) • W + F) : Discount V F W ∅ I y := by
  intro Y hv hd hlen
  obtain ⟨_, _, hi, _⟩ := h.weights 2 1
  rcases hd with rfl | ⟨_, herr⟩
  · rw [value_one, Multiset.card_singleton, hi y hy]
  by_cases hm : ∃ a ∈ Y, a ∈ I
  · obtain ⟨a, ha, ha'⟩ := hm
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [← Multiset.singleton_add, value_add, value_one, hi a ha', Multiset.card_add,
      Multiset.card_singleton]
    have := double_weight W ∅ I s
    omega
  push Not at hm
  have hs : ∀ a ∈ Y, a ∈ W := by
    intro a ha
    have hmem : a ∈ W ∪ I := by simpa [h.parts] using hv a ha
    exact (mem_union.mp hmem).resolve_right (hm _ ha)
  have hsum := nsmul_subset_nsmul_of_zero h.zero hlen (sum_in_power hs)
  exact (hmiss (mem_add.mpr ⟨_, hsum, _, herr, add_sub_cancel _ _⟩)).elim

private lemma Parts.three_rule (h : Parts V W K I J) (hne : x ≠ 0)
    (hr : ThreeResidue V F (TestEdge V W K J A E) x y z t)
    (hc : (x ∈ W ∧ y ∈ I ∧ z ∈ I ∧ t ∈ I) ∨ (x ∈ I ∧
      y ∈ W ∧ z ∈ W ∧ t ∈ W))
    {B : Finset G} (hw : W ⊆ B)
    (hb : B = V ∨ (Discount V F W K I y ∧ Discount V F W K I z ∧ Discount V F W K I t)) :
    ∃ a ∈ B, a ≠ x ∧ ∃ b ∈ (2 : ℕ) • B, (3 : ℕ) • x - (a + b) ∈ F := by
  obtain ⟨s, u, R, Y, Z, T, he, hu, hv, hs, dy, dz, dt, herr⟩ := hr
  have hn : s.card = 6 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ := he
    simp [ha, Multiset.insert_eq_cons]
  rw [hs] at hn hv
  simp only [Multiset.card_add] at hn
  have ly := dy.pos
  have lz := dz.pos
  have lt := dt.pos
  have hr : ∀ a ∈ R, a ∈ B := by
    rcases hb with rfl | ⟨ny, nz, nt⟩
    · exact fun a ha => hv a (by simp [ha])
    by_cases hnil : R.card = 0
    · simp [Multiset.card_eq_zero.mp hnil]
    have hy := ny Y (fun a ha => hv a (by simp [ha])) dy (by omega)
    have hz := nz Z (fun a ha => hv a (by simp [ha])) dz (by omega)
    have ht := nt T (fun a ha => hv a (by simp [ha])) dt (by omega)
    have ho := h.output he 2 1 (by decide)
    rw [hs, value_add, value_add, value_add] at ho
    have hR := double_full (Y := R) (I := I) (W := W) (K := K) (by omega)
    exact fun a ha => hw (hR a ha)
  by_cases hshort : R.card ≤ 2
  · have hwSpec := hw h.zero
    exact ⟨0, hwSpec, hne.symm, R.sum,
      nsmul_subset_nsmul_of_zero hwSpec hshort (sum_in_power hr), by simpa using herr⟩
  have hR : R.card = 3 := by omega
  have ha : ∃ a ∈ R, a ≠ x := by
    by_contra! hall
    have e : R = {x, x, x} := by
      rw [Multiset.eq_replicate_of_mem hall, hR]
      rfl
    rw [e, dy.one (by omega), dz.one (by omega), dt.one (by omega)] at hs
    exact hu (h.three_rigid he hs hc)
  obtain ⟨a, ha, hne⟩ := ha
  refine ⟨a, hr a ha, hne, ?_⟩
  obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.card_cons] at hR
  have hm := sum_in_power (W := B) (Y := S)
    (fun a ha => hr a (Multiset.mem_cons_of_mem ha))
  rw [show S.card = 2 by omega] at hm
  exact ⟨S.sum, hm, by simpa only [Multiset.sum_cons] using herr⟩

private lemma test_three {R : Finset G} {t : ℕ} (hzero : 0 ∈ E) (zv : 0 ∈ V)
    (he : Exits A E V L) (hp : FourPasses E V P d) (zf : 0 ∈ F)
    (hF : cost2Ball E P 500 ⊆ F) (hap : Apart V R F t)
    {x : G} (hx : x ∈ V) {D : Finset G} (hd : D ⊆ V)
    (hm : threshold d < (nbhdIn (D \ R) (Occupied A E) x).card) :
    ∃ y ∈ D, ∃ z ∈ D, ∃ a ∈ D, ThreeResidue V (cost2Ball E P 500) L x y z a := by
  have iso (y) (hy : y ∈ D \ R) (z) (hz : z ∈ V) (e : y - z ∈ cost2Ball E P 500) : y = z := by
    by_contra hne
    apply hap y (sdiff_subset_sdiff hd Subset.rfl hy) z hz hne 1 one_pos
      (Nat.one_le_pow _ _ (by decide))
    rw [one_smul]
    apply nsmul_subset_nsmul_of_zero zf (r := 1) (Nat.one_le_iff_ne_zero.mpr (by positivity))
    simpa using hF e
  obtain ⟨y, hy, z, hz, a, ha, hr⟩ := three_cancellations hzero zv he hp hx
    (sdiff_subset.trans hd) iso hm
  exact ⟨y, (mem_sdiff.mp hy).1, z, (mem_sdiff.mp hz).1, a, (mem_sdiff.mp ha).1, hr⟩
/-- The box inequalities and the indicated neighbourhood bounds give ternary moves. -/
theorem single_rules_of_no_box (hu : Uniform A 3 2) (hzero : 0 ∈ E) (hsym : -E = E)
    (hv : V = W ∪ I) (hW_mem : 0 ∈ W) (hwi : Disjoint W I)
    (hcov : A ⊆ W + V + E)
    (hbox : ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G), (∀ i, (U i).Nonempty) →
      (∀ i, U i ⊆ {x i} + E) → ClosedBox U → False)
    (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q) :
    ∃ P : Finset G, P.card ≤ 56 * q * c ∧
      let H := cost2Ball E P 500
      let m := 7 * (2 * (7 * d ^ 7) + 1) ^ 6
      let nbr (S : Finset G) (x : G) :=
        nbhdIn S (fun a b => (A ∩ ({a + b} + E)).Nonempty) x
      ∀ (R F : Finset G) (t : ℕ), 0 ∈ F → 0 ∈ R → H ⊆ F → Apart V R F t →
        ((∀ x ∈ W \ R, m < (nbr (I \ R) x).card) →
          (∀ x ∈ I \ R, m < (nbr (W \ R) x).card) → TernaryMoves V R F) ∧
        (∀ D ⊆ I, Disjoint D ((3 : ℕ) • W + F) →
          (∀ x ∈ W \ R, m < (nbr (D \ R) x).card) → TernaryMoves W R F) := by
  have h : Parts V W ∅ I ∅ := ⟨by simpa using hv,
    hW_mem, by simp, by simp, by simpa using hwi⟩
  have hw : W ⊆ V := by rw [hv]; exact subset_union_left
  have hi : I ⊆ V := by rw [hv]; exact subset_union_right
  have zv := hw hW_mem
  have hs (x) (hx : x ∈ E) : -x ∈ E := by rw [← hsym]; exact neg_mem_neg hx
  obtain ⟨hfst, hsnd⟩ := h.cover (hcov.trans (add_subset_add subset_union_left Subset.rfl))
  have he := project_exit_of_no_box hu hs hfst hsnd hbox
  obtain ⟨P, hP, hp⟩ := four_passes hzero hs zv hc hd hcd hq
  refine ⟨P, hP, ?_⟩
  intro H m nbr R F t zf zr hF hap
  have ne (x) (hx : x ∉ R) : x ≠ 0 := fun e => hx (e.symm ▸ zr)
  constructor
  · intro tw ti x hx
    obtain ⟨hx, hr⟩ := mem_sdiff.mp hx
    have hc' : ∃ y z a, ThreeResidue V H (TestEdge V W ∅ ∅ A E) x y z a ∧
        ((x ∈ W ∧ y ∈ I ∧ z ∈ I ∧ a ∈ I) ∨ (x ∈ I ∧
          y ∈ W ∧ z ∈ W ∧ a ∈ W)) := by
      rcases mem_union.mp (show x ∈ W ∪ I by rwa [← hv]) with hx' | hx'
      · obtain ⟨y, hy, z, hz, a, ha, he⟩ :=
          test_three hzero zv he hp zf hF hap hx hi (tw x (mem_sdiff.mpr ⟨hx', hr⟩))
        exact ⟨y, z, a, he, Or.inl ⟨hx', hy, hz, ha⟩⟩
      obtain ⟨y, hy, z, hz, a, ha, he⟩ :=
        test_three hzero zv he hp zf hF hap hx hw (ti x (mem_sdiff.mpr ⟨hx', hr⟩))
      exact ⟨y, z, a, he, Or.inr ⟨hx', hy, hz, ha⟩⟩
    obtain ⟨y, z, a, hr', hh⟩ := hc'
    obtain ⟨u, hu, hn, v, hv, he⟩ := h.three_rule (ne x hr) hr' hh hw (Or.inl rfl)
    exact ⟨u, hu, hn, v, hv, hF he⟩
  intro D hd hdis tw x hx
  obtain ⟨hx', hr⟩ := mem_sdiff.mp hx
  obtain ⟨y, hy, z, hz, a, ha, he⟩ :=
    test_three hzero zv he hp zf hF hap (hw hx') (hd.trans hi) (tw x hx)
  have outside (u) (hu : u ∈ D) : u ∉ (3 : ℕ) • W + H :=
    fun hx => disjoint_left.mp hdis hu (add_subset_add_left hF hx)
  obtain ⟨u, hu, hn, v, hv, he⟩ := h.three_rule (ne x hr) he
    (Or.inl ⟨hx', hd hy, hd hz, hd ha⟩) Subset.rfl
    (Or.inr ⟨h.triple_discount (hd hy) (outside _ hy), h.triple_discount (hd hz) (outside _ hz),
      h.triple_discount (hd ha) (outside _ ha)⟩)
  exact ⟨u, hu, hn, v, hv, hF he⟩

/-- One choice of marks for both sides and for the restriction to any subset of wing neighbours
outside the triple core. -/
theorem single_rules [Finite G] (hu : Uniform A 3 2) (hzero : 0 ∈ E) (hsym : -E = E)
    (hv : V = W ∪ I) (hW_mem : 0 ∈ W) (hwi : Disjoint W I)
    (hcov : A ⊆ W + V + E)
    {l : ℕ} (hl : 0 < l) (hdom : 2 ^ l * (l • E).card ^ 2 < 3 ^ l)
    (hsmall : ((3 * l) • E).card < (Nat.card G).minFac)
    (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q) :
    ∃ P : Finset G, P.card ≤ 56 * q * c ∧
      let H := cost2Ball E P 500
      let m := 7 * (2 * (7 * d ^ 7) + 1) ^ 6
      let nbr (S : Finset G) (x : G) :=
        nbhdIn S (fun a b => (A ∩ ({a + b} + E)).Nonempty) x
      ∀ (R F : Finset G) (t : ℕ), 0 ∈ F → 0 ∈ R → H ⊆ F → Apart V R F t →
        ((∀ x ∈ W \ R, m < (nbr (I \ R) x).card) →
          (∀ x ∈ I \ R, m < (nbr (W \ R) x).card) → TernaryMoves V R F) ∧
        (∀ D ⊆ I, Disjoint D ((3 : ℕ) • W + F) →
          (∀ x ∈ W \ R, m < (nbr (D \ R) x).card) → TernaryMoves W R F) := by
  refine single_rules_of_no_box hu hzero hsym hv hW_mem hwi hcov ?_ hc hd hcd hq
  intro U c hne hsub h
  exact hsmall.not_ge
    (closedBox_minFac_le (by decide : 2 ≤ 3) E U c hne hsub h hl hdom)

private lemma Parts.double_discount (h : Parts V W K I J)
    (hy : y ∈ I) (hmiss : y ∉ (2 : ℕ) • W + (W ∪ (K ∪ J)) + F) :
    Discount V F W K I y := by
  intro Y hv hd hlen
  obtain ⟨_, _, hi, _⟩ := h.weights 2 1
  rcases hd with rfl | ⟨_, herr⟩
  · rw [value_one, Multiset.card_singleton, hi y hy]
  by_cases hm : ∃ a ∈ Y, a ∈ I
  · obtain ⟨a, ha, ha'⟩ := hm
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [← Multiset.singleton_add, value_add, value_one, hi a ha', Multiset.card_add,
      Multiset.card_singleton]
    have := double_weight W K I s
    omega
  push Not at hm
  by_contra! htoo
  have hf : Y.sum ∈ (2 : ℕ) • W + (W ∪ (K ∪ J)) := by
    by_cases hn : ∃ a ∈ Y, a ∉ W
    · obtain ⟨a, ha, hw⟩ := hn
      have hall : a ∈ W ∪ (K ∪ J) := by
        have he := hv _ ha
        rw [h.parts] at he
        rcases mem_union.mp he with h | h
        · exact union_subset_union Subset.rfl subset_union_left h
        exact mem_union_right _ (mem_union_right _ ((mem_union.mp h).resolve_left (hm a ha)))
      have hlow : partWeight W K I 2 1 a ≤ 1 := by
        simp only [partWeight, ite_eq_right hw]
        split_ifs <;> decide
      obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.card_cons] at hlen
      rw [← Multiset.singleton_add, value_add, value_one, Multiset.card_add,
        Multiset.card_singleton] at htoo
      have hsub := double_full (W := W) (K := K) (I := I) (Y := s) (by omega)
      rw [Multiset.sum_cons, add_comm a s.sum]
      exact mem_add.mpr ⟨_, nsmul_subset_nsmul_of_zero h.zero (show s.card ≤ 2 by omega)
        (sum_in_power hsub), a, hall, rfl⟩
    push Not at hn
    have h' := nsmul_subset_nsmul_of_zero h.zero hlen (sum_in_power hn)
    rw [show 3 = (2 + 1 : ℕ) by decide, succ_nsmul] at h'
    exact add_subset_add_left subset_union_left h'
  exact hmiss (mem_add.mpr ⟨_, hf, _, herr, add_sub_cancel _ _⟩)

/-- Three neighbours which cannot be expressed by two first-core letters and one letter outside
the first wing. -/
theorem distant_rules [Finite G] (hu : Uniform A 3 2) (hzero : 0 ∈ E) (hsym : -E = E)
    (hv : V = (W ∪ K) ∪ (I ∪ J)) (hW_mem : 0 ∈ W)
    (hwk : Disjoint W K) (hij : Disjoint I J) (hxy : Disjoint (W ∪ K) (I ∪ J))
    (hcov : A ⊆ ((W + V) ∪ (K + (K ∪ J))) + E)
    {l : ℕ} (hl : 0 < l) (hdom : 2 ^ l * (l • E).card ^ 2 < 3 ^ l)
    (hsmall : ((3 * l) • E).card < (Nat.card G).minFac)
    (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q) :
    ∃ P : Finset G, P.card ≤ 56 * q * c ∧
      let L := cost2Ball E P 500
      let m := 7 * (2 * (7 * d ^ 7) + 1) ^ 6
      let nbr (S : Finset G) (x : G) :=
        nbhdIn S (fun a b => (A ∩ ({a + b} + E)).Nonempty) x
      ∀ (R F : Finset G) (t : ℕ), 0 ∈ F → 0 ∈ R → L ⊆ F → Apart V R F t →
        ∀ D ⊆ I, Disjoint D ((2 : ℕ) • W + (W ∪ (K ∪ J)) + F) →
          (∀ x ∈ W \ R, m < (nbr (D \ R) x).card) → TernaryMoves W R F := by
  have h : Parts V W K I J := ⟨hv, hW_mem, hwk, hij, hxy⟩
  have hw : W ⊆ V := by rw [hv]; exact subset_union_left.trans subset_union_left
  have hi : I ⊆ V := by rw [hv]; exact subset_union_left.trans subset_union_right
  have hs (x) (hx : x ∈ E) : -x ∈ E := by rw [← hsym]; exact neg_mem_neg hx
  obtain ⟨hfst, hsnd⟩ := h.cover hcov
  have he := project_exit hu hs hfst hsnd hl hdom hsmall
  obtain ⟨P, hP, hp⟩ := four_passes hzero hs (hw hW_mem) hc hd hcd hq
  refine ⟨P, hP, ?_⟩
  intro L m nbr R F t zf zr hF hap D hd hdis tw x hx
  obtain ⟨hx', hr⟩ := mem_sdiff.mp hx
  obtain ⟨y, hy, z, hz, a, ha, he⟩ :=
    test_three hzero (hw hW_mem) he hp zf hF hap (hw hx') (hd.trans hi) (tw x hx)
  have cost (u) (hu : u ∈ D) : Discount V L W K I u :=
    h.double_discount (hd hu) fun e => disjoint_left.mp hdis hu (add_subset_add_left hF e)
  have ne : x ≠ 0 := fun e => hr (e.symm ▸ zr)
  obtain ⟨u, hu, hn, v, hv, he⟩ := h.three_rule ne he
    (Or.inl ⟨hx', hd hy, hd hz, hd ha⟩) Subset.rfl (Or.inr ⟨cost _ hy,
      cost _ hz, cost _ ha⟩)
  exact ⟨u, hu, hn, v, hv, hF he⟩

end Triple

/-! ## The loop and neighbour test -/

section LoopTest

variable {A E V D F P R : Finset G} {x y z t : G} {c d q : ℕ} {L : G → G → Prop}

private def FiveResidue (V F : Finset G) (L : G → G → Prop) (x y : G) : Prop :=
  ∃ (s u R Y : Multiset G), Pairing L s u ∧ u ≠ {x + y, x + x, x + x} ∧
    (∀ a ∈ s, a ∈ V) ∧ s = R + Y ∧ Discard F y Y ∧ (5 : ℕ) • x - R.sum ∈ F

omit [DecidableEq G] in
private lemma centred_pairs {s u : Multiset G} (he : Pairing L s u)
    (hs : s = ({x, x, x} : Multiset G) + {t} + {z} + {y})
    (h : ¬ L x x ∨ y = x ∧ z = x) : u = {x + y, x + z, x + t} := by
  classical
  let w (a : G) : ℕ := if a = x then 1 else 0
  let n : ℕ := if L x x then 2 else 1
  have bound (a b : G) (hab : L a b) : w a + w b ≤ n := by
    unfold n w
    split_ifs <;> first | decide | grind
  have full : 3 * n ≤ value w s + (n - 1) := by
    rw [hs, value_add, value_add, value_add]
    by_cases he : L x x
    · obtain ⟨rfl, rfl⟩ := h.resolve_left (not_not.mpr he)
      simp [n, value, Multiset.insert_eq_cons, w, he]
    simp [n, value, Multiset.insert_eq_cons, w, he]
    omega
  let p (a : G) : Multiset G := {x + a}
  have key (a b : G) (ha : 1 ≤ w a + w b) :
      p a + p b = {x + x} + {a + b} := by
    by_cases e : a = x
    · simp [p, e]
    have e' : b = x := by
      by_contra ne
      simp [w, e, ne] at ha
    rw [e', add_comm a x]
    exact add_comm _ _
  have hval : value p s = ({x + x, x + x, x + x} : Multiset G) + u := by
    obtain ⟨a, b, c, d, e, f, ha, hc, he, hs', hu⟩ := he
    rw [hs'] at full ⊢
    simp only [value, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton] at full ⊢
    have := bound a b ha
    have := bound c d hc
    have := bound e f he
    have hn : 1 ≤ n := by unfold n; split <;> decide
    rw [← add_assoc (p a), ← add_assoc (p c), key a b (by omega), key c d (by omega),
      key e f (by omega), hu]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  apply add_left_cancel (a := ({x + x, x + x, x + x} : Multiset G))
  rw [← hval, hs, value_add, value_add, value_add]
  simp only [value, p, Multiset.insert_eq_cons,
    Multiset.map_singleton, Multiset.sum_singleton, ← Multiset.singleton_add]
  ac_rfl

private lemma loop_exit (hE_mem : 0 ∈ E) (zV : 0 ∈ V) (hex : Exits A E V L)
    (hp : FourPasses E V P d) (hx : x ∈ V) (hxx : Occupied A E x x)
    (hD : D ⊆ V) (hsep : ∀ y ∈ D, Isolated V (cost2Ball E P 500) y)
    (htest : threshold d < (nbhdIn D (Occupied A E) x).card) :
    ∃ y ∈ D, FiveResidue V (cost2Ball E P 500) L x y := by
  obtain ⟨P₁, P₂, P₃, hfst, hsnd, hother, hlast⟩ := hp
  let N := nbhdIn D (Occupied A E) x
  have hN : N ⊆ D := filter_subset _ _
  have hQ := hsnd.1.trans (hother.1.trans hlast.1)
  have hV_mem : (5 : ℕ) • x ∈ 6 • V :=
    nsmul_subset_nsmul_of_zero zV (by decide : 5 ≤ 6) (nsmul_mem_nsmul hx)
  obtain ⟨y, hy, ey⟩ := hfst.2 (cost2Ball E P 500) (cost_increase hE_mem hQ le_rfl)
    _ hV_mem N (hN.trans hD) htest (fun y hy => hsep _ (hN hy))
  obtain ⟨s, u, he, hne, hsv, herr⟩ :=
    hex x y x x x (mem_filter.mp hy).2 hxx hxx
  have hlen : s.card ≤ 6 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, e, _⟩ := he
    simp [e, Multiset.insert_eq_cons]
  rw [show x + x + x + x + x = (5 : ℕ) • x by abel] at herr
  obtain ⟨w, Y, hw, dy, h'⟩ := ey _ hlen hsv herr
  exact ⟨y, hN hy, s, u, w, Y, he, hne, hsv, hw, dy,
    mem_cost2Ball_iff.mpr (Cost2.up hE_mem h' hQ (by decide : 19 ≤ 500))⟩

private lemma unlooped_move (zV : 0 ∈ V) (hx : x ≠ 0) (hnl : ¬ L x x)
    (hr : ThreeResidue V F L x y z t) :
    ∃ a ∈ V, a ≠ x ∧ ∃ b ∈ (2 : ℕ) • V, (3 : ℕ) • x - (a + b) ∈ F := by
  obtain ⟨s, u, R, Y, Z, T, he, hu, hv, hs, dy, dz, dt, herr⟩ := hr
  have hn : s.card = 6 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ := he
    simp [ha, Multiset.insert_eq_cons]
  rw [hs] at hn hv
  simp only [Multiset.card_add] at hn
  have ly := dy.pos
  have lz := dz.pos
  have lt := dt.pos
  have hr : ∀ a ∈ R, a ∈ V := fun a ha => hv a (by simp [ha])
  by_cases hshort : R.card ≤ 2
  · exact ⟨0, zV, hx.symm, R.sum,
      nsmul_subset_nsmul_of_zero zV hshort (sum_in_power hr), by simpa using herr⟩
  have hR : R.card = 3 := by omega
  have ha : ∃ a ∈ R, a ≠ x := by
    by_contra! hall
    have e : R = {x, x, x} := by
      rw [Multiset.eq_replicate_of_mem hall, hR]
      rfl
    rw [e, dy.one (by omega), dz.one (by omega), dt.one (by omega)] at hs
    exact hu (centred_pairs he hs (Or.inl hnl))
  obtain ⟨a, ha, hne⟩ := ha
  refine ⟨a, hr a ha, hne, ?_⟩
  obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.card_cons] at hR
  have hm := sum_in_power (W := V) (Y := S)
    (fun a ha => hr a (Multiset.mem_cons_of_mem ha))
  rw [show S.card = 2 by omega] at hm
  exact ⟨S.sum, hm, by simpa only [Multiset.sum_cons] using herr⟩

private lemma five_move (zV : 0 ∈ V) (hx : x ≠ 0) (hr : FiveResidue V F L x y) :
    ∃ a ∈ V, a ≠ x ∧ ∃ b ∈ (4 : ℕ) • V, (5 : ℕ) • x - (a + b) ∈ F := by
  obtain ⟨s, u, R, Y, he, hu, hv, hs, dy, herr⟩ := hr
  have hn : s.card = 6 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ := he
    simp [ha, Multiset.insert_eq_cons]
  rw [hs] at hn hv
  simp only [Multiset.card_add] at hn
  have ly := dy.pos
  have hr : ∀ a ∈ R, a ∈ V := fun a ha => hv a (by simp [ha])
  by_cases hshort : R.card ≤ 4
  · exact ⟨0, zV, hx.symm, R.sum,
      nsmul_subset_nsmul_of_zero zV hshort (sum_in_power hr), by simpa using herr⟩
  have hR : R.card = 5 := by omega
  have ha : ∃ a ∈ R, a ≠ x := by
    by_contra! hall
    have e : R = {x, x, x, x, x} := by
      rw [Multiset.eq_replicate_of_mem hall, hR]
      rfl
    rw [e, dy.one (by omega)] at hs
    have out := centred_pairs (x := x) (y := x) (z := x) (t := y) he
      (by rw [hs]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
      (Or.inr ⟨rfl, rfl⟩)
    apply hu
    rw [out]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  obtain ⟨a, ha, hne⟩ := ha
  refine ⟨a, hr a ha, hne, ?_⟩
  obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.card_cons] at hR
  have hm := sum_in_power (W := V) (Y := S)
    (fun a ha => hr a (Multiset.mem_cons_of_mem ha))
  rw [show S.card = 4 by omega] at hm
  exact ⟨S.sum, hm, by simpa only [Multiset.sum_cons] using herr⟩

/-- A loop and a generic neighbour, or three neighbours at an unlooped vertex, give a change at
radix five. -/
theorem loop_rules (hu : Uniform A 3 2) (hE_mem : 0 ∈ E) (hs : ∀ x ∈ E, -x ∈ E)
    (zV : 0 ∈ V) (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q) (hcov : A ⊆ V + V + E)
    (hbox : ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G), (∀ i, (U i).Nonempty) →
      (∀ i, U i ⊆ {x i} + E) → ClosedBox U → False) :
    ∃ P : Finset G, P.card ≤ 56 * q * c ∧ ∀ (R F : Finset G) (t : ℕ),
      0 ∈ R → 0 ∈ F → cost2Ball E P 500 ⊆ F → Apart V R F t →
      ∀ x ∈ V \ R,
        7 * (2 * (7 * d ^ 7) + 1) ^ 6 <
          (nbhdIn (V \ R) (fun a b => (A ∩ ({a + b} + E)).Nonempty) x).card →
        ∃ a ∈ V, a ≠ x ∧ ∃ b ∈ (4 : ℕ) • V, (5 : ℕ) • x - (a + b) ∈ F := by
  let L (a b : G) := a ∈ V ∧ b ∈ V ∧ Occupied A E a b
  have cover (a) (ha : a ∈ A) : ∃ y z, L y z ∧ a ∈ {y + z} + E := by
    obtain ⟨w, hw, u, hu, rfl⟩ := mem_add.mp (hcov ha)
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hw
    have h := add_mem_add (mem_singleton_self (y + z)) hu
    exact ⟨y, z, ⟨hy, hz, _, mem_inter.mpr ⟨ha, h⟩⟩, h⟩
  have hex := project_exit_of_no_box hu hs cover (fun a b h => ⟨h.1, h.2.1⟩) hbox
  obtain ⟨P, hP, hp⟩ := four_passes hE_mem hs zV hc hd hcd hq
  refine ⟨P, hP, ?_⟩
  intro R F t zr zf hF hap x hx ht
  obtain ⟨hx', hn⟩ := mem_sdiff.mp hx
  have ne : x ≠ 0 := fun e => hn (e.symm ▸ zr)
  by_cases loop : L x x
  · have iso (y) (hy : y ∈ V \ R) (z) (hz : z ∈ V) (e : y - z ∈ cost2Ball E P 500) :
        y = z := by
      by_contra hne
      apply hap y hy z hz hne 1 one_pos (Nat.one_le_pow _ _ (by decide))
      rw [one_smul]
      apply nsmul_subset_nsmul_of_zero zf (r := 1) (Nat.one_le_iff_ne_zero.mpr (by positivity))
      simpa using hF e
    obtain ⟨y, _, h⟩ := loop_exit hE_mem zV hex hp hx' loop.2.2 sdiff_subset iso ht
    obtain ⟨a, ha, hne, b, hb, he⟩ := five_move zV ne h
    exact ⟨a, ha, hne, b, hb, hF he⟩
  obtain ⟨y, _, z, _, u, _, h⟩ := test_three hE_mem zV hex hp zf hF hap hx' Subset.rfl ht
  obtain ⟨a, ha, hne, b, hb, he⟩ := unlooped_move zV ne loop h
  have hb' : b + (2 : ℕ) • x ∈ (4 : ℕ) • V := by
    rw [show 4 = (2 + 2 : ℕ) by decide, add_smul]
    exact add_mem_add hb (nsmul_mem_nsmul hx')
  exact ⟨a, ha, hne, _, hb', by
    rw [show (5 : ℕ) • x - (a + (b + 2 • x)) = (3 : ℕ) • x - (a + b) by abel]
    exact hF he⟩

end LoopTest

end TripleSums
