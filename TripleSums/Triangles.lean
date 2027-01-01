/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Diagonal

/-!
We bound the sum of the fibre sizes and the contribution from exceptional triangles. (Section 7
of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ## Short sums and triangle words -/

/-- The four occurrences at the distinguished vertex and the two test letters. -/
def triangleWord (a y z : G) : Multiset G :=
  Multiset.replicate 4 a + {y, z}

/-- All the points at a specified centre. -/
def fibre (A B : Finset G) (c : G) : Finset G := A ∩ ({c} + B)

/-- A word of length two representing a point at the prescribed error. -/
structure PairWord (Y B : Finset G) (t : G) (p : Multiset G) : Prop where
  size : p.card = 2
  letters : ∀ x ∈ p, x ∈ Y
  error : t - p.sum ∈ B

variable {A Y L Z X B : Finset G} {x y z a b c t : G} {p q r : Multiset G} {m n : ℕ}

lemma mem_fibre : t ∈ fibre A B c ↔ t ∈ A ∧ t - c ∈ B := by
  simp only [fibre, mem_inter, mem_add, mem_singleton]
  constructor
  · rintro ⟨ht, x, rfl, e, he, rfl⟩
    exact ⟨ht, by simpa⟩
  · rintro ⟨ht, he⟩
    exact ⟨ht, c, rfl, _, he, by abel⟩

lemma sum_error (h : x ∈ m • B) (h' : y ∈ n • B) : x + y ∈ (m+n) • B := by
  rw [add_nsmul]
  exact add_mem_add h h'

lemma sub_error (hs : ∀ x ∈ B, -x ∈ B) (h : x ∈ m • B) (h' : y ∈ n • B) :
    x - y ∈ (m+n) • B := by
  rw [sub_eq_add_neg]
  exact sum_error h (neg_mem_nsmul_of_symm hs h')

lemma covers_pair (hc : A ⊆ Y + Y + B) (ht : t ∈ A) : ∃ p, PairWord Y B t p := by
  obtain ⟨s, hs, e, he, rfl⟩ := mem_add.mp (hc ht)
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
  exact ⟨{a, b}, by simp, by simp [ha, hb], by simpa⟩

lemma alternative (hu : Uniform A 3 2) (ha : a ∈ A) (ht : t ∈ A) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x + y + z = a + a + t ∧
      ({x, y, z} : Multiset G) ≠ {a, a, t} := by
  have hu' : Uniform A 3 2 := hu
  obtain ⟨w, hn, hw, hm, he⟩ := hu'.exists_ne_multiset
    (v := {a, a, t}) (by simp) (by simp [ha, ht])
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp hw
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  exact ⟨x, hm _ (.inl rfl), y, hm _ (.inr (.inl rfl)), z, hm _ (.inr (.inr rfl)),
    by simpa [add_assoc] using he, hn⟩

omit [AddCommGroup G] in
lemma word_four (hay : a ≠ y) (haz : a ≠ z) (x : G) : (triangleWord a y z).count x ≤ 4 := by
  simp only [triangleWord, Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton, Multiset.count_replicate]
  grind

omit [AddCommGroup G] in
lemma word_le (hu : ∀ x ∈ p, x ∈ X) (he : ∀ x ∈ X, p.count x = q.count x)
    (hc : q.card ≤ p.card) : p = q := by
  apply Multiset.eq_of_le_of_card_le _ hc
  refine Multiset.le_iff_count.mpr fun x => ?_
  by_cases hx : x ∈ p
  · exact (he x (hu _ hx)).le
  · simp [hx]

lemma rigid_triangle (hX : X ⊆ Y) (hr : CountRigidity Y Y X (12 • B))
    (ha : a ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hay : a ≠ y) (haz : a ≠ z)
    (hp : p.card = 6) (hy' : ∀ x ∈ p, x ∈ Y) (hc : ∀ x ∈ Y, p.count x ≤ 4)
    (he : (triangleWord a y z).sum - p.sum ∈ (12 : ℕ) • B) :
    triangleWord a y z = p := by
  have hu : ∀ x ∈ triangleWord a y z, x ∈ X := by simp [triangleWord, ha, hy, hz]
  apply word_le hu _ (by simp [triangleWord, hp])
  exact hr _ _ (by simp [triangleWord]) hp.le (fun x hx => hX (hu x hx)) hy' he
    fun x hx => ⟨by have := word_four hay haz x; omega, by have := hc x hx; omega⟩

lemma fifth_letter (hp : p.card ≤ 6) (hy : ∀ x ∈ p, x ∈ Y) (hz : (0 : G) ∈ Y)
    (hb : 5 ≤ p.count b) : ∃ c ∈ Y, p.sum = (5 : ℕ) • b + c := by
  obtain ⟨s, rfl⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp hb)
  simp only [Multiset.card_add, Multiset.card_replicate] at hp
  rcases Nat.eq_zero_or_pos s.card with h | h
  · exact ⟨0, hz, by simp only [Multiset.card_eq_zero.mp h,
      Multiset.sum_replicate, add_zero]⟩
  obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
  exact ⟨c, hy _ (by simp), by rw [Multiset.sum_add,
    Multiset.sum_replicate, Multiset.sum_singleton]⟩

lemma fifth_exact (hp : p.card = 6) (hy : ∀ x ∈ p, x ∈ Y)
    (hb : 5 ≤ p.count b) : ∃ c ∈ Y, p.sum = (5 : ℕ) • b + c := by
  obtain ⟨s, rfl⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp hb)
  simp only [Multiset.card_add, Multiset.card_replicate] at hp
  obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
  exact ⟨c, hy _ (by simp), by rw [Multiset.sum_add,
    Multiset.sum_replicate, Multiset.sum_singleton]⟩

omit [AddCommGroup G] in
lemma double_of_count (hs : p.card ≤ 2) (ha : 2 ≤ p.count a) : p = {a, a} := by
  have he := Multiset.eq_of_le_of_card_le (Multiset.le_count_iff_replicate_le.mp ha)
    (by simpa using hs)
  exact he.symm

omit [AddCommGroup G] [DecidableEq G] in
lemma pair_alternatives {a' b' : G} (e : ({a, b} : Multiset G) = {a', b'}) :
    a = a' ∧ b = b' ∨ a = b' ∧ b = a' := by
  have ha : a ∈ ({a', b'} : Multiset G) := e ▸ by simp
  rcases Multiset.mem_cons.mp ha with h | h
  · subst a'
    exact .inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp e)⟩
  · have ha' := Multiset.mem_singleton.mp h
    subst b'
    rw [Multiset.pair_comm a' a] at e
    exact .inr ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp e)⟩

omit [AddCommGroup G] in
lemma separate_a (hp : p.card = 2) (ha : 1 ≤ p.count a) : ∃ b, p = {a, b} := by
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp ha)
  simp only [Multiset.card_cons] at hp
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
  exact ⟨b, rfl⟩

omit [AddCommGroup G] [DecidableEq G] in
lemma two_pairs (hp : p.card = 2) (hq : q.card = 2)
    (e : p + q = ({a, a} : Multiset G) + {y, z}) :
    p = {a, a} ∧ q = {y, z} ∨ q = {a, a} ∧ p = {y, z} ∨
    p = {a, y} ∧ q = {a, z} ∨ q = {a, y} ∧ p = {a, z} := by
  classical
  by_cases h : 2 ≤ p.count a
  · have ep := double_of_count hp.le h
    rw [ep] at e
    exact .inl ⟨ep, add_left_cancel e⟩
  by_cases h' : 2 ≤ q.count a
  · have eq := double_of_count hq.le h'
    rw [eq, add_comm p] at e
    exact .inr (.inl ⟨eq, add_left_cancel e⟩)
  have hc := congrArg (Multiset.count a) e
  simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons_self,
    Multiset.count_singleton_self] at hc
  obtain ⟨u, rfl⟩ := separate_a hp (by omega : 1 ≤ p.count a)
  obtain ⟨v, rfl⟩ := separate_a hq (by omega : 1 ≤ q.count a)
  have hpair : ({u, v} : Multiset G) = {y, z} := by
    apply add_left_cancel (a := ({a, a} : Multiset G))
    rw [← e]
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [Multiset.cons_swap a u]
  rcases pair_alternatives hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

omit [AddCommGroup G] [DecidableEq G] in
lemma triangle_eq (hay : a ≠ y) (haz : a ≠ z) {a' y' z' : G}
    (he : triangleWord a y z = triangleWord a' y' z') :
    a = a' ∧ ((y = y' ∧ z = z') ∨ (y = z' ∧ z = y')) := by
  classical
  have eq := congrArg (Multiset.count a) he
  simp only [triangleWord, Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton, Multiset.count_replicate] at eq
  have h : a = a' := by grind
  subst a'
  have e : ({y, z} : Multiset G) = {y', z'} := add_left_cancel he
  exact ⟨rfl, pair_alternatives e⟩

lemma loop_or_cross {u v l c₁ c₂ : G}
    (hc₁ : fibre A B (a + y) = {c₁}) (hc₂ : fibre A B (a + z) = {c₂})
    (ht : fibre A B (y + z) = {t}) (hx : x ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hp : PairWord Y B x p) (hq : PairWord Y B u q) (hr : PairWord Y B v r)
    (e : p + q + r = triangleWord a y z)
    (hsum : x + u + v = l + l + t) (hne : ({x, u, v} : Multiset G) ≠ {l, l, t}) :
    (∃ i ∈ fibre A B (a + a), ∃ j ∈ fibre A B (a + a), i + j = l + l ∧
      ¬(i = l ∧ j = l)) ∨
    ∃ i ∈ fibre A B (a + a), i + c₁ + c₂ = l + l + t := by
  have cell {d i j : G} {w : Multiset G} (hd : d ∈ A) (hw : PairWord Y B d w)
      (h : w = {i, j}) : d ∈ fibre A B (i + j) :=
    mem_fibre.mpr ⟨hd, by simpa [h] using hw.error⟩
  have sing {d i j u' : G} {w : Multiset G} (hd : d ∈ A) (hw : PairWord Y B d w)
      (h : w = {i, j}) (he : fibre A B (i + j) = {u'}) : d = u' :=
    mem_singleton.mp (he ▸ cell hd hw h)
  have rotate {i j k : G} {s v' w : Multiset G}
      (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
      (hi' : PairWord Y B i s) (hj' : PairWord Y B j v') (hk' : PairWord Y B k w)
      (hm : s + v' + w = triangleWord a y z)
      (hs : i + j + k = l + l + t) (hd : ({i, j, k} : Multiset G) ≠ {l, l, t})
      (h : 2 ≤ s.count a) :
      (∃ i ∈ fibre A B (a + a), ∃ j ∈ fibre A B (a + a),
        i + j = l + l ∧ ¬(i = l ∧ j = l)) ∨
      ∃ i ∈ fibre A B (a + a), i + c₁ + c₂ = l + l + t := by
    have ei := double_of_count hi'.size.le h
    have fi := cell hi hi' ei
    have er : v' + w = ({a, a} : Multiset G) + {y, z} := by
      rw [ei, add_assoc] at hm
      exact add_left_cancel (a := ({a, a} : Multiset G)) hm
    rcases two_pairs hj'.size hk'.size er with ⟨ej, ek⟩ | ⟨ek,
      ej⟩ | ⟨ej, ek⟩ | ⟨ek, ej⟩
    · have := sing hk hk' ek ht
      subst k
      exact .inl ⟨i, fi, j, cell hj hj' ej, add_right_cancel hs, by grind⟩
    · have := sing hj hj' ej ht
      subst j
      rw [add_right_comm] at hs
      exact .inl ⟨i, fi, k, cell hk hk' ek, add_right_cancel hs, by
        rintro ⟨rfl, rfl⟩
        exact hd (by rw [Multiset.insert_eq_cons, Multiset.pair_comm]; rfl)⟩
    · exact .inr ⟨i, fi, by rwa [sing hj hj' ej hc₁, sing hk hk' ek hc₂] at hs⟩
    · exact .inr ⟨i, fi, by rwa [sing hj hj' ej hc₂, sing hk hk' ek hc₁,
        add_right_comm] at hs⟩
  have h : 4 ≤ p.count a + q.count a + r.count a := by
    rw [← Multiset.count_add, ← Multiset.count_add, e, triangleWord, Multiset.count_add,
      Multiset.count_replicate_self]
    omega
  rcases (show 2 ≤ p.count a ∨ 2 ≤ q.count a ∨ 2 ≤ r.count a by omega) with h | h | h
  · exact rotate hx hu hv hp hq hr e hsum hne h
  · exact rotate hu hx hv hq hp hr (by rwa [add_comm q]) (by rwa [add_comm u])
      (by rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_swap]; exact hne) h
  · exact rotate hv hu hx hr hq hp (by rw [← e]; ac_rfl) (by rw [← hsum]; abel)
      (by
        rw [Multiset.insert_eq_cons, Multiset.pair_comm u x, Multiset.insert_eq_cons,
          Multiset.cons_swap v x, ← Multiset.insert_eq_cons v, Multiset.pair_comm v u]
        exact hne) h

lemma triangle_outcome {l c₁ c₂ : G} (hU : Uniform A 3 2)
    (hB_mem : (0 : G) ∈ B) (hs : ∀ x ∈ B, -x ∈ B)
    (hX : X ⊆ Y) (hc : A ⊆ Y + Y + B) (hr : CountRigidity Y Y X (12 • B))
    (ha : a ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hay : a ≠ y) (haz : a ≠ z)
    (hc₁ : fibre A B (a + y) = {c₁}) (hc₂ : fibre A B (a + z) = {c₂})
    (ht : fibre A B (y + z) = {t}) (hl : l ∈ fibre A B (a + a))
    (hbad : ∀ b ∈ Y, ∀ c ∈ Y, (triangleWord a y z).sum - (5 • b +
      c) ∉ (6 : ℕ) • B) :
    (∃ i ∈ fibre A B (a + a), ∃ j ∈ fibre A B (a + a), i + j = l + l ∧
      ¬(i = l ∧ j = l)) ∨
    ∃ i ∈ fibre A B (a + a), i + c₁ + c₂ = l + l + t := by
  obtain ⟨hlA, hel⟩ := mem_fibre.mp hl
  obtain ⟨htA, het⟩ := mem_fibre.mp (show t ∈ fibre A B (y + z) by simp [ht])
  obtain ⟨x, hx, u, hu, v, hv, hsum, hne⟩ := alternative hU hlA htA
  obtain ⟨p, hp⟩ := covers_pair hc hx
  obtain ⟨q, hq⟩ := covers_pair hc hu
  obtain ⟨r, hr'⟩ := covers_pair hc hv
  refine loop_or_cross hc₁ hc₂ ht hx hu hv hp hq hr' ?_ hsum hne
  have three {i j k : G} (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) :
      i + j + k ∈ (3 : ℕ) • B := by
    rw [show 3 = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]
    exact add_mem_add (add_mem_add hi hj) hk
  have he : (triangleWord a y z).sum - (p+q+r).sum ∈ (6 : ℕ) • B := by
    convert sub_error hs (three hp.error hq.error hr'.error) (three hel hel het) using 1
    simp only [triangleWord, Multiset.sum_add, Multiset.sum_replicate, Multiset.insert_eq_cons,
      Multiset.sum_cons, Multiset.sum_singleton]
    rw [show v = l + l + t - (x + u) by rw [← hsum]; abel]
    abel
  have hw : (p+q+r).card = 6 := by simp [hp.size, hq.size, hr'.size]
  have hm : ∀ i ∈ p+q+r, i ∈ Y := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact (Multiset.mem_add.mp hi).elim (hp.letters i) (hq.letters i)
    · exact hr'.letters i hi
  refine (rigid_triangle hX hr ha hy hz hay haz hw hm ?_
    (nsmul_subset_nsmul_of_zero hB_mem (by decide : 6 ≤ 12) he)).symm
  intro b hb
  by_contra! hb'
  obtain ⟨c, hc', e⟩ := fifth_exact hw hm hb'
  exact hbad b hb c hc' (e ▸ he)

/-- At the maximal score, two loop points can sum to twice the tested point only when both are
the tested point. -/
lemma upper_test {l c₁ c₂ : G}
    (hc₁ : c₁ ∈ fibre A B (a + y)) (hc₂ : c₂ ∈ fibre A B (a + z))
    (ht : t ∈ fibre A B (y + z)) (hl : l ∈ fibre A B (a + a))
    (f : G → ℚ) (hf : Set.InjOn f ↑B)
    (hadd : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      a + b + c = x + y + z → f a + f b + f c = f x + f y + f z)
    (hmax : ∀ i ∈ fibre A B (a + a), f (i - (a + a)) ≤ f (l - (a + a)))
    (ho : (∃ i ∈ fibre A B (a + a), ∃ j ∈ fibre A B (a + a),
      i + j = l + l ∧ ¬(i = l ∧ j = l)) ∨
      ∃ i ∈ fibre A B (a + a), i + c₁ + c₂ = l + l + t) :
    f (l - (a + a)) + f (t - (y + z)) ≤ f (c₁ - (a + y)) + f (c₂ - (a + z)) := by
  have el := (mem_fibre.mp hl).2
  have et := (mem_fibre.mp ht).2
  rcases ho with ⟨i, hi, j, hj, eq, hne⟩ | ⟨i, hi, eq⟩
  · have ei := (mem_fibre.mp hi).2
    have ej := (mem_fibre.mp hj).2
    have e := hadd _ ei _ ej _ et _ el _ el _ et (by
      rw [sub_add_sub_comm, sub_add_sub_comm l, eq])
    exfalso
    apply hne
    constructor
    · exact sub_left_injective (hf ei el (by linarith only [e, hmax i hi, hmax j hj]))
    · exact sub_left_injective (hf ej el (by linarith only [e, hmax i hi, hmax j hj]))
  · have e := hadd _ (mem_fibre.mp hi).2 _ (mem_fibre.mp hc₁).2 _ (mem_fibre.mp hc₂).2
      _ el _ el _ et (by rw [show t = i + c₁ + c₂ - (l + l) by rw [eq]; abel]; abel)
    linarith only [e, hmax i hi]

/-- The three singleton off-diagonal points test every point of the loop. Applying the same
bound to the opposite score forces both extrema to agree. -/
lemma bad_triangle (hU : Uniform A 3 2)
    (hB_mem : (0 : G) ∈ B) (hs : ∀ x ∈ B, -x ∈ B)
    (hX : X ⊆ Y) (hc : A ⊆ Y + Y + B) (hr : CountRigidity Y Y X (12 • B))
    (f : G → ℚ) (hf : Set.InjOn f ↑B)
    (hadd : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      a + b + c = x + y + z → f a + f b + f c = f x + f y + f z)
    (ha : a ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hay : a ≠ y) (haz : a ≠ z)
    (hm : 2 ≤ (fibre A B (a + a)).card) (hay' : (fibre A B (a + y)).card = 1)
    (haz' : (fibre A B (a + z)).card = 1) (hyz : (fibre A B (y + z)).card = 1) :
    ∃ b ∈ Y, ∃ c ∈ Y, (triangleWord a y z).sum - (5 • b + c) ∈ (6 : ℕ) • B := by
  by_contra! hbad
  obtain ⟨c₁, e₁⟩ := card_eq_one.mp hay'
  obtain ⟨c₂, e₂⟩ := card_eq_one.mp haz'
  obtain ⟨t, et⟩ := card_eq_one.mp hyz
  have hc₁ : c₁ ∈ fibre A B (a + y) := by simp [e₁]
  have hc₂ : c₂ ∈ fibre A B (a + z) := by simp [e₂]
  have ht : t ∈ fibre A B (y + z) := by simp [et]
  let S := fibre A B (a + a)
  have hn : S.Nonempty := card_pos.mp (Nat.lt_of_succ_le (by exact le_trans (by decide) hm))
  obtain ⟨u, hu, eu⟩ := S.exists_max_image (fun i => f (i - (a + a))) hn
  obtain ⟨v, hv, ev⟩ := S.exists_max_image (fun i => -f (i - (a + a))) hn
  have out {l} (hl : l ∈ S) :=
    triangle_outcome hU hB_mem hs hX hc hr ha hy hz hay haz e₁ e₂ et hl hbad
  have hfst := upper_test hc₁ hc₂ ht hu f hf hadd eu (out hu)
  have hsnd := upper_test hc₁ hc₂ ht hv (fun x => -f x)
    (fun _ hx _ hy' e => hf hx hy' (neg_injective e))
    (fun i hi j hj k hk i' hi' j' hj' k' hk' e => by
      linarith only [hadd _ hi _ hj _ hk _ hi' _ hj' _ hk' e]) ev (out hv)
  have hsmall : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    refine sub_left_injective (hf (mem_fibre.mp hi).2 (mem_fibre.mp hj).2 ?_)
    linarith only [hfst, hsnd, eu i hi, eu j hj, ev i hi, ev j hj]
  exact absurd (hm.trans hsmall) (by decide)

/-- Ordered triples of distinct letters with first coordinate in `M`. -/
def triangles (M X : Finset G) :=
  (M ×ˢ X ×ˢ X).filter fun v => v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2

variable {M D : Finset G}

omit [AddCommGroup G] in
lemma triangle_count (hM : M ⊆ X) :
    (triangles M X).card = M.card * (X.card - 1) * (X.card - 2) := by
  rw [triangles, card_filter, sum_product, mul_assoc]
  apply Eq.trans _ (show (∑ _a ∈ M, (X.card - 1) * (X.card - 2)) =
      M.card * ((X.card - 1) * (X.card - 2)) by simp)
  refine sum_congr rfl fun a ha => ?_
  rw [sum_product]
  have hx := hM ha
  have row : (∑ _y ∈ X.erase a, (X.card - 2)) = (X.card - 1) * (X.card - 2) := by
    simp [card_erase_of_mem hx]
  rw [← row, ← sum_subset (erase_subset a X) (by
    intro y hy hya
    have h : y = a := by by_contra h; exact hya (mem_erase.mpr ⟨h, hy⟩)
    simp [h])]
  refine sum_congr rfl fun y hy => ?_
  rw [← card_filter]
  have h : X.filter (fun z => a ≠ y ∧ a ≠ z ∧ y ≠ z) = (X.erase a).erase y := by
    ext z
    simp only [mem_filter, mem_erase]
    have := (mem_erase.mp hy).1
    grind
  rw [h, card_erase_of_mem hy, card_erase_of_mem hx]
  omega

/-- A pair of output letters determines all three inputs, up to swapping the last two. -/
lemma count_hit (hX : X ⊆ Y) (hr : CountRigidity Y Y X (12 • B))
    (hs : ∀ x ∈ B, -x ∈ B) (hM : M ⊆ X) (S : Finset (G × G × G)) (hS :
      S ⊆ triangles M X)
    (h : ∀ v ∈ S, ∃ b ∈ Y, ∃ c ∈ Y,
      (triangleWord v.1 v.2.1 v.2.2).sum - (5 • b + c) ∈ (6 : ℕ) • B) :
    S.card ≤ 2 * Y.card ^ 2 := by
  classical
  choose! b hb c hc hit using h
  rw [sq, ← card_product]
  refine card_le_mul_card_image_of_maps_to (f := fun v => (b v, c v))
    (fun v hv => mem_product.mpr ⟨hb v hv, hc v hv⟩) _ ?_
  rintro ⟨i, j⟩ _
  let T := S.filter fun v => (b v, c v) = (i, j)
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with he | ⟨⟨a, y, z⟩, hm⟩
  · simp [he]
  have info {a y z} (hv : (a, y, z) ∈ T) :
      a ∈ X ∧ y ∈ X ∧ z ∈ X ∧ a ≠ y ∧ a ≠ z ∧
      (triangleWord a y z).sum - (5 • i + j) ∈ (6 : ℕ) • B := by
    obtain ⟨hv', hv''⟩ := mem_filter.mp hv
    obtain ⟨hp, hay, haz, _⟩ := mem_filter.mp (hS hv')
    obtain ⟨ha, hyz⟩ := mem_product.mp hp
    exact ⟨hM ha, (mem_product.mp hyz).1, (mem_product.mp hyz).2, hay, haz, by
      simpa [(Prod.mk.inj hv'').1, (Prod.mk.inj hv'').2] using hit _ hv'⟩
  obtain ⟨ha, hy, hz, hay, haz, hfst⟩ := info hm
  have sub : T ⊆ {(a, y, z), (a, z, y)} := by
    rintro ⟨d, e, f⟩ hdef
    obtain ⟨hd, he, hf, hde, hdf, hsnd⟩ := info hdef
    have err := sub_error hs hfst hsnd
    rw [sub_sub_sub_cancel_right] at err
    have eq := rigid_triangle hX hr ha hy hz hay haz (p := triangleWord d e f)
      (by simp [triangleWord]) (by simp [triangleWord, hX hd, hX he, hX hf])
      (fun x _ => word_four hde hdf x) err
    obtain ⟨rfl, h'⟩ := triangle_eq hay haz eq
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  exact (card_le_card sub).trans (card_le_two)

lemma count_exceptions (hX : X ⊆ Y) (hr : CountRigidity Y Y X (12 • B))
    (hs : ∀ x ∈ B, -x ∈ B) (hM : M ⊆ X) (D : Finset (G × G))
    (h : ∀ a ∈ M, ∀ y ∈ X, ∀ z ∈ X, a ≠ y → a ≠ z → y ≠ z →
      (a, y) ∉ D → (a, z) ∉ D → (y, z) ∉ D →
      ∃ b ∈ Y, ∃ c ∈ Y, (triangleWord a y z).sum - (5 • b + c) ∈ (6 : ℕ) • B) :
    (triangles M X).card ≤ 2 * Y.card ^ 2 + 3 * X.card * D.card := by
  classical
  let U := X ×ˢ D
  let R := U.image (fun p => (p.2.1, p.2.2, p.1)) ∪
    U.image (fun p => (p.2.1, p.1, p.2.2)) ∪ U
  have hr' : R.card ≤ 3 * X.card * D.card := by
    have hcardR_le : R.card ≤ U.card + U.card + U.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _)
    rw [show U.card = X.card * D.card from card_product X D] at hcardR_le
    exact hcardR_le.trans (by apply le_of_eq; ring)
  have hcard_le : (triangles M X \ R).card ≤ 2 * Y.card ^ 2 := by
    apply count_hit hX hr hs hM _ sdiff_subset
    rintro ⟨a, y, z⟩ hv
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
    obtain ⟨hp, hay, haz, hyz⟩ := mem_filter.mp hv
    obtain ⟨ha, hp'⟩ := mem_product.mp hp
    obtain ⟨hy, hz⟩ := mem_product.mp hp'
    apply h a ha y hy z hz hay haz hyz
    · exact fun e => hn (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨(z, a, y), mem_product.mpr ⟨hz, e⟩, rfl⟩)))
    · exact fun e => hn (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨(y, a, z), mem_product.mpr ⟨hy, e⟩, rfl⟩)))
    · exact fun e => hn (mem_union_right _ (mem_product.mpr ⟨hM ha, e⟩))
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hcard_le hr')

lemma pair_unique (hB_mem : (0 : G) ∈ B) (hs : ∀ x ∈ B, -x ∈ B)
    (hX : X ⊆ Y) (hr : CountRigidity Y Y X (12 • B))
    {x' y' : G} (hx : x ∈ X) (hy : y ∈ X) (hx' : x' ∈ X) (hy' : y' ∈ X)
    (ha : a ∈ fibre A B (x + y)) (ha' : a ∈ fibre A B (x' + y')) :
    x = x' ∧ y = y' ∨ x = y' ∧ y = x' := by
  apply pair_alternatives
  apply word_le (X := X) (by simp [hx, hy]) _ (by simp)
  have e := sub_error hs (m := 1) (n := 1)
    (by simpa using (mem_fibre.mp ha').2 : a - (x' + y') ∈ (1 : ℕ) • B)
    (by simpa using (mem_fibre.mp ha).2 : a - (x + y) ∈ (1 : ℕ) • B)
  rw [sub_sub_sub_cancel_left] at e
  apply hr _ _ (by simp) (by simp) (by simp [hX hx, hX hy]) (by simp [hX hx', hX hy'])
  · simpa using nsmul_subset_nsmul_of_zero hB_mem (show 1 + 1 ≤ (12 : ℕ) by decide) e
  · intro t _
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    grind

lemma fibre_sum_le (hB_mem : (0 : G) ∈ B) (hs : ∀ x ∈ B, -x ∈ B)
    (hX : X ⊆ Y) (hr : CountRigidity Y Y X (12 • B)) :
    ∑ p ∈ X ×ˢ X, (fibre A B (p.1+p.2)).card ≤ 2 * A.card := by
  have eq (p : G × G) : (fibre A B (p.1+p.2)).card =
      ∑ a ∈ A, if a ∈ fibre A B (p.1+p.2) then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext a
    simp [mem_fibre]
  simp_rw [eq]
  rw [sum_comm, mul_comm]
  refine sum_le_card_nsmul _ _ 2 ?_
  intro a _
  rw [sum_boole, Nat.cast_id]
  set U := (X ×ˢ X).filter fun p => a ∈ fibre A B (p.1 + p.2)
  obtain h | ⟨⟨x, y⟩, hp⟩ := U.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨hm, ha⟩ := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp hm
  refine le_trans (card_le_card (t := {(x, y), (y, x)}) ?_) card_le_two
  rintro ⟨x', y'⟩ hp'
  obtain ⟨hm', ha'⟩ := mem_filter.mp hp'
  obtain ⟨hx', hy'⟩ := mem_product.mp hm'
  rcases pair_unique hB_mem hs hX hr hx hy hx' hy' ha ha' with ⟨rfl,
    rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma defect_bound (hB_mem : (0 : G) ∈ B) (hs : ∀ x ∈ B, -x ∈ B)
    (hX : X ⊆ Y) (hr : CountRigidity Y Y X (12 • B)) :
    ((X ×ˢ X).filter fun p => p.1 ≠ p.2 ∧ (fibre A B (p.1+p.2)).card ≠ 1).card +
      3 * ∑ x ∈ X, (occupied A B X x).card ≤ 2 * A.card + 2 * X.card ^ 2 := by
  let δ (p : G × G) : Prop := p.1 ≠ p.2 ∧ (fibre A B (p.1+p.2)).card ≠ 1
  let T (p : G × G) := fibre A B (p.1+p.2)
  let : DecidablePred δ := fun p => by unfold δ; infer_instance
  have h (p : G × G) : (if δ p then 1 else 0) + 3 * (if (T p).Nonempty then 1 else 0)
      ≤ (T p).card + 2 := by
    change (if p.1 ≠ p.2 ∧ (T p).card ≠ 1 then 1 else 0) + _ ≤ _
    have := card_pos (s := T p)
    split_ifs <;> grind
  have hd := sum_le_sum (s := X ×ˢ X) (fun p _ => h p)
  rw [sum_add_distrib, sum_boole, Nat.cast_id, ← mul_sum, sum_add_distrib, sum_const,
      smul_eq_mul, card_product, mul_comm _ 2, ← sq, sum_product X X (fun p =>
        if (T p).Nonempty then 1 else 0)] at hd
  simp_rw [sum_boole, Nat.cast_id] at hd
  exact hd.trans (Nat.add_le_add_right (fibre_sum_le hB_mem hs hX hr) _)

end TripleSums
