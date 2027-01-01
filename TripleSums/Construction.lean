/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.ClosedBoxes
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

/-!
The quinary construction of Section 2 gives the upper bound. An embedding of a cyclic group of
prime order transfers the construction to the given finite abelian group.
-/

@[expose] public section

namespace TripleSums

open Filter Finset Real
open scoped Pointwise

/-! ### Prime cyclic subgroup embedding and image uniformity -/

/-- A prime divisor `p` of `Nat.card G` yields an injective additive homomorphism `ZMod p →+
G`. -/
lemma prime_embedding (G : Type*) [AddCommGroup G] [Finite G] (p : ℕ)
    (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ f : ZMod p →+ G, Function.Injective f := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' p hd
  let S := AddSubgroup.zmultiples g
  have hcount : p = Nat.card S := hg.symm.trans (Nat.card_zmultiples g).symm
  let eqv : ZMod p ≃+ S :=
    (ZMod.ringEquivCongr hcount).toAddEquiv.trans (zmodAddCyclicAddEquiv (G := S) inferInstance)
  refine ⟨S.subtype.comp eqv.toAddMonoidHom, fun x y he => eqv.injective (Subtype.ext he)⟩

/-- Additive homomorphisms commute with pointwise finset addition. -/
private lemma image_add_eq {G H : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] (f : G →+ H) (A B : Finset G) :
    (A + B).image f = A.image f + B.image f := by
  ext y
  simp only [Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (map_add f a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add f a b⟩

/-- An injective additive homomorphism preserves `(h, k)`-uniformity. -/
lemma uniform_image {G H : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H]
    (f : G →+ H) (hf : Function.Injective f) {A : Finset G} {h k : ℕ}
    (hunif : Uniform A h k) : Uniform (A.image f) h k := by
  intro x hx
  have himg : ∀ n : ℕ, (n • A).image f = n • (A.image f) := by
    intro n
    induction n with
    | zero => ext y; simp [Finset.mem_zero]
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul, image_add_eq, ih]
  rw [← himg h] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨W, hW, hgood⟩ := hunif y hy
  refine ⟨W.image (Multiset.map f), ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ (Multiset.map_injective hf)]
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hc, hsub, rfl⟩ := hgood t ht
  refine ⟨by rwa [Multiset.card_map], ?_, (map_multiset_sum f t).symm⟩
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
  exact Finset.mem_image_of_mem f (hsub a ha)

/-! ### Abstract triple replacement in a full square `C + C` -/

section TripleSquare

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {K C : Finset G}

/-- A rewrite of `5 x` can avoid any prescribed first summand as well as `x` itself. -/
private def HasQuinaryRewrite (K C : Finset G) (x : G) : Prop :=
  ∀ f : G, ∃ u ∈ K, ∃ v ∈ K, ∃ w ∈ C, ∃ t ∈ K,
    x + x + x + x + x = u + v + w + t + t ∧ u ≠ x ∧ u ≠ f

/-- A pair `(x, y)` has an alternative representation in `A`. -/
private def AlternativePair (A : Finset G) (x y : G) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, x + y = u + v ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))

/-- A multiset `s` admits a distinct equal-sum multiset of the same cardinality in `A`. -/
private def HasReplacement (A : Finset G) (s : Multiset G) : Prop :=
  ∃ t : Multiset G, t.card = s.card ∧ (∀ u ∈ t, u ∈ A) ∧ t.sum = s.sum ∧ t ≠ s

omit [AddCommGroup G] [DecidableEq G] in
private lemma cons_cons_ne {x y u v : G} (s : Multiset G)
    (hne : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) :
    u ::ₘ v ::ₘ s ≠ x ::ₘ y ::ₘ s := by
  classical
  intro heq
  have hu_eq : ({u, v} : Multiset G) = {x, y} := by
    have hadd : ({u, v} : Multiset G) + s = {x, y} + s := by
      simpa [Multiset.cons_add] using heq
    exact add_right_cancel hadd
  have hu : u ∈ ({x, y} : Multiset G) := hu_eq ▸ by simp
  rcases Multiset.mem_cons.mp hu with rfl | hu
  · have hv : ({v} : Multiset G) = {y} := by
      simpa using congrArg (Multiset.erase · u) hu_eq
    exact hne (Or.inl ⟨rfl, (Multiset.singleton_inj.mp hv).symm⟩)
  · have hux : u = y := Multiset.mem_singleton.mp hu
    subst hux
    have heq_right' : ({u, v} : Multiset G) = {u, x} := by
      rw [hu_eq]
      exact Multiset.cons_swap x u 0
    have hv : ({v} : Multiset G) = {x} := by
      simpa using congrArg (Multiset.erase · u) heq_right'
    exact hne (Or.inr ⟨(Multiset.singleton_inj.mp hv).symm, rfl⟩)

private lemma rigid {a b c d : G}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (h : ¬ AlternativePair (C + C) (a + b) (c + d)) :
    (a = b ∧ (a = c ∨ a = d)) ∨ (c = d ∧ (a = c ∨ b = c)) := by
  have hi : b = c ∨ a = d := by
    by_contra hfail
    push Not at hfail
    apply h
    refine ⟨a + c, Finset.add_mem_add ha hc, b + d, Finset.add_mem_add hb hd, by abel, ?_⟩
    rintro (⟨he, _⟩ | ⟨he, _⟩)
    · exact hfail.1 (add_left_cancel he)
    · exact hfail.2 (add_right_cancel (he.trans (add_comm b d)))
  have hj : b = d ∨ a = c := by
    by_contra hfail
    push Not at hfail
    apply h
    refine ⟨a + d, Finset.add_mem_add ha hd, b + c, Finset.add_mem_add hb hc, by abel, ?_⟩
    rintro (⟨he, _⟩ | ⟨he, _⟩)
    · exact hfail.1 (add_left_cancel he)
    · exact hfail.2 (add_right_cancel (he.trans (add_comm b c)))
  grind

omit [DecidableEq G] in
private lemma move_pair {A : Finset G} {x y z : G} (h : AlternativePair A x y) (hz : z ∈ A) :
    HasReplacement A {x, y, z} := by
  obtain ⟨u, hu, v, hv, heq, hne⟩ := h
  refine ⟨{u, v, z}, by simp, by simp [hu, hv, hz], ?_, cons_cons_ne {z} hne⟩
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
  have := congrArg (· + z) heq.symm
  simpa [add_assoc] using this

private lemma move_five {x y : G} (h : HasQuinaryRewrite K C x) (hKC : K ⊆ C) (hy : y ∈ C) :
    HasReplacement (C + C) {x + x, x + x, x + y} := by
  obtain ⟨u, hu, v, hv, w, hw, t, ht, heq, hne, havoid⟩ := h (x + x - y)
  have hun : u + y ≠ x + x := fun he => havoid (eq_sub_of_add_eq he)
  have huy : u + y ≠ x + y := fun he => hne (add_right_cancel he)
  refine ⟨{u + y, v + w, t + t}, by simp, ?_, ?_, ?_⟩
  · have ha := Finset.add_mem_add (hKC hu) hy
    have hb := Finset.add_mem_add (hKC hv) hw
    have hc := Finset.add_mem_add (hKC ht) (hKC ht)
    simp [ha, hb, hc]
  · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    calc (u + y) + ((v + w) + (t + t))
        = (u + v + w + t + t) + y := by abel
      _ = (x + x + x + x + x) + y := by rw [← heq]
      _ = (x + x) + ((x + x) + (x + y)) := by abel
  · intro he
    have hbad : u + y ∈ ({x + x, x + x, x + y} : Multiset G) := by rw [← he]; simp
    simp [hun, huy] at hbad

private lemma replace_triple {x y z : G} (hKC : K ⊆ C)
    (hgood : ∀ a ∈ C, HasQuinaryRewrite K C a)
    (hx : x ∈ C + C) (hy : y ∈ C + C) (hz : z ∈ C + C) :
    HasReplacement (C + C) {x, y, z} := by
  have hswap (a b c : G) : ({a, b, c} : Multiset G) = {a, c, b} := by
    change a ::ₘ b ::ₘ c ::ₘ 0 = a ::ₘ c ::ₘ b ::ₘ 0
    rw [Multiset.cons_swap b c]
  have hrot (a b c : G) : ({a, b, c} : Multiset G) = {b, c, a} :=
    (Multiset.cons_swap a b {c}).trans (hswap b a c)
  by_cases hxy : AlternativePair (C + C) x y
  · exact move_pair hxy hz
  by_cases hxz : AlternativePair (C + C) x z
  · rw [hswap]; exact move_pair hxz hy
  by_cases hyz : AlternativePair (C + C) y z
  · rw [hrot]; exact move_pair hyz hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp hy
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.mp hz
  have hp := rigid ha hb hc hd hxy
  have hq := rigid ha hb he hf hxz
  have hr := rigid hc hd he hf hyz
  have hcases : (a = b ∧ a = c ∧ a = d ∧ (a = e ∨ a = f)) ∨
      (a = b ∧ a = e ∧ a = f ∧ (a = c ∨ a = d)) ∨
      (c = d ∧ c = e ∧ c = f ∧ (c = a ∨ c = b)) := by grind
  rcases hcases with ⟨hab, hac, had, hef⟩ | ⟨hab, hae, haf, hcd⟩ | ⟨hcd, hce, hcf, hab⟩
  · rw [← hab, ← hac, ← had]
    rcases hef with rfl | rfl
    · exact move_five (hgood a ha) hKC hf
    · rw [add_comm e]; exact move_five (hgood a ha) hKC he
  · rw [hswap, ← hab, ← hae, ← haf]
    rcases hcd with rfl | rfl
    · exact move_five (hgood a ha) hKC hd
    · rw [add_comm c]; exact move_five (hgood a ha) hKC hc
  · rw [hrot, ← hcd, ← hce, ← hcf]
    rcases hab with rfl | rfl
    · exact move_five (hgood c hc) hKC hb
    · rw [add_comm a]; exact move_five (hgood c hc) hKC ha

/-- Quinary rewrites for every seed letter make the square of the seed uniform. -/
private lemma uniform_square_of_quinary_rewrites (hKC : K ⊆ C)
    (hgood : ∀ a ∈ C, HasQuinaryRewrite K C a) :
    Uniform (C + C) 3 2 := by
  intro t ht
  rw [show (3 : ℕ) • (C + C) = (C + C) + ((C + C) + (C + C)) by
    rw [succ_nsmul', succ_nsmul', one_nsmul]] at ht
  obtain ⟨x, hx, u, hu, rfl⟩ := Finset.mem_add.mp ht
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hu
  obtain ⟨s, hs_card, hs_sub, hs_sum, hs_ne⟩ := replace_triple hKC hgood hx hy hz
  refine ⟨{s, {x, y, z}}, by rw [Finset.card_pair hs_ne], ?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact ⟨by simpa using hs_card, hs_sub, by simpa [add_assoc] using hs_sum⟩
  · rw [Finset.mem_singleton.mp hv]
    exact ⟨by simp, by simp [hx, hy, hz], by simp⟩

end TripleSquare

/-! ### Base-5 construction in `ZMod p` -/

section BaseFive

private def quotient (p i : ℕ) : ℤ := (p / 5 ^ i : ℕ)
private def lowerDigit (p i : ℕ) : ℤ := -quotient p i
private def diffDigit (p k i : ℕ) : ℤ := quotient p i - quotient p (i + (k - 1))

private lemma cast_ne {p : ℕ} {a b : ℤ} (hlo : -(p : ℤ) < a - b) (hhi : a - b < p)
    (hne : a ≠ b) : (a : ZMod p) ≠ (b : ZMod p) := by
  intro heq
  have hdvd : (p : ℤ) ∣ a - b := by
    have ha_eq : ((a - b : ℤ) : ZMod p) = 0 := by
      push_cast
      exact sub_eq_zero.mpr heq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mp ha_eq
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m ≠ 0 := fun h => hne (sub_eq_zero.mp (by simp [hm, h]))
  rcases lt_or_gt_of_ne hm0 with hneg | hpos
  · have : m ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ m := by omega
    nlinarith

private lemma digit_bounds (p i : ℕ) :
    0 ≤ quotient p i - 5 * quotient p (i + 1) ∧
      quotient p i - 5 * quotient p (i + 1) ≤ 4 := by
  have hmod_lt_left := Nat.mod_lt (p / 5 ^ i) (by decide : 0 < 5)
  have hright := Nat.mod_add_div (p / 5 ^ i) 5
  simp only [quotient, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

private lemma consecutive_bounds (p k i : ℕ) :
    -4 ≤ 5 * diffDigit p k (i + 1) - diffDigit p k i ∧
      5 * diffDigit p k (i + 1) - diffDigit p k i ≤ 4 := by
  have ha := digit_bounds p i
  have hb := digit_bounds p (i + (k - 1))
  simp only [diffDigit, show i + 1 + (k - 1) = i + (k - 1) + 1 by omega]
  omega

private lemma jump_bounds (p i : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ 5 * lowerDigit p (i + k) - (lowerDigit p i + diffDigit p k i) ∧
      5 * lowerDigit p (i + k) - (lowerDigit p i + diffDigit p k i) ≤ 4 := by
  have h := digit_bounds p (i + (k - 1))
  simp only [lowerDigit, diffDigit, show i + k = i + (k - 1) + 1 by omega]
  omega

private lemma end_bounds {p N k : ℕ} (hn : Nat.log 5 p = N + 2) (hp : 0 < p) (hk : 2 ≤ k) :
    (-124 ≤ lowerDigit p N ∧ lowerDigit p N ≤ -25) ∧
      20 ≤ diffDigit p k N ∧ diffDigit p k N ≤ 124 := by
  have hlo : 25 * 5 ^ N ≤ p := by
    simpa [hn, pow_add, mul_comm] using Nat.pow_log_le_self 5 hp.ne'
  have hhi : p < 125 * 5 ^ N := by
    rw [mul_comm, show 125 = 5 ^ 3 by decide, ← pow_add,
      ← show (N + 2).succ = N + 3 by omega, ← hn]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 5) p
  have ha : 25 ≤ p / 5 ^ N := (Nat.le_div_iff_mul_le (by positivity)).mpr hlo
  have hb : p / 5 ^ N < 125 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hhi
  have hc : p / 5 ^ (N + (k - 1)) ≤ p / 5 ^ (N + 1) :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)
  have hd := (digit_bounds p N).1
  have he : 0 ≤ ((p / 5 ^ (N + (k - 1)) : ℕ) : ℤ) := Int.natCast_nonneg _
  simp only [lowerDigit, diffDigit, quotient] at hd ⊢
  omega

/-- The shared core of the base-5 construction. -/
private def core (p N k : ℕ) : Finset (ZMod p) :=
  ((Finset.range k).image fun j => (lowerDigit p j : ZMod p)) ∪
  ((Finset.range (N / k + 1)).image fun j => (lowerDigit p (N % k + j * k) : ZMod p)) ∪
  ((Finset.Icc (lowerDigit p N) (diffDigit p k N)).image fun z : ℤ => (z : ZMod p))

/-- The base-5 seed `C` whose square `C + C` is `(3, 2)`-uniform. -/
private def seed (p N k : ℕ) : Finset (ZMod p) :=
  core p N k ∪ ((Finset.range (N + 1)).image fun i => (diffDigit p k i : ZMod p))

/-- The first `k` lower digits belong to the core. -/
private lemma lowerDigit_mem_core {p N k j : ℕ} (hj : j < k) :
    (lowerDigit p j : ZMod p) ∈ core p N k :=
  Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))

private lemma core_jump {p N k a : ℕ} (ha : a ≤ N / k) :
    (lowerDigit p (N % k + a * k) : ZMod p) ∈ core p N k :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩))

private lemma core_interval {p N k : ℕ} {z : ℤ}
    (hlo : lowerDigit p N ≤ z) (hhi : z ≤ diffDigit p k N) :
    (z : ZMod p) ∈ core p N k :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, rfl⟩)

/-- Every difference digit up to index `N` belongs to the seed. -/
private lemma diffDigit_mem_seed {p N k i : ℕ} (hi : i ≤ N) :
    (diffDigit p k i : ZMod p) ∈ seed p N k :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

/-- The seed contains the first `k` lower digits. -/
private lemma lowerDigit_mem_seed {p N k j : ℕ} (hj : j < k) :
    (lowerDigit p j : ZMod p) ∈ seed p N k :=
  Finset.mem_union_left _ (lowerDigit_mem_core hj)

private lemma mem_interval {p N k : ℕ} {z : ℤ}
    (hlo : lowerDigit p N ≤ z) (hhi : z ≤ diffDigit p k N) :
    (z : ZMod p) ∈ seed p N k :=
  Finset.mem_union_left _ (core_interval hlo hhi)

/-- Every interior point of the seed interval admits a quinary rewrite. -/
private lemma quinary_rewrite_interior {p N k : ℕ} (hp : 3 ≤ p) (z : ℤ)
    (hl : lowerDigit p N < z) (hr : z < diffDigit p k N) :
    HasQuinaryRewrite (core p N k) (seed p N k) (z : ZMod p) := by
  intro f
  have hp' : (3 : ℤ) ≤ p := by exact_mod_cast hp
  have hne1 : ((z + 1 : ℤ) : ZMod p) ≠ (z : ZMod p) := cast_ne (by omega) (by omega) (by omega)
  have hne2 : ((z - 1 : ℤ) : ZMod p) ≠ (z : ZMod p) := cast_ne (by omega) (by omega) (by omega)
  have hne3 : ((z - 1 : ℤ) : ZMod p) ≠ ((z + 1 : ℤ) : ZMod p) :=
    cast_ne (by omega) (by omega) (by omega)
  have hsum : (z : ZMod p) + z + z =
      ((z + 1 : ℤ) : ZMod p) + ((z - 1 : ℤ) : ZMod p) + (z : ZMod p) := by
    push_cast; ring
  have hmem : (z : ZMod p) ∈ core p N k := core_interval hl.le hr.le
  by_cases hf : ((z + 1 : ℤ) : ZMod p) = f
  · refine ⟨((z - 1 : ℤ) : ZMod p), core_interval (by omega) (by omega),
      ((z + 1 : ℤ) : ZMod p), core_interval (by omega) (by omega), z,
      mem_interval hl.le hr.le, z, hmem, by rw [hsum]; abel, hne2, ?_⟩
    rw [← hf]; exact hne3
  · exact ⟨((z + 1 : ℤ) : ZMod p), core_interval (by omega) (by omega),
      ((z - 1 : ℤ) : ZMod p), core_interval (by omega) (by omega), z,
      mem_interval hl.le hr.le, z, hmem, by rw [hsum], hne1, hf⟩

/-- A seed letter within eight units of `5 x` gives a rewrite of `5 x`. -/
private lemma quinary_rewrite_digit {p N k : ℕ} (hp : 3 ≤ p)
    (hb : lowerDigit p N ≤ -25 ∧ 20 ≤ diffDigit p k N)
    {x a : ZMod p} (ha : a ∈ seed p N k) (D : ℤ) (hD1 : -8 ≤ D) (hD2 : D ≤ 8)
    (he : x + x + x + x + x = a + (D : ZMod p)) :
    HasQuinaryRewrite (core p N k) (seed p N k) x := by
  intro f
  have hp' : (3 : ℤ) ≤ p := by exact_mod_cast hp
  have hm1 : ((-1 : ℤ) : ZMod p) ≠ ((0 : ℤ) : ZMod p) :=
    cast_ne (by omega) (by omega) (by omega)
  have hm2 : ((1 : ℤ) : ZMod p) ≠ ((0 : ℤ) : ZMod p) :=
    cast_ne (by omega) (by omega) (by omega)
  have hm3 : ((-1 : ℤ) : ZMod p) ≠ ((1 : ℤ) : ZMod p) :=
    cast_ne (by omega) (by omega) (by omega)
  have hkey : ∀ e : ℤ, -1 ≤ e → e ≤ 1 → (e : ZMod p) ≠ x → (e : ZMod p) ≠ f →
      ∃ u ∈ core p N k, ∃ v ∈ core p N k, ∃ w ∈ seed p N k, ∃ t ∈ core p N k,
        x + x + x + x + x = u + v + w + t + t ∧ u ≠ x ∧ u ≠ f := by
    intro e hleft hright hx hf
    refine ⟨e, core_interval (by omega) (by omega), ((D - e : ℤ) : ZMod p),
      core_interval (by omega) (by omega), a, ha, ((0 : ℤ) : ZMod p),
      core_interval (by omega) (by omega), ?_, hx, hf⟩
    rw [he]; push_cast; ring
  by_cases c1 : ((-1 : ℤ) : ZMod p) ≠ x ∧ ((-1 : ℤ) : ZMod p) ≠ f
  · exact hkey (-1) le_rfl (by norm_num) c1.1 c1.2
  by_cases c2 : ((0 : ℤ) : ZMod p) ≠ x ∧ ((0 : ℤ) : ZMod p) ≠ f
  · exact hkey 0 (by norm_num) (by norm_num) c2.1 c2.2
  refine hkey 1 (by norm_num) le_rfl ?_ ?_
  · intro h1x
    have e1 : ((-1 : ℤ) : ZMod p) = f := by
      by_contra hne; exact c1 ⟨fun h => hm3 (h.trans h1x.symm), hne⟩
    have e2 : ((0 : ℤ) : ZMod p) = f := by
      by_contra hne; exact c2 ⟨fun h => hm2 (h1x.trans h.symm), hne⟩
    exact hm1 (e1.trans e2.symm)
  · intro h1f
    have e1 : ((-1 : ℤ) : ZMod p) = x := by
      by_contra hne; exact c1 ⟨hne, fun h => hm3 (h.trans h1f.symm)⟩
    have e2 : ((0 : ℤ) : ZMod p) = x := by
      by_contra hne; exact c2 ⟨hne, fun h => hm2 (h1f.trans h.symm)⟩
    exact hm1 (e1.trans e2.symm)

/-- Shifting the index by a positive step changes the lower digit in the stated range. -/
private lemma lowerDigit_ne_shift {p N j k : ℕ} (hn : Nat.log 5 p = N + 2) (hp : 0 < p)
    (hk : 1 ≤ k) (hjk : j + k ≤ N) :
    (lowerDigit p j : ZMod p) ≠ (lowerDigit p (j + k) : ZMod p) := by
  let Q (i : ℕ) := p / 5 ^ i
  have hstep (i l : ℕ) (hle : i ≤ l) : Q l ≤ Q i :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hle) (by positivity)
  have hup : Q j ≤ p := Nat.div_le_self _ _
  have hpos : 0 < Q (j + k) := by
    have hexp : 5 ^ (j + k) ≤ 5 ^ (Nat.log 5 p) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.div_pos (hexp.trans (Nat.pow_log_le_self 5 hp.ne')) (by positivity)
  have hdesc := hstep (j + 1) (j + k) (by omega)
  have hd := (digit_bounds p j).1
  change 0 ≤ (Q j : ℤ) - 5 * (Q (j + 1) : ℤ) at hd
  have hlt : Q (j + k) < Q j := by omega
  apply cast_ne
  all_goals simp only [lowerDigit, quotient]
  all_goals dsimp [Q] at hup hpos hlt
  all_goals omega

/-- A lower digit reached by a step of size `k` admits a quinary rewrite. -/
private lemma quinary_rewrite_jump {p N k a : ℕ} (hn : Nat.log 5 p = N + 2) (hp : 3 ≤ p)
    (hk : 2 ≤ k)
    (ha : a + 1 ≤ N / k) :
    HasQuinaryRewrite (core p N k) (seed p N k) (lowerDigit p (N % k + (a + 1) * k) : ZMod p) := by
  have hjN : N % k + a * k + k ≤ N := by
    have := Nat.mod_add_div' N k
    have := Nat.mul_le_mul_right k ha
    rw [Nat.succ_mul] at this
    omega
  have he : N % k + (a + 1) * k = (N % k + a * k) + k := by rw [Nat.succ_mul]; omega
  rw [he]
  have hb := end_bounds hn (by omega) hk
  have hJ := jump_bounds p (N % k + a * k) hk
  have hYmem : (lowerDigit p (N % k + a * k) : ZMod p) ∈ core p N k := core_jump (by omega)
  have hRmem : (diffDigit p k (N % k + a * k) : ZMod p) ∈ seed p N k :=
    diffDigit_mem_seed (by omega)
  have hYx : (lowerDigit p (N % k + a * k) : ZMod p) ≠ lowerDigit p (N % k + a * k + k) :=
    lowerDigit_ne_shift hn (by omega) (by omega) hjN
  generalize hjdef : N % k + a * k = j at hJ hYmem hRmem hYx hjN
  set d := 5 * lowerDigit p (j + k) - (lowerDigit p j + diffDigit p k j) with hd
  have hdmem : (d : ZMod p) ∈ core p N k := core_interval (by omega) (by omega)
  have hsum : (lowerDigit p (j + k) : ZMod p) + lowerDigit p (j + k) + lowerDigit p (j + k) +
      lowerDigit p (j + k) + lowerDigit p (j + k) =
      (lowerDigit p j : ZMod p) + (d : ZMod p) + (diffDigit p k j : ZMod p) := by
    have hlowerDigit_eq : (5 * lowerDigit p (j + k) : ℤ) = lowerDigit p j + d +
      diffDigit p k j := by
      rw [hd]; ring
    have hcongr := congrArg (Int.cast : ℤ → ZMod p) hlowerDigit_eq
    push_cast at hcongr
    linear_combination hcongr
  have hz : ((0 : ℤ) : ZMod p) ∈ core p N k := core_interval (by omega) (by omega)
  intro f
  by_cases c1 : (lowerDigit p j : ZMod p) = f
  · by_cases c2 : (d : ZMod p) = lowerDigit p (j + k)
    · rw [← c2]
      exact quinary_rewrite_interior hp d (by omega) (by omega) f
    · by_cases c3 : (d : ZMod p) = f
      · refine quinary_rewrite_digit hp ⟨hb.1.2, hb.2.1⟩ hRmem (2 * d)
          (by omega) (by omega) ?_ f
        rw [hsum, c1.trans c3.symm]; push_cast; ring
      · exact ⟨d, hdmem, lowerDigit p j, hYmem, diffDigit p k j,
          hRmem, _, hz, by rw [hsum]; push_cast; ring, c2, c3⟩
  · exact ⟨lowerDigit p j, hYmem, d, hdmem, diffDigit p k j, hRmem,
      _, hz, by simpa using hsum, hYx, c1⟩

/-- Every seed letter admits a quinary rewrite. -/
private lemma quinary_rewrite_seed {p N k : ℕ} (hn : Nat.log 5 p = N + 2) (hp : 3 ≤ p)
    (hk : 2 ≤ k) :
    ∀ x ∈ seed p N k, HasQuinaryRewrite (core p N k) (seed p N k) x := by
  have hb := end_bounds hn (by omega) hk
  have hb' : lowerDigit p N ≤ -25 ∧ 20 ≤ diffDigit p k N := ⟨hb.1.2, hb.2.1⟩
  have hY : ∀ j < k, HasQuinaryRewrite (core p N k) (seed p N k) (lowerDigit p j : ZMod p) := by
    rintro (_ | j) hj
    · have e : (lowerDigit p 0 : ZMod p) = ((0 : ℤ) : ZMod p) := by
        simp [lowerDigit, quotient]
      rw [e]
      exact quinary_rewrite_interior hp 0 (by omega) (by omega)
    · refine quinary_rewrite_digit hp hb' (lowerDigit_mem_seed (by omega : j < k))
        (5 * lowerDigit p (j + 1) - lowerDigit p j)
        (by have := digit_bounds p j; unfold lowerDigit; omega)
        (by have := digit_bounds p j; unfold lowerDigit; omega) ?_
      push_cast; ring
  have hR : ∀ i ≤ N,
      HasQuinaryRewrite (core p N k) (seed p N k) (diffDigit p k i : ZMod p) := by
    rintro (_ | i) hi
    · have e : (diffDigit p k 0 : ZMod p) = lowerDigit p (k - 1) := by
        simp [diffDigit, lowerDigit, quotient]
      rw [e]
      exact hY _ (by omega)
    · refine quinary_rewrite_digit hp hb' (diffDigit_mem_seed (by omega : i ≤ N))
        (5 * diffDigit p k (i + 1) - diffDigit p k i)
        (by have := consecutive_bounds p k i; omega)
        (by have := consecutive_bounds p k i; omega) ?_
      push_cast; ring
  have hJ (a : ℕ) (ha : a ≤ N / k) :
      HasQuinaryRewrite (core p N k) (seed p N k) (lowerDigit p (N % k + a * k) : ZMod p) := by
    cases a with
    | zero => simpa using hY (N % k) (Nat.mod_lt N (by omega : 0 < k))
    | succ a => exact quinary_rewrite_jump hn hp hk ha
  have hin (z : ℤ) (hlo : lowerDigit p N ≤ z) (hhi : z ≤ diffDigit p k N) :
      HasQuinaryRewrite (core p N k) (seed p N k) (z : ZMod p) := by
    by_cases hl : z = lowerDigit p N
    · subst z
      have hat := hJ (N / k) le_rfl
      rwa [Nat.mod_add_div'] at hat
    by_cases hu : z = diffDigit p k N
    · exact hu.symm ▸ hR N le_rfl
    exact quinary_rewrite_interior hp z (lt_of_le_of_ne hlo (Ne.symm hl)) (lt_of_le_of_ne hhi hu)
  intro x hx
  rcases Finset.mem_union.mp hx with hc | hr
  · simp only [core, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hc
    rcases hc with (⟨j, hj, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨z, ⟨zl, zu⟩, rfl⟩
    · exact hY j hj
    · exact hJ a (by omega)
    · exact hin z zl zu
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact hR i (by have := Finset.mem_range.mp hi; omega)

private lemma sumset_card_le {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    2 * (A + A).card ≤ A.card * (A.card + 1) := by
  let total : Sym2 G → G := Sym2.lift ⟨fun u v => u + v, add_comm⟩
  have himg : A.sym2.image total = A + A := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      induction y using Sym2.inductionOn with
      | _ u v =>
        exact Finset.add_mem_add (Finset.mk_mem_sym2_iff.mp hy).1
          (Finset.mk_mem_sym2_iff.mp hy).2
    · intro hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
      exact Finset.mem_image.mpr ⟨s(u, v), Finset.mk_mem_sym2_iff.mpr ⟨hu, hv⟩, rfl⟩
  calc 2 * (A + A).card
      ≤ 2 * A.sym2.card := by rw [← himg]; gcongr; exact Finset.card_image_le
    _ = 2 * (A.card + 1).choose 2 := by rw [Finset.card_sym2]
    _ ≤ A.card * (A.card + 1) := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (A.card + 1)]
        exact Nat.mul_div_le _ _

private lemma quinary_square_zmod {p : ℕ} (hp : 625 ≤ p) :
    ∃ C : Finset (ZMod p), (C + C).Nonempty ∧ Uniform (C + C) 3 2 ∧
      2 * ((C + C).card : ℝ) ≤
        (Real.log p / Real.log 5 + (2 * Real.sqrt (Real.log p / Real.log 5) + 253)) ^ 2 := by
  have hl : 4 ≤ Nat.log 5 p := Nat.le_log_of_pow_le (by decide) (show 5 ^ 4 ≤ p by omega)
  let N := Nat.log 5 p - 2
  have hn : Nat.log 5 p = N + 2 := by unfold N; omega
  let k := Nat.sqrt N + 1
  have hpos : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
  have hk : 2 ≤ k := by unfold k; omega
  let C := seed p N k
  have hneC : C.Nonempty := ⟨(lowerDigit p 0 : ZMod p), lowerDigit_mem_seed (by omega)⟩
  refine ⟨C, hneC.add hneC, uniform_square_of_quinary_rewrites Finset.subset_union_left
    (quinary_rewrite_seed hn (by omega) hk), ?_⟩
  have hb := end_bounds hn (by omega) hk
  have hcore_card : (core p N k).card ≤ k + (N / k + 1) + 249 := by
    have i1 : ((Finset.range k).image fun j => (lowerDigit p j : ZMod p)).card ≤ k :=
      Finset.card_image_le.trans (Finset.card_range k).le
    have i2 : ((Finset.range (N / k + 1)).image fun j =>
        (lowerDigit p (N % k + j * k) : ZMod p)).card ≤ N / k + 1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    have i3 : ((Finset.Icc (lowerDigit p N) (diffDigit p k N)).image fun z : ℤ =>
        (z : ZMod p)).card ≤ 249 :=
      Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add i1 i2)) i3)
  have hC_card : C.card ≤ k + (N / k + 1) + 249 + (N + 1) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hcore_card
      (Finset.card_image_le.trans (Finset.card_range _).le))
  have hq : N / k ≤ Nat.sqrt N := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < k by omega)).mpr (Nat.lt_succ_sqrt N)
    omega
  have hC1 : C.card + 1 ≤ N + (2 * Nat.sqrt N + 253) := by
    have hkeq : k = Nat.sqrt N + 1 := rfl
    omega
  have hnat : 2 * (C + C).card ≤ (N + (2 * Nat.sqrt N + 253)) ^ 2 := by
    calc 2 * (C + C).card ≤ C.card * (C.card + 1) := sumset_card_le C
      _ ≤ (C.card + 1) * (C.card + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = (C.card + 1) ^ 2 := (sq _).symm
      _ ≤ (N + (2 * Nat.sqrt N + 253)) ^ 2 := Nat.pow_le_pow_left hC1 2
  let T := Real.log p / Real.log 5
  have ht : (Nat.log 5 p : ℝ) ≤ T := by
    simpa only [Nat.cast_ofNat, Real.logb, T] using Real.natLog_le_logb p 5
  have hN : (N : ℝ) ≤ T := le_trans (by exact_mod_cast (show N ≤ Nat.log 5 p by omega)) ht
  have hroot : (Nat.sqrt N : ℝ) ≤ Real.sqrt T :=
    Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast Nat.sqrt_le' N) hN)
  have hreal : 2 * ((C + C).card : ℝ) ≤ ((N : ℝ) + (2 * (Nat.sqrt N : ℝ) + 253)) ^ 2 := by
    exact_mod_cast hnat
  exact hreal.trans (by change _ ≤ (T + (2 * Real.sqrt T + 253)) ^ 2; gcongr)

private lemma quinary_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (T + (2 * Real.sqrt T + 253)) ^ 2 ≤ 2 * ((1 / 2 + ε) * T ^ 2) := by
  have ha : Tendsto (fun T : ℝ => 2 / Real.sqrt T) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hb : Tendsto (fun T : ℝ => 253 / T) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun T : ℝ => (1 + 2 / Real.sqrt T + 253 / T) ^ 2) atTop (nhds 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add ha).add hb).pow 2
  filter_upwards [hlim.eventually (gt_mem_nhds (show 1 < 2 * (1 / 2 + ε) by linarith)),
    eventually_gt_atTop 0] with T h hT
  have heq : T + (2 * Real.sqrt T + 253) = (1 + 2 / Real.sqrt T + 253 / T) * T := by
    have hstep : 2 / Real.sqrt T * T = 2 * Real.sqrt T := by
      field_simp
      exact (Real.sq_sqrt hT.le).symm
    rw [add_mul, add_mul, one_mul, hstep, div_mul_cancel₀ _ hT.ne', add_assoc]
  rw [heq, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt h) (sq_nonneg _)

/-- Matching asymptotic upper bound for `(3, 2)`-uniform full squares `C + C` in arbitrary
finite abelian groups. -/
theorem triple_square_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H],
      1 < Nat.card H → P = (Nat.card H).minFac →
      let T := Real.log P / Real.log 5
      ∃ C : Finset H, (C + C).Nonempty ∧ Uniform (C + C) 3 2 ∧
        ((C + C).card : ℝ) ≤ (1 / 2 + ε) * T ^ 2 := by
  have hlarge : Tendsto (fun p : ℕ => Real.log p / Real.log 5) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.log_pos (by norm_num))
  filter_upwards [eventually_ge_atTop 625,
    hlarge.eventually (quinary_error ε hε)] with p hp hbound
  intro H _ _ _ hH hp_eq
  have hprime : p.Prime := hp_eq.symm ▸ Nat.minFac_prime hH.ne'
  have hdvd : p ∣ Nat.card H := hp_eq.symm ▸ Nat.minFac_dvd _
  obtain ⟨f, hfinj⟩ := prime_embedding H p hprime hdvd
  obtain ⟨C, hne, hunif, hcost⟩ := quinary_square_zmod hp
  have himg_add : C.image f + C.image f = (C + C).image f :=
    (image_add_eq f C C).symm
  refine ⟨C.image f, ?_, ?_, ?_⟩
  · rw [himg_add]; exact hne.image f
  · rw [himg_add]; exact uniform_image f hfinj hunif
  · rw [himg_add, Finset.card_image_of_injective _ hfinj]
    exact le_of_mul_le_mul_left (hcost.trans hbound) (by norm_num : (0 : ℝ) < 2)

end BaseFive

end TripleSums
