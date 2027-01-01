/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Rank

/-!
We lift replacement words to integer coordinates and prove the price bound of Section 4. The
weighted form also covers the mixed lengths in Section 10.
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise
open Finset

section Words

variable {ι κ : Type*} [Fintype ι] {p : ι → ℝ} {r : κ → ℝ}

/-- The linear score of the letter coordinates. -/
def score (p z : ι → ℝ) : (ι ⊕ κ → ℤ) →+ ℝ where
  toFun u := ∑ i, (u (.inl i) : ℝ) * (p i * z i)
  map_zero' := by simp
  map_add' := by intros; simp [add_mul, sum_add_distrib]

/-- Evaluation of one signed error coordinate. -/
def errorAt (k : κ) : (ι ⊕ κ → ℤ) →+ ℝ where
  toFun u := (u (.inr k) : ℝ)
  map_zero' := by simp
  map_add' := by intros; simp

/-- An upper bound on total price and a separate multiplier for the error radii. -/
def WordBound (p : ι → ℝ) (r : κ → ℝ) (m n : ℝ) (u : ι ⊕ κ → ℤ) : Prop :=
  (∀ (l : ℝ) (z : ι → ℝ), -1 ≤ l → l ≤ 0 → (∀ i, l ≤ z i ∧ z i ≤ l + 1) →
    m * l ≤ score (κ := κ) p z u ∧ score (κ := κ) p z u ≤ m * (l + 1)) ∧
    ∀ k, |errorAt (ι := ι) k u| ≤ n * r k

variable {m n m' n' : ℝ} {u v : ι ⊕ κ → ℤ}

lemma WordBound.add (h : WordBound p r m n u) (h' : WordBound p r m' n' v) :
    WordBound p r (m + m') (n + n') (u + v) := by
  constructor
  · intro l z hl hl' hz
    rw [map_add, add_mul, add_mul]
    exact ⟨add_le_add (h.1 l z hl hl' hz).1 (h'.1 l z hl hl' hz).1,
      add_le_add (h.1 l z hl hl' hz).2 (h'.1 l z hl hl' hz).2⟩
  intro k
  rw [map_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.2 k) (h'.2 k))

lemma WordBound.times (b : ℕ) (h : WordBound p r m n u) :
    WordBound p r (b * m) (b * n) (b • u) := by
  constructor
  · intro l z hl hl' hz
    rw [map_nsmul, nsmul_eq_mul, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (h.1 l z hl hl' hz).1 (by positivity),
      mul_le_mul_of_nonneg_left (h.1 l z hl hl' hz).2 (by positivity)⟩
  intro k
  rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 k) (by positivity)

lemma WordBound.difference {b c : ℝ} (h : WordBound p r m n u)
    (h' : WordBound p r m n' v) (hm : m ≤ b * c) (hn : n + n' ≤ 2 * b + 18)
    (hr : ∀ k, 0 ≤ r k) : Priced p r b c (u - v) := by
  constructor
  · intro l z hl hl' hz
    change |score (κ := κ) p z (u - v)| ≤ _
    rw [map_sub, abs_le]
    constructor <;> linarith only [hm, h.1 l z hl hl' hz, h'.1 l z hl hl' hz]
  intro k
  change |errorAt (ι := ι) k (u - v)| ≤ _
  rw [map_sub]
  refine (abs_sub _ _).trans ((add_le_add (h.2 k) (h'.2 k)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hn (hr k)

lemma word_bound_sum {α : Type*} {s : Multiset α} {f : α → ι ⊕ κ → ℤ}
    {a : α → ℝ} (h : ∀ x ∈ s, WordBound p r (a x) n (f x)) :
    WordBound p r (s.map a).sum (s.card * n) (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [WordBound]
  | @cons x s ih =>
    have ht := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    have hx := h x (by simp)
    simpa [add_mul, add_comm] using hx.add ht

lemma letter_bound [DecidableEq ι] [DecidableEq κ] (i : ι) (hp : 0 < p i) :
    WordBound p r (p i) 0 (Pi.single (Sum.inl i) 1) := by
  constructor
  · intro l z hl hl' hz
    simpa [score, Pi.single_apply] using
      And.intro (mul_le_mul_of_nonneg_left (hz i).1 hp.le)
        (mul_le_mul_of_nonneg_left (hz i).2 hp.le)
  intro k
  simp [errorAt]

lemma WordBound.weaken (h : WordBound p r m n u) (hm : m ≤ m') :
    WordBound p r m' n u := by
  refine ⟨?_, h.2⟩
  intro l z hl hl' hz
  have hs := h.1 l z hl hl' hz
  exact ⟨(mul_le_mul_of_nonpos_right hm hl').trans hs.1,
    hs.2.trans (mul_le_mul_of_nonneg_right hm (by linarith))⟩

lemma triple_price {a b c d : ι ⊕ κ → ℤ} {B : ℝ} (hB : 2 ≤ B) (hr : ∀ k, 0 ≤ r k)
    (ha : WordBound p r 2 3 a) (hb : WordBound p r 2 3 b)
    (hc : WordBound p r 2 3 c) (hd : WordBound p r 2 3 d) :
    Priced p r B 6 (b + c + d - (a + a + a)) := by
  exact ((hb.add hc).add hd).difference ((ha.add ha).add ha) (by linarith) (by linarith) hr

lemma on_generators {τ : Type*} [DecidableEq τ] [Finite τ]
    (f : (τ → ℤ) →ₗ[ℤ] ℤ) (u : τ → ℤ) (hf : ∀ i,
      u i = 0 ∨ f (Pi.single i 1) = 0) :
    f u = 0 := by
  let _ := Fintype.ofFinite τ
  rw [← univ_sum_single u, map_sum]
  apply sum_eq_zero
  intro i _
  rcases hf i with hi | hi
  · simp [hi]
  rw [show Pi.single i (u i) = u i • (Pi.single i 1 : τ → ℤ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, hi, smul_zero]

end Words

section Harmonic

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {V R B A E : Finset G} {b : ℕ} {rule : G → Multiset G}

omit [AddCommGroup G] in
private lemma mixed_harmonic {W : Finset G}
    (hout : ∀ x ∈ W \ R, ∀ y ∈ rule x, y ∈ W)
    (hpath : ∀ S ⊆ W \ R, S.Nonempty → ∃ x ∈ S, ∃ y ∈ rule x, y ∉ S)
    (g : G → ℤ) (hz : ∀ x ∈ W, x ∈ R → g x = 0)
    (he : ∀ x ∈ W \ R, g x ≠ 0 → (rule x).card • g x = ((rule x).map g).sum) :
    ∀ x ∈ W, g x ≤ 0 := by
  intro v hv
  by_contra! hpos
  obtain ⟨a, ha, hmax⟩ := exists_max_image W g ⟨v, hv⟩
  have hpos' := hpos.trans_le (hmax v hv)
  let S := W.filter fun u => g u = g a
  have sub : S ⊆ W \ R := by
    intro x hx
    obtain ⟨hx, e⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hx, fun hr => hpos'.ne (e.symm.trans (hz x hx hr)).symm⟩
  obtain ⟨x, hx, y, hy, hny⟩ := hpath S sub ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hm := hout x (sub hx)
  have hne : g y ≠ g a := fun h => hny (mem_filter.mpr ⟨hm y hy, h⟩)
  have hlt := Multiset.sum_lt_sum (s := rule x) (f := g) (g := fun _ => g a)
    (fun z hz => hmax z (hm z hz)) ⟨y, hy, lt_of_le_of_ne (hmax y (hm y hy)) hne⟩
  have gx := (mem_filter.mp hx).2
  have hnx : g x ≠ 0 := gx.trans_ne hpos'.ne'
  rw [Multiset.map_const', Multiset.sum_replicate, ← he x (sub hx) hnx,
    (mem_filter.mp hx).2] at hlt
  exact lt_irrefl _ hlt
omit [AddCommGroup G] in
private lemma harmonic_nonpos
    (hlen : ∀ v ∈ V \ R, (rule v).card = b)
    (hout : ∀ v ∈ V \ R, ∀ u ∈ rule v, u ∈ V)
    (hpath : ∀ S ⊆ V \ R, S.Nonempty → ∃ v ∈ S, ∃ u ∈ rule v, u ∉ S)
    (g : G → ℤ) (hz : ∀ x ∈ R, g x = 0)
    (he : ∀ x ∈ V \ R, b • g x = ((rule x).map g).sum) :
    ∀ v ∈ V, g v ≤ 0 := by
  exact mixed_harmonic hout hpath g (fun x _ => hz x)
    (fun x hx _ => by rw [hlen x hx]; exact he x hx)

variable {κ : Type*}
variable {p : ↥B → ℝ} {r : κ → ℝ} {v : (↥B ⊕ κ → ℤ) →ₗ[ℤ] G}

/-- Coordinates supported only on the error generators. -/
def ErrorLift (B : Finset G) {κ : Type*} (p : ↥B → ℝ) (r : κ → ℝ)
    (v : (↥B ⊕ κ → ℤ) →ₗ[ℤ] G) (x : G) (e : ↥B ⊕ κ → ℤ) : Prop :=
  v e = x ∧ (∀ i, e (.inl i) = 0) ∧ WordBound p r 0 1 e

lemma price_span [Finite κ] [DecidableEq κ] (hB : B ⊆ V)
    (rate : G → ℝ) (hlen : ∀ x ∈ V \ R, (rule x).card ≤ b + 8)
    (hleft : ∀ x ∈ V \ R, (rule x).card * rate x ≤ b)
    (hright : ∀ x ∈ V \ R, ((rule x).map rate).sum ≤ b)
    (hout : ∀ x ∈ V \ R, ∀ y ∈ rule x, y ∈ V)
    (hpath : ∀ S ⊆ V \ R, S.Nonempty → ∃ x ∈ S, ∃ y ∈ rule x, y ∉ S)
    (hr : ∀ k, 0 ≤ r k) (w : G → ↥B ⊕ κ → ℤ)
    (hw : ∀ x ∈ V, v (w x) = x ∧ WordBound p r (rate x) 1 (w x))
    (hbase : ∀ a : ↥B, ∀ i, w a (.inl i) = (Pi.single (.inl a) 1 : ↥B ⊕ κ →
      ℤ) (.inl i))
    (he : ∀ x ∈ V \ R, ∃ e, ErrorLift B p r v ((rule x).card • x - (rule x).sum) e)
    (f : (↥B ⊕ κ → ℤ) →ₗ[ℤ] ℤ) (hf : ∀ x ∈ R, f (w x) = 0)
    (hf' : ∀ k, f (Pi.single (.inr k) 1) = 0)
    (hq : ∀ u, v u = 0 → Priced p r b 1 u → f u = 0) : ∀ u, f u = 0 := by
  have herr (u : ↥B ⊕ κ → ℤ) (hu : ∀ i, u (.inl i) = 0) : f u = 0 := by
    apply on_generators
    rintro (i | k)
    · exact Or.inl (hu i)
    exact Or.inr (hf' k)
  have mean (x) (hx : x ∈ V \ R) :
      (rule x).card • f (w x) = ((rule x).map (f ∘ w)).sum := by
    obtain ⟨e, hval, he', he''⟩ := he x hx
    have hmem := hout x hx
    have lhs := ((hw x (mem_sdiff.mp hx).1).2.times (rule x).card).weaken (hleft x hx)
    have rhs := ((word_bound_sum (a := rate) (s := rule x)
      (fun y hy => (hw y (hmem y hy)).2)).add he'').weaken
      (by simpa using hright x hx : ((rule x).map rate).sum + 0 ≤ (b : ℝ))
    have num : ((rule x).card : ℝ) ≤ (b : ℝ) + 8 := by exact_mod_cast hlen x hx
    have hrel := lhs.difference (b := b) (c := 1) rhs (by simp) (by linarith only [num]) hr
    have hword : (rule x).map (v ∘ w) = rule x :=
      (Multiset.map_congr rfl (fun y hy => (hw y (hmem y hy)).1 :
        ∀ y ∈ rule x, (v ∘ w) y = id y)).trans (Multiset.map_id _)
    have heq : v ((rule x).card • w x - (((rule x).map w).sum + e)) = 0 := by
      rw [map_sub, map_nsmul, map_add, map_multiset_sum, Multiset.map_map, hword,
        (hw _ (mem_sdiff.mp hx).1).1, hval, add_sub_cancel, sub_self]
    simpa only [map_sub, map_nsmul, map_add, map_multiset_sum, Multiset.map_map,
      herr e he', add_zero, sub_eq_zero] using hq _ heq hrel
  have zero (x) (hx : x ∈ V) : f (w x) = 0 := by
    have hfst := mixed_harmonic hout hpath (f ∘ w) (fun y _ =>
      hf y) (fun y hy _ => mean y hy) x hx
    have hsnd := mixed_harmonic hout hpath (fun y => -f (w y))
      (fun y _ hy => by simp [hf y hy]) (fun y hy _ => by
        have ht := congrArg Neg.neg (mean y hy)
        simpa [Multiset.sum_map_neg, Function.comp_def] using ht) x hx
    exact le_antisymm hfst (neg_nonpos.mp hsnd)
  intro u
  apply on_generators
  rintro (i | k)
  · have hd := herr (w i - Pi.single (.inl i) 1) (fun j => by
      rw [Pi.sub_apply, hbase, sub_self])
    rw [map_sub, zero i (hB i.property), zero_sub, neg_eq_zero] at hd
    exact Or.inr hd
  exact Or.inr (hf' k)

lemma lift_word [DecidableEq κ] (hB : B ⊆ V) (price rate : G → ℝ)
    (hprice : ∀ a ∈ B, 0 < price a ∧ price a ≤ 1)
    (hv : ∀ i, v (Pi.single (.inl i) 1) = i.val)
    (word : G → Multiset G) (hbase : ∀ a ∈ B, word a = {a})
    (hsupp : ∀ x ∈ V, ∀ a ∈ word x, a ∈ B)
    (hbudget : ∀ x ∈ V, ((word x).map price).sum ≤ rate x)
    (he : ∀ x ∈ V, ∃ e, ErrorLift B (fun i : ↥B => price i) r v (x - (word x).sum) e) :
    ∃ w : G → ↥B ⊕ κ → ℤ,
      (∀ x ∈ V, v (w x) = x ∧ WordBound (fun i : ↥B => price i) r (rate x) 1 (w x)) ∧
      ∀ a : ↥B, ∀ i, w a (.inl i) = (Pi.single (.inl a) 1 : ↥B ⊕ κ →
        ℤ) (.inl i) := by
  choose! e he using he
  let letter (a : G) : ↥B ⊕ κ → ℤ :=
    if ha : a ∈ B then Pi.single (.inl ⟨a, ha⟩) 1 else 0
  refine ⟨fun x => ((word x).map letter).sum + e x, ?_, ?_⟩
  · intro x hx
    obtain ⟨he₁, _, he₃⟩ := he x hx
    constructor
    · have hword : (word x).map (v ∘ letter) = word x := by
        refine (Multiset.map_congr (f := v ∘ letter) (g := id) rfl ?_).trans (Multiset.map_id _)
        intro a ha
        simp [letter, hsupp x hx a ha, hv]
      rw [map_add, map_multiset_sum, Multiset.map_map, hword, he₁, add_sub_cancel]
    have ht : ∀ a ∈ word x, WordBound (fun i : ↥B => price i) r (price a) 0 (letter a) := by
      intro a ha
      have h := hsupp x hx a ha
      rw [show letter a = Pi.single (.inl ⟨a, h⟩) 1 by simp [letter, h]]
      exact letter_bound (p := fun i : ↥B => price i) ⟨a, h⟩ (hprice a h).1
    have hw := (word_bound_sum ht).weaken (hbudget x hx)
    simpa using hw.add he₃
  intro a i
  have hz := (he _ (hB a.property)).2.1 i
  simp [hbase a a.property, letter, a.property, hz]

lemma lift_cover (hcov : A ⊆ V + V + E)
    (w : G → ↥B ⊕ κ → ℤ) (hw : ∀ x ∈ V, v (w x) = x ∧ WordBound p r 1 1 (w x))
    (he : ∀ x ∈ E, ∃ e, ErrorLift B p r v x e) :
    ∀ x ∈ A, ∃ u, v u = x ∧ WordBound p r 2 3 u := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp (hcov hx)
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_add.mp hy
  obtain ⟨e, he', _, he''⟩ := he z hz
  refine ⟨w a + w c + e, by rw [map_add, map_add, (hw _ ha).1, (hw _ hc).1, he'], ?_⟩
  convert ((hw _ ha).2.add (hw _ hc).2).add he'' using 1 <;> norm_num

lemma lift_two_errors (B D₀ D₁ : Finset G) (r₀ r₁ : ℕ) (p : ↥B → ℝ) :
    let r : ↥D₀ ⊕ ↥D₁ → ℝ := Sum.elim (fun _ => 1 + r₀) (fun _ => 1 + r₁)
    ∃ v : (↥B ⊕ ↥D₀ ⊕ ↥D₁ → ℤ) →ₗ[ℤ] G,
      (∀ i, v (Pi.single (.inl i) 1) = i.val) ∧
      ∀ x ∈ signedBall r₀ D₀ + signedBall r₁ D₁, ∃ e, ErrorLift B p r v x e := by
  intro r
  let τ := ↥B ⊕ ↥D₀ ⊕ ↥D₁
  let g : τ → G := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  let v : (τ → ℤ) →ₗ[ℤ] G :=
    { toFun := fun u => ∑ i, u i • g i
      map_add' := fun a b => by simp only [Pi.add_apply, add_zsmul, sum_add_distrib]
      map_smul' := fun a b => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_zsmul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨v, ?_, ?_⟩
  · intro i
    simp [v, Pi.single_apply, ite_smul, g]
  intro x hx
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_add.mp hx
  obtain ⟨f, hf, he⟩ := exists_int_coords_of_mem_signedBall (D := D₀) (L := r₀) ha
  obtain ⟨k, hk, he'⟩ := exists_int_coords_of_mem_signedBall (D := D₁) (L := r₁) hc
  let e : τ → ℤ := Sum.elim (fun _ => 0) (Sum.elim f k)
  refine ⟨e, ?_, fun _ => rfl, ?_, ?_⟩
  · change (∑ i : ↥B ⊕ ↥D₀ ⊕ ↥D₁, e i • g i) = _
    simp only [Fintype.sum_sum_type, e, g, Sum.elim_inl, Sum.elim_inr,
      zero_smul, sum_const_zero, zero_add, he, he']
  · intros; simp [score, e]
  have bound {D : Finset G} (f : ↥D → ℤ) {m : ℕ}
      (h : ∑ i, (f i).natAbs ≤ m) (i : ↥D) : |(f i : ℝ)| ≤ 1 + (m : ℝ) := by
    have hle := (single_le_sum (f := fun j => (f j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h
    have h' : |(f i : ℝ)| ≤ (m : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hle
    linarith
  rintro (i | j)
  · simpa [errorAt, e, r] using bound f hf i
  · simpa [errorAt, e, r] using bound k hk j

/-- The root cost is paid before the letters are expanded into words on B. -/
theorem weighted_rule_bound [Finite G] {A V B R D₀ D₁ : Finset G} {r₀ r₁ b : ℕ}
    (hA : A.Nonempty) (hu : Uniform A 3 2) (hb : 2 ≤ b)
    (hB : B ⊆ V)
    (rule word : G → Multiset G) (price rate : G → ℝ)
    (hrate : ∀ v ∈ V, rate v ≤ 1)
    (hpos : ∀ a ∈ B, 0 < price a ∧ price a ≤ 1)
    (hbase : ∀ a ∈ B, word a = {a})
    (hsupp : ∀ v ∈ V, ∀ a ∈ word v, a ∈ B)
    (hprice : ∀ v ∈ V, ((word v).map price).sum ≤ rate v)
    (hlen : ∀ v ∈ V \ R, (rule v).card ≤ b + 8)
    (hleft : ∀ x ∈ V \ R, (rule x).card * rate x ≤ b)
    (hright : ∀ x ∈ V \ R, ((rule x).map rate).sum ≤ b)
    (hout : ∀ v ∈ V \ R, ∀ u ∈ rule v, u ∈ V)
    (hpath : ∀ S ⊆ V \ R, S.Nonempty → ∃ v ∈ S, ∃ u ∈ rule v, u ∉ S)
    (hcov : A ⊆ V + V + (signedBall r₀ D₀ + signedBall r₁ D₁))
    (hexp : ∀ v ∈ V, v - (word v).sum ∈ signedBall r₀ D₀ + signedBall r₁ D₁)
    (heq : ∀ v ∈ V \ R,
      (rule v).card • v - (rule v).sum ∈ signedBall r₀ D₀ + signedBall r₁ D₁) :
    let e := D₀.card + D₁.card
    ((Nat.card G).minFac : ℝ) * ∏ a ∈ B, price a ≤
      (b : ℝ) ^ B.card * 6 ^ (R.card + e) *
        (((B.card : ℝ) + e + 1) * (2 * b + 18)) ^ e *
        (1 + (r₀ : ℝ)) ^ D₀.card * (1 + (r₁ : ℝ)) ^ D₁.card := by
  let p : ↥B → ℝ := fun i => price i
  let κ := ↥D₀ ⊕ ↥D₁
  let r : κ → ℝ := Sum.elim (fun _ => 1 + r₀) (fun _ => 1 + r₁)
  have hr (k) : 1 ≤ r k := by rcases k with i | i <;> simp [r]
  have hr' (k) := zero_le_one.trans (hr k)
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨v, hv, he⟩ := lift_two_errors B D₀ D₁ r₀ r₁ p
  obtain ⟨w, hw, hw'⟩ := lift_word (r := r) hB price rate hpos hv word hbase hsupp hprice
    (fun x hx => he _ (hexp x hx))
  choose! W hW hW' using lift_cover hcov w
    (fun x hx => ⟨(hw x hx).1, (hw x hx).2.weaken (hrate x hx)⟩) he
  let roots : ↥R ⊕ κ → ↥B ⊕ κ → ℤ :=
    Sum.elim (fun i => w i) (fun k => Pi.single (.inr k) 1)
  have span : ∀ f : (↥B ⊕ κ → ℤ) →ₗ[ℤ] ℤ, (∀ j, f (roots j) = 0) →
      (∀ u, v u = 0 → Priced p r b 1 u → f u = 0) → ∀ u, f u = 0 := by
    intro f hf
    exact price_span hB rate hlen hleft hright hout hpath hr' w hw hw'
      (fun x hx => he _ (heq x hx)) f
      (fun x hx => hf (.inl ⟨x, hx⟩)) (fun i => hf (.inr i))
  have h := uniform_price_bound hA hu v (fun i => hpos _ i.property) hr hb' roots span W hW
    (fun a ha c hc d hd e he' => triple_price hb' hr' (hW' _ ha) (hW' _ hc) (hW' _ hd) (hW' _ he'))
  simpa only [κ, p, r, Fintype.card_sum, Fintype.card_coe, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, prod_coe_sort, mul_assoc] using h

end Harmonic

/-! ## Projection with a small number of unused directions -/

section Projection

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {t δ : ℝ}

/-- Weighted evaluation on all coordinates. -/
def evaluation (p z : ι → ℝ) : (ι → ℤ) →+ ℝ where
  toFun u := ∑ i, (u i : ℝ) * (p i * z i)
  map_zero' := by simp
  map_add' := by intros; simp [add_mul, sum_add_distrib]

/-- The score interval of a positive word of total weight t with error at most δ. -/
def WithinPrice (p : ι → ℝ) (t δ : ℝ) (u : ι → ℤ) : Prop :=
  ∀ (l : ℝ) (z : ι → ℝ), -1 ≤ l → l ≤ 0 → (∀ i, l ≤ z i ∧ z i ≤ l + 1) →
    l * t - δ ≤ evaluation p z u ∧ evaluation p z u ≤ (l + 1) * t + δ

lemma WithinPrice.add {s ε : ℝ} {u v : ι → ℤ} (h : WithinPrice p t δ u) (h' :
    WithinPrice p s ε v) :
    WithinPrice p (t + s) (δ + ε) (u + v) := by
  intro l z hl hl' hz
  rw [map_add]
  obtain ⟨hfst, hsnd⟩ := h l z hl hl' hz
  obtain ⟨hother, hlast⟩ := h' l z hl hl' hz
  constructor <;> linarith

lemma WithinPrice.letter [DecidableEq ι] (i : ι) (h : 0 < p i) (ht : p i ≤ t) :
    WithinPrice p t 0 (Pi.single i 1) := by
  intro l z hl hl' hz
  have eq : evaluation p z (Pi.single i 1) = p i * z i := by simp [evaluation, Pi.single_apply]
  rw [eq, sub_zero, add_zero, mul_comm (p i)]
  constructor
  · exact (mul_le_mul_of_nonpos_left ht hl').trans
      (mul_le_mul_of_nonneg_right (hz i).1 h.le)
  · exact (mul_le_mul_of_nonneg_right (hz i).2 h.le).trans
      (mul_le_mul_of_nonneg_left ht (by linarith))

lemma Scaled.within {e : ι → ℤ} (he : Scaled p δ e) : WithinPrice p 0 δ e := by
  simpa [WithinPrice, Scaled, evaluation, abs_le] using he

private lemma projected_triple {a b c d : ι → ℤ}
    (ha : WithinPrice p 2 δ a) (hb : WithinPrice p 2 δ b)
    (hc : WithinPrice p 2 δ c) (hd : WithinPrice p 2 δ d) :
    Scaled p (6 * (1 + δ)) (b + c + d - (a + a + a)) := by
  intro l z hl hl' hz
  change |evaluation p z _| ≤ _
  simp only [map_sub, map_add]
  obtain ⟨ha, ha'⟩ := ha l z hl hl' hz
  obtain ⟨hb, hb'⟩ := hb l z hl hl' hz
  obtain ⟨hc, hc'⟩ := hc l z hl hl' hz
  obtain ⟨hd, hd'⟩ := hd l z hl hl' hz
  rw [abs_le]
  constructor <;> linarith

private lemma projected_rule {α : Type*} {u : ι → ℤ} {f : α → ι → ℤ}
    {s : Multiset α} {b : ℕ} (hs : s.card = b) (h : WithinPrice p t 0 u)
    (hf : ∀ y ∈ s, WithinPrice p t 0 (f y)) {e : ι → ℤ} (he : Scaled p (t * δ) e) :
    Scaled p (t * (b + δ)) (b • u - ((s.map f).sum + e)) := by
  intro l z hl hl' hz
  change |evaluation p z _| ≤ _
  rw [map_sub, map_nsmul, map_add, map_multiset_sum, Multiset.map_map, nsmul_eq_mul]
  let w := s.map (evaluation p z ∘ f)
  have hw : w.card = b := by simp [w, hs]
  have hw' (x) (hx : x ∈ w) : l * t ≤ x ∧ x ≤ (l + 1) * t := by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    simpa using hf y hy l z hl hl' hz
  have hmul := Multiset.card_nsmul_le_sum (s := w) (a := l * t) (fun x hx => (hw' x hx).1)
  have hcard := Multiset.sum_le_card_nsmul w ((l + 1) * t) (fun x hx => (hw' x hx).2)
  rw [hw, nsmul_eq_mul] at hmul hcard
  obtain ⟨hother, hlast⟩ := h l z hl hl' hz
  obtain ⟨hextra, hnext⟩ := he.within l z hl hl' hz
  rw [abs_le]
  constructor <;> linarith only [hmul, hcard, hextra, hnext,
    mul_le_mul_of_nonneg_left hother (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left hlast (Nat.cast_nonneg (α := ℝ) b)]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A W R F B : Finset G} {b : ℕ} {rule : G → Multiset G}
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma projected_span {p : ↥W ⊕ κ → ℝ} {v : (↥W ⊕ κ → ℤ) →ₗ[ℤ] G}
    (hp : ∀ i, 0 < p (.inl i) ∧ p (.inl i) ≤ t)
    (w : G → ↥W ⊕ κ → ℤ) (hw : ∀ i : ↥W, w i = Pi.single (.inl i) 1)
    (hv : ∀ x ∈ W, v (w x) = x)
    (hlen : ∀ x ∈ W \ R, (rule x).card = b)
    (hout : ∀ x ∈ W \ R, ∀ y ∈ rule x, y ∈ W)
    (hpath : ∀ S ⊆ W \ R, S.Nonempty → ∃ x ∈ S, ∃ y ∈ rule x, y ∉ S)
    (he : ∀ x ∈ W \ R, ∃ e, v e = b • x - (rule x).sum ∧
      (∀ i, e (.inl i) = 0) ∧ Scaled p (t * δ) e)
    (f : (↥W ⊕ κ → ℤ) →ₗ[ℤ] ℤ) (hf : ∀ x ∈ R, f (w x) = 0)
    (hf' : ∀ k, f (Pi.single (.inr k) 1) = 0)
    (hq : ∀ u, v u = 0 → Scaled p (t * (b + δ)) u → f u = 0) : ∀ u, f u = 0 := by
  have hw' (x) (hx : x ∈ W) : WithinPrice p t 0 (w x) := by
    rw [hw ⟨x, hx⟩]
    exact WithinPrice.letter _ (hp _).1 (hp _).2
  have herr (u : ↥W ⊕ κ → ℤ) (hu : ∀ i, u (.inl i) = 0) : f u = 0 := by
    apply on_generators
    rintro (i | k)
    · exact Or.inl (hu i)
    exact Or.inr (hf' k)
  have mean (x) (hx : x ∈ W \ R) :
      b • f (w x) = ((rule x).map (f ∘ w)).sum := by
    obtain ⟨e, hval, he', he''⟩ := he x hx
    have hmem := hout x hx
    have hrel := projected_rule (hlen x hx) (hw' x (mem_sdiff.mp hx).1)
      (f := w) (fun y hy => hw' y (hmem y hy)) he''
    have hword : (rule x).map (v ∘ w) = rule x :=
      (Multiset.map_congr rfl (fun y hy => hv y (hmem y hy) :
        ∀ y ∈ rule x, (v ∘ w) y = id y)).trans (Multiset.map_id _)
    have heq : v (b • w x - (((rule x).map w).sum + e)) = 0 := by
      rw [map_sub, map_nsmul, map_add, map_multiset_sum, Multiset.map_map, hword,
        hv _ (mem_sdiff.mp hx).1, hval, add_sub_cancel, sub_self]
    simpa only [map_sub, map_nsmul, map_add, map_multiset_sum, Multiset.map_map,
      herr e he', add_zero, sub_eq_zero] using hq _ heq hrel
  have zero (x) (hx : x ∈ W) : f (w x) = 0 := by
    have hfst := harmonic_nonpos hlen hout hpath (f ∘ w) hf mean x hx
    have hsnd := harmonic_nonpos hlen hout hpath (fun y => -f (w y))
      (fun y hy => by simp [hf y hy]) (fun y hy => by
        have ht := congrArg Neg.neg (mean y hy)
        simpa [Multiset.sum_map_neg, Function.comp_def] using ht) x hx
    exact le_antisymm hfst (neg_nonpos.mp hsnd)
  intro u
  apply on_generators
  rintro (i | k)
  · exact Or.inr (by rw [← hw i]; exact zero i i.property)
  exact Or.inr (hf' k)

/-- Project a closed alphabet W at scale t. Rules on W do not use its own coordinates for their
errors. The factor involving t in the conclusion is raised only to the number of roots. The
other coordinates pay their individual prices. -/
theorem projection_price [Finite G] (hA : A.Nonempty) (hu : Uniform A 3 2)
    (v : (↥W ⊕ κ → ℤ) →ₗ[ℤ] G) (hv : ∀ i : ↥W, v (Pi.single (.inl i) 1) = i.val)
    (p : κ → ℝ) (hp : ∀ k, 0 < p k ∧ p k ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) (hδ : 0 ≤ δ) (hb : 2 ≤ b) (hb' : b ≤ 6)
    (hlen : ∀ x ∈ W \ R, (rule x).card = b)
    (hout : ∀ x ∈ W \ R, ∀ y ∈ rule x, y ∈ W)
    (hpath : ∀ S ⊆ W \ R, S.Nonempty → ∃ x ∈ S, ∃ y ∈ rule x, y ∉ S)
    (hcov : A ⊆ B + B + F)
    (hB : ∀ x ∈ B, ∃ i, v (Pi.single i 1) = x) :
    let q : ↥W ⊕ κ → ℝ := Sum.elim (fun _ => t) p
    (∀ x ∈ W \ R, ∃ e, v e = b • x - (rule x).sum ∧
      (∀ i, e (.inl i) = 0) ∧ Scaled q (t * δ) e) →
    (∀ x ∈ F, ∃ e, v e = x ∧ Scaled q δ e) →
    ((Nat.card G).minFac : ℝ) * ∏ k, p k ≤
      (b + δ) ^ W.card * (6 * (1 + δ)) ^ Fintype.card κ *
        (6 * (1 + δ) / (t * (b + δ))) ^ R.card := by
  intro q he hF
  have hq (i) : 0 < q i ∧ q i ≤ 1 := by
    rcases i with i | k
    · exact ⟨ht, ht'⟩
    exact hp k
  have word (x) (hx : x ∈ A) : ∃ a, v a = x ∧ WithinPrice q 2 δ a := by
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp (hcov hx)
    obtain ⟨x, hxB, y, hyB, rfl⟩ := mem_add.mp hy
    obtain ⟨i, rfl⟩ := hB x hxB
    obtain ⟨j, rfl⟩ := hB y hyB
    obtain ⟨e, rfl, h⟩ := hF z hz
    refine ⟨Pi.single i 1 + Pi.single j 1 + e, by simp, ?_⟩
    have hi := WithinPrice.letter i (hq i).1 (hq i).2
    have hj := WithinPrice.letter j (hq j).1 (hq j).2
    simpa only [one_add_one_eq_two, zero_add, add_zero] using (hi.add hj).add h.within
  choose! a ha ha' using word
  let w (x : G) : ↥W ⊕ κ → ℤ := if h : x ∈ W then Pi.single (.inl ⟨x, h⟩) 1 else 0
  have hw (i : ↥W) : w i = Pi.single (.inl i) 1 := by simp [w, i.property]
  have hw' (x) (hx : x ∈ W) : v (w x) = x := by rw [hw ⟨x, hx⟩, hv]
  let r : ↥R ⊕ κ → ↥W ⊕ κ → ℤ := Sum.elim (fun x =>
    w x) (fun k => Pi.single (.inr k) 1)
  have hconst_le : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_le : (b : ℝ) ≤ 6 := by exact_mod_cast hb'
  have hd : 0 < t * (b + δ) := by
    have : 0 < (b : ℝ) := by linarith
    positivity
  have hd' : t * (b + δ) ≤ 6 * (1 + δ) :=
    (mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ b + δ) ht').trans (by linarith)
  have h := uniform_scaled hA hu v (p := q) (fun i =>
    ⟨(hq i).1, (hq i).2.trans (by linarith : (1 : ℝ) ≤ 6 * (1 + δ))⟩) hd hd' r
    (fun f hf => projected_span (p := q) (fun _ => ⟨ht, le_rfl⟩) w hw hw' hlen hout hpath he f
      (fun x hx => hf (.inl ⟨x, hx⟩)) (fun k => hf (.inr k))) a ha
    (fun x hx y hy z hz d hd => projected_triple (ha' _ hx) (ha' _ hy) (ha' _ hz) (ha' _ hd))
  simp only [q, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ,
    Fintype.card_sum, Fintype.card_coe] at h
  rw [pow_add, pow_add, mul_mul_mul_comm, ← mul_pow, mul_div_cancel₀ _ hd.ne'] at h
  apply le_of_mul_le_mul_left _ (pow_pos ht W.card)
  rw [mul_pow] at h
  linarith only [h]

/-- An error set whose points lift to short vectors supported off the specified rows. -/
def Liftable (v : (ι → ℤ) →ₗ[ℤ] G) (p : ι → ℝ) (mask : ι → Prop) (δ : ℝ)
    (F : Finset G) : Prop :=
  ∀ x ∈ F, ∃ e, v e = x ∧ (∀ i, mask i → e i = 0) ∧ Scaled p δ e

variable {v : (ι → ℤ) →ₗ[ℤ] G} {mask : ι → Prop}
lemma Liftable.add {d : ℝ} (h : Liftable v p mask δ F) (h' : Liftable v p mask d B) :
    Liftable v p mask (δ + d) (F + B) := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
  obtain ⟨e, rfl, he, he'⟩ := h y hy
  obtain ⟨f, rfl, hf, hf'⟩ := h' z hz
  refine ⟨e + f, map_add v _ _, fun i hi => by simp [he i hi, hf i hi], ?_⟩
  intro l z hl hl' hz
  change |evaluation p z _| ≤ _
  rw [map_add]
  exact (abs_add_le _ _).trans (add_le_add (he' l z hl hl' hz) (hf' l z hl hl' hz))

lemma liftable_ball [DecidableEq ι] (D : Finset G) (r : ℕ) (hδ : 0 ≤ δ)
    (h : ∀ x ∈ D, ∃ i, v (Pi.single i 1) = x ∧ ¬mask i ∧
      0 < p i ∧ (r : ℝ) * p i ≤ δ) :
    Liftable v p mask δ (signedBall r D) := by
  by_cases hr : r = 0
  · subst r
    intro x hx
    have hx_eq : x = 0 := by simpa [signedBall] using hx
    exact ⟨0, by simp [hx_eq], fun _ _ => rfl, by intros l z _ _ _; simpa⟩
  let t := δ / (r : ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have hbase : Liftable v p mask t (insert 0 (D ∪ -D)) := by
    have one (y) (hy : y ∈ D) : ∃ e, v e = y ∧ (∀ i, mask i →
      e i = 0) ∧ Scaled p t e := by
      obtain ⟨i, hi, hm, hp, hb⟩ := h y hy
      have hpt : p i ≤ t := (le_div_iff₀ (by positivity : 0 < (r :
        ℝ))).mpr (by rwa [mul_comm])
      refine ⟨Pi.single i 1, hi, ?_, ?_⟩
      · intro j hj
        exact Pi.single_eq_of_ne (show j ≠ i from fun h => hm (h ▸ hj)) _
      intro l z hl hl' hz
      have eq : evaluation p z (Pi.single i 1) = p i * z i := by simp [evaluation, Pi.single_apply]
      change |evaluation p z _| ≤ _
      rw [eq, abs_mul, abs_of_pos hp]
      exact (mul_le_of_le_one_right hp.le (abs_le.mpr
        ⟨hl.trans (hz i).1, (hz i).2.trans (by linarith)⟩)).trans hpt
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨0, map_zero _, fun _ _ => rfl, by intros l z _ _ _; simpa⟩
    rcases mem_union.mp hy with hy | hy
    · exact one _ hy
    obtain ⟨e, he, hm, hb⟩ := one (-y) (by simpa using neg_mem_neg hy)
    refine ⟨-e, by rw [map_neg, he, neg_neg], fun i hi => by simp [hm i hi], ?_⟩
    intro l z hl hl' hz
    change |evaluation p z (-e)| ≤ _
    rw [map_neg, abs_neg]
    exact hb l z hl hl' hz
  have all (n : ℕ) : Liftable v p mask (n * t) (signedBall n D) := by
    induction n with
    | zero =>
      intro x hx
      have hx_eq : x = 0 := by simpa [signedBall] using hx
      exact ⟨0, by simp [hx_eq], fun _ _ => rfl, by intros l z _ _ _; simp⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      simpa only [signedBall, succ_nsmul] using ih.add hbase
  simpa only [t, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr : (r : ℝ) ≠ 0)] using all r

lemma Liftable.smul (h : Liftable v p mask δ F) (n : ℕ) :
    Liftable v p mask (n * δ) (n • F) := by
  induction n with
  | zero =>
    intro x hx
    have hx_eq : x = 0 := by simpa using hx
    exact ⟨0, by simp [hx_eq], fun _ _ => rfl, by intros l z _ _ _; simp⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, succ_nsmul]
    exact ih.add h

/-- The completion bound for a closed box of translates of a priced alphabet. -/
theorem box_price [Finite G] {U : Fin 3 → Finset G}
    (hne : ∀ j, (U j).Nonempty) (hu : ClosedBox U)
    (v : (↥W ⊕ κ → ℤ) →ₗ[ℤ] G) (hv : ∀ i : ↥W, v (Pi.single (.inl i) 1) = i.val)
    (p : κ → ℝ) (hp : ∀ k, 0 < p k ∧ p k ≤ 1)
    {K : ℝ} (hK : 2 ≤ K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hb : 2 ≤ b) (hb' : b ≤ 6)
    (hlen : ∀ x ∈ W \ R, (rule x).card = b)
    (hout : ∀ x ∈ W \ R, ∀ y ∈ rule x, y ∈ W)
    (hpath : ∀ S ⊆ W \ R, S.Nonempty → ∃ x ∈ S, ∃ y ∈ rule x, y ∉ S)
    (x : Fin 3 → G) (hcov : ∀ i, U i ⊆ {x i} + F) :
    let q : ↥W ⊕ κ → ℝ := Sum.elim (fun _ => 1) p
    (∀ x ∈ W \ R, ∃ e, v e = b • x - (rule x).sum ∧
      (∀ i, e (.inl i) = 0) ∧ Scaled q δ e) →
    Liftable v q (fun _ => False) K F →
    ((Nat.card G).minFac : ℝ) * ∏ k, p k ≤
      (b + δ) ^ W.card * (6 * K) ^ (R.card + Fintype.card κ) := by
  intro q he hF
  have ht : 0 < (1 : ℝ) := one_pos
  have hq (i) : 0 < q i ∧ q i ≤ 1 := by
    rcases i with i | k
    · exact ⟨ht, le_rfl⟩
    exact hp k
  have lift (i) (a) (ha : a ∈ U i) : ∃ e, v e = a - x i ∧ Scaled q K e := by
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp (hcov i ha)
    obtain ⟨e, hfst, _, hsnd⟩ := hF z hz
    exact ⟨e, by rw [mem_singleton.mp hy, add_sub_cancel_left, hfst], hsnd⟩
  choose! a ha ha' using lift
  have price (u z : Fin 3 → G) (hu : ∀ j, u j ∈ U j) (hz : ∀ j, z j ∈ U j) :
      Scaled q (6 * K) ((∑ j, a j (z j)) - ∑ j, a j (u j)) := by
    intro l g hl hl' hg
    let f := evaluation q g
    have le (y : Fin 3 → G) (hy : ∀ j, y j ∈ U j) :
        |f (∑ j, a j (y j))| ≤ 3 * K := by
      rw [map_sum]
      apply le_trans (abs_sum_le_sum_abs _ _)
      simpa using (sum_le_sum (s := univ) (f := fun j => |f (a j (y j))|) (g := fun _ => K)
        (fun j _ => ha' j _ (hy j) l g hl hl' hg))
    change |f _| ≤ _
    rw [map_sub]
    exact (abs_sub _ _).trans (by linarith only [le z hz, le u hu])
  let w (x : G) : ↥W ⊕ κ → ℤ := if h : x ∈ W then Pi.single (.inl ⟨x, h⟩) 1 else 0
  have hw (i : ↥W) : w i = Pi.single (.inl i) 1 := by simp [w, i.property]
  have hw' (x) (hx : x ∈ W) : v (w x) = x := by rw [hw ⟨x, hx⟩, hv]
  let r : ↥R ⊕ κ → ↥W ⊕ κ → ℤ := Sum.elim (fun x =>
    w x) (fun k => Pi.single (.inr k) 1)
  have hconst_le : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_le : (b : ℝ) ≤ 6 := by exact_mod_cast hb'
  have hd : 0 < 1 * (b + δ) := by linarith
  have hd' : 1 * (b + δ) ≤ 6 * K := by linarith
  have h := box_scaled hne hu v (p := q) (fun i =>
    ⟨(hq i).1, (hq i).2.trans (by linarith : (1 : ℝ) ≤ 6 * K)⟩) hd hd' r
    (fun f hf => projected_span (p := q) (t := 1) (δ := δ)
      (fun _ => ⟨ht, le_rfl⟩) w hw hw' hlen hout hpath
      (by simpa only [one_mul] using he) f
      (fun x hx => hf (.inl ⟨x, hx⟩)) (fun k => hf (.inr k))) x a ha price
  simp only [q, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ,
    Fintype.card_sum, Fintype.card_coe, one_pow, one_mul] at h
  rw [pow_add, pow_add, mul_mul_mul_comm, ← mul_pow,
    mul_div_cancel₀ _ (by linarith : (b : ℝ) + δ ≠ 0)] at h
  rw [pow_add, ← mul_assoc]
  exact h.trans (by
    gcongr
    exact div_le_self (by linarith) (by linarith))

end Projection

section Levels

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
  {W R : Finset G} {rule : G → Multiset G} {p d : ι → ℝ} {c δ a t : ℝ}
  {v : (ι → ℤ) →ₗ[ℤ] G} {f : (ι → ℤ) →ₗ[ℤ] ℤ}

/-- The maximum principle on one alphabet at a fixed Cramer cutoff. Higher priced letters
vanish at the cutoff. At each other nonzero letter it suffices to annihilate the error in its
outgoing relation. -/
lemma level_zero (w : G → ι → ℤ)
    (hw : ∀ x ∈ W, ∃ i, w x = Pi.single i 1 ∧ d i =
      if x ∈ R then c else a * ((rule x).card + δ))
    (hprice : ∀ x ∈ W, WithinPrice p a 0 (w x)) (hv : ∀ x ∈ W, v (w x) = x)
    (hout : ∀ x ∈ W \ R, ∀ y ∈ rule x, y ∈ W)
    (hpath : ∀ S ⊆ W \ R, S.Nonempty → ∃ x ∈ S, ∃ y ∈ rule x, y ∉ S)
    (he : ∀ x ∈ W \ R, ∃ e, v e = (rule x).card • x - (rule x).sum ∧
      f e = 0 ∧ Scaled p (a * δ) e)
    (ht : t ≤ c) (hz : ∀ i, t ≤ d i → f (Pi.single i 1) = 0)
    (hq : ∀ j, d j < t → ∀ u, v u = 0 → Scaled p (d j) u → f u = 0) :
    ∀ x ∈ W, f (w x) = 0 := by
  have root (x) (hx : x ∈ W) (hr : x ∈ R) : f (w x) = 0 := by
    obtain ⟨i, hi, hd⟩ := hw x hx
    rw [hi]
    exact hz i (by simpa [hd, hr] using ht)
  have mean (x) (hx : x ∈ W \ R) (hn : f (w x) ≠ 0) :
      (rule x).card • f (w x) = ((rule x).map (f ∘ w)).sum := by
    obtain ⟨i, hi, hd⟩ := hw x (mem_sdiff.mp hx).1
    simp only [(mem_sdiff.mp hx).2, ↓reduceIte] at hd
    have ht' : d i < t := lt_of_not_ge (fun h => hn (hi ▸ hz i h))
    obtain ⟨e, hval, he', he''⟩ := he x hx
    have hmem := hout x hx
    have hrel := projected_rule (s := rule x) rfl (hprice x (mem_sdiff.mp hx).1)
      (f := w) (fun y hy => hprice y (hmem y hy)) he''
    have hword : (rule x).map (v ∘ w) = rule x :=
      (Multiset.map_congr rfl (fun y hy => hv y (hmem y hy) :
        ∀ y ∈ rule x, (v ∘ w) y = id y)).trans (Multiset.map_id _)
    have heq : v ((rule x).card • w x - (((rule x).map w).sum + e)) = 0 := by
      rw [map_sub, map_nsmul, map_add, map_multiset_sum, Multiset.map_map, hword,
        hv _ (mem_sdiff.mp hx).1, hval, add_sub_cancel, sub_self]
    simpa only [map_sub, map_nsmul, map_add, map_multiset_sum, Multiset.map_map,
      he', add_zero, sub_eq_zero] using hq i ht' _ heq (hd.symm ▸ hrel)
  intro x hx
  have hfst := mixed_harmonic hout hpath (f ∘ w) root mean x hx
  have hsnd := mixed_harmonic hout hpath (fun y => -f (w y))
    (fun y hy hr => by simp [root y hy hr]) (fun y hy hn => by
      have hg := congrArg Neg.neg (mean y hy (by simpa using hn))
      simpa [Multiset.sum_map_neg, Function.comp_def] using hg) x hx
  exact le_antisymm hfst (neg_nonpos.mp hsnd)

end Levels

section TwoLevels

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
  {W R V S E F B : Finset G} {rule step : G → Multiset G} {p d : ι → ℝ}
  {a c δ t : ℝ} {v : (ι → ℤ) →ₗ[ℤ] G} {f : (ι → ℤ) →ₗ[ℤ] ℤ}

/-- A rule system with varying lengths, with its own alphabet and errors. -/
structure MixedRules (W R E : Finset G) (rule : G → Multiset G) : Prop where
  size : ∀ x ∈ W \ R, (rule x).card ≤ 9
  out : ∀ x ∈ W \ R, ∀ y ∈ rule x, y ∈ W
  path : ∀ S ⊆ W \ R, S.Nonempty → ∃ x ∈ S, ∃ y ∈ rule x, y ∉ S
  err : ∀ x ∈ W \ R, (rule x).card • x - (rule x).sum ∈ E

/-- A root pays the completion rate, all other letters pay for their rule. -/
noncomputable def letterCost (R : Finset G) (rule : G → Multiset G)
    (c δ : ℝ) (x : G) : ℝ :=
  if x ∈ R then c else (rule x).card + δ

omit [AddCommGroup G] in
private lemma letterCost_bounds (h : ∀ x ∈ W \ R, (rule x).card ≤ 9)
    (x : ↥W)
    (ha : 0 < a) (ha' : a ≤ 1) (hc : 12 ≤ c) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    0 < a * letterCost R rule (c / a) δ x ∧ a * letterCost R rule (c / a) δ x ≤ c := by
  unfold letterCost
  split
  · rw [mul_div_cancel₀ _ ha.ne']
    exact ⟨by linarith, le_rfl⟩
  next hr =>
    have hle : ((rule x).card : ℝ) ≤ 9 := by
      exact_mod_cast h x (mem_sdiff.mpr ⟨x.property, hr⟩)
    exact ⟨by positivity, (mul_le_of_le_one_left (by positivity) ha').trans (by linarith)⟩

lemma MixedRules.vanish (h : MixedRules W R E rule) (index : ↥W → ι)
    (hp : ∀ i, p (index i) = a) (ha : 0 < a)
    (hd : ∀ i, d (index i) = a * letterCost R rule (c / a) δ i)
    (hv : ∀ i, v (Pi.single (index i) 1) = i.val)
    (he : ∀ y ∈ E, ∃ e, v e = y ∧ f e = 0 ∧ Scaled p (a * δ) e)
    (ht : t ≤ c) (hz : ∀ i, t ≤ d i → f (Pi.single i 1) = 0)
    (hq : ∀ j, d j < t → ∀ u, v u = 0 → Scaled p (d j) u → f u = 0) :
    ∀ i, f (Pi.single (index i) 1) = 0 := by
  let w (x : G) : ι → ℤ := if h : x ∈ W then Pi.single (index ⟨x, h⟩) (1 : ℤ) else 0
  have hw (i : ↥W) : w i = Pi.single (index i) 1 := by simp [w, i.property]
  intro i
  rw [← hw]
  refine level_zero (v := v) (a := a) (δ := δ) w ?_ ?_ ?_ h.out h.path
    (fun x hx => he _ (h.err x hx)) ht hz hq i i.property
  · intro x hx
    refine ⟨index ⟨x, hx⟩, hw ⟨x, hx⟩, ?_⟩
    rw [hd]
    simp only [letterCost]
    split
    · exact mul_div_cancel₀ _ ha.ne'
    rfl
  · intro x hx
    rw [hw ⟨x, hx⟩]
    exact WithinPrice.letter _ (by rwa [hp]) (hp _).le
  intro x hx
  rw [hw ⟨x, hx⟩, hv]

/-- The compressed alphabet includes every root of the original system. The words at the
original letters have length at most three. Their sums satisfy the original ternary relations
up to E. -/
structure TripleSubstitution (W R E X : Finset G) (r w : G → Multiset G) : Prop where
  sub : W ⊆ X
  roots : X ∩ R ⊆ W
  fixed : ∀ x ∈ W, w x = {x}
  len : ∀ x ∈ X, (w x).card ≤ 3
  letters : ∀ x ∈ X, ∀ y ∈ w x, y ∈ W
  size : ∀ x ∈ X \ R, (r x).card = 3
  out : ∀ x ∈ X \ R, ∀ y ∈ r x, y ∈ X
  path : ∀ T ⊆ X \ R, T.Nonempty → ∃ x ∈ T, ∃ y ∈ r x, y ∉ T
  err : ∀ x ∈ X \ R, (3 : ℕ) • (w x).sum - ((r x).map (fun y => (w y).sum)).sum ∈ E

/-- The price list for a second alphabet can come either from its own rules or from tripling
both sides of the original ternary test. Only the lengths of the price words are used. -/
def ProjectedRules (W R E : Finset G) (prices : G → Multiset G) : Prop :=
  MixedRules W R E prices ∨ ∃ X r w, TripleSubstitution W R E X r w ∧
    ∀ x ∈ W \ R, (prices x).card = 9

/-- Each price word away from the roots has length at most nine. -/
lemma ProjectedRules.size (h : ProjectedRules W R E rule) :
    ∀ x ∈ W \ R, (rule x).card ≤ 9 := by
  rcases h with h | ⟨_, _, _, _, h⟩
  · exact h.size
  exact fun x hx => (h _ hx).le

omit [DecidableEq ι] [AddCommGroup G] [DecidableEq G] in
private lemma short_within {s : Multiset G} {g : G → ι → ℤ} (h : s.card ≤ 3)
    (hp : ∀ x ∈ s, WithinPrice p 1 0 (g x)) :
    WithinPrice p 3 0 (s.map g).sum := by
  intro l z hl hl' hz
  let u := s.map (evaluation p z ∘ g)
  have hu (y) (hy : y ∈ u) : l ≤ y ∧ y ≤ l + 1 := by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    simpa using hp _ hx l z hl hl' hz
  have hmul := Multiset.card_nsmul_le_sum (s := u) (a := l) (fun y hy => (hu y hy).1)
  have hcard := Multiset.sum_le_card_nsmul u (l + 1) (fun y hy => (hu y hy).2)
  have he : (u.card : ℝ) ≤ 3 := by exact_mod_cast (show u.card ≤ 3 by simpa [u] using h)
  rw [nsmul_eq_mul] at hmul hcard
  rw [map_multiset_sum, Multiset.map_map]
  change l * 3 - 0 ≤ u.sum ∧ u.sum ≤ (l + 1) * 3 + 0
  constructor
  · linarith only [hmul, mul_le_mul_of_nonpos_right he hl']
  linarith only [hcard, mul_le_mul_of_nonneg_right he (show 0 ≤ l + 1 by linarith)]

/-- The vanishing tests force the functional to vanish on every indexed letter. -/
lemma ProjectedRules.vanish (h : ProjectedRules W R E rule) (index : ↥W → ι)
    (hp : ∀ i, p (index i) = 1)
    (hd : ∀ i, d (index i) = 1 * letterCost R rule (c / 1) δ i)
    (hv : ∀ i, v (Pi.single (index i) 1) = i.val)
    (he : ∀ y ∈ E, ∃ e, v e = y ∧ f e = 0 ∧ Scaled p (1 * δ) e)
    (ht : t ≤ c) (hz : ∀ i, t ≤ d i → f (Pi.single i 1) = 0)
    (hq : ∀ j, d j < t → ∀ u, v u = 0 → Scaled p (d j) u → f u = 0) :
    ∀ i, f (Pi.single (index i) 1) = 0 := by
  rcases h with h | ⟨X, r, w, sub, cost⟩
  · exact h.vanish index hp one_pos hd hv he ht hz hq
  by_cases cheap : ∃ j : ↥W, d (index j) < t
  case neg => exact fun i => hz _ (le_of_not_gt (fun hi => cheap ⟨i, hi⟩))
  obtain ⟨j, hj⟩ := cheap
  have dj : d (index j) = 3 * ((3 : ℝ) + δ / 3) := by
    have hj' : j.val ∉ R := by
      intro h
      rw [hd, letterCost, ite_eq_left h, div_one, one_mul] at hj
      exact hj.not_ge ht
    rw [hd, letterCost, ite_eq_right hj', cost _ (mem_sdiff.mpr ⟨j.property, hj'⟩)]
    push_cast
    ring
  let g (x : G) : ι → ℤ := if h : x ∈ W then Pi.single (index ⟨x, h⟩) 1 else 0
  let z (x : G) := ((w x).map g).sum
  have hg (i : ↥W) : g i = Pi.single (index i) 1 := by simp [g, i.property]
  have fixed (i : ↥W) : z i = Pi.single (index i) 1 := by
    simp [z, sub.fixed i i.property, hg]
  have val (x) (hx : x ∈ X) : v (z x) = (w x).sum := by
    unfold z
    rw [map_multiset_sum, Multiset.map_map]
    have h : (w x).map (v ∘ g) = w x := by
      refine (Multiset.map_congr rfl (g := id) ?_).trans (Multiset.map_id _)
      intro y hy
      simp only [Function.comp_apply, hg ⟨y, sub.letters x hx y hy⟩, hv, id_eq]
    rw [h]
  have price (x) (hx : x ∈ X) : WithinPrice p 3 0 (z x) := by
    refine short_within (sub.len x hx) ?_
    intro y hy
    rw [hg ⟨y, sub.letters x hx y hy⟩]
    exact WithinPrice.letter _ (by rw [hp]; exact one_pos) (hp _).le
  have root (x) (hx : x ∈ X) (hr : x ∈ R) : f (z x) = 0 := by
    let i : ↥W := ⟨x, sub.roots (mem_inter.mpr ⟨hx, hr⟩)⟩
    rw [fixed i]
    exact hz _ (by simpa [hd, letterCost, i, hr] using ht)
  have mean (x) (hx : x ∈ X \ R) (_ : f (z x) ≠ 0) :
      (r x).card • f (z x) = ((r x).map (f ∘ z)).sum := by
    obtain ⟨e, ve, fe, pe⟩ := he _ (sub.err x hx)
    rw [show (1 : ℝ) * δ = 3 * (δ / 3) by ring] at pe
    have rel := projected_rule (sub.size x hx) (price x (mem_sdiff.mp hx).1)
      (f := z) (fun y hy => price y (sub.out x hx y hy)) pe
    have eq : (r x).map (v ∘ z) = (r x).map (fun y => (w y).sum) :=
      Multiset.map_congr rfl (fun y hy => val y (sub.out x hx y hy))
    have ker : v ((3 : ℕ) • z x - (((r x).map z).sum + e)) = 0 := by
      rw [map_sub, map_nsmul, val _ (mem_sdiff.mp hx).1, map_add,
        map_multiset_sum, Multiset.map_map, eq, ve, add_sub_cancel, sub_self]
    rw [sub.size x hx]
    simpa only [map_sub, map_nsmul, map_add, map_multiset_sum, Multiset.map_map,
      fe, add_zero, sub_eq_zero] using hq _ hj _ ker (by rw [dj]; simpa using rel)
  intro i
  rw [← fixed]
  have hi := sub.sub i.property
  have hfst := mixed_harmonic sub.out sub.path (f ∘ z) root mean i hi
  have hsnd := mixed_harmonic sub.out sub.path (fun y => -f (z y))
    (fun y hy hr => by simp [root y hy hr]) (fun y hy hn => by
      have h' := congrArg Neg.neg (mean y hy (by simpa using hn))
      simpa [Multiset.sum_map_neg, Function.comp_def] using h') i hi
  exact le_antisymm hfst (neg_nonpos.mp hsnd)

/-- First pay for the old alphabet W and then for the new alphabet V. Only the errors for the
second system may use letters in W. The price a of the old letters disappears except on their
roots. -/
theorem mixed_box_price [Finite G] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Fin 3 → Finset G} {K : ℝ}
    (hne : ∀ j, (U j).Nonempty) (hu : ClosedBox U)
    (v : (↥W ⊕ ↥V ⊕ κ → ℤ) →ₗ[ℤ] G)
    (hw : ∀ i : ↥W, v (Pi.single (.inl i) 1) = i.val)
    (hv : ∀ i : ↥V, v (Pi.single (.inr (.inl i)) 1) = i.val)
    (p : κ → ℝ) (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (hK : 2 ≤ K) (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (old : MixedRules W R E rule) (new : ProjectedRules V S F step)
    (x : Fin 3 → G) (hcov : ∀ i, U i ⊆ {x i} + B) :
    let q : ↥W ⊕ ↥V ⊕ κ → ℝ := Sum.elim (fun _ => a) (Sum.elim (fun _ => 1) p)
    (∀ y ∈ E, ∃ e, v e = y ∧ (∀ i, e (.inl i) = 0) ∧
      (∀ i, e (.inr (.inl i)) = 0) ∧ Scaled q (a * δ) e) →
    (∀ y ∈ F, ∃ e, v e = y ∧ (∀ i, e (.inr (.inl i)) = 0) ∧ Scaled q δ e) →
    Liftable v q (fun _ => False) K B →
    ((Nat.card G).minFac : ℝ) * ∏ k, p k ≤
      (∏ y ∈ W, letterCost R rule (6 * K / a) δ y) *
      (∏ z ∈ V, letterCost S step (6 * K) δ z) * (6 * K) ^ Fintype.card κ := by
  intro q hE hF hB
  let τ := ↥W ⊕ ↥V ⊕ κ
  let c := 6 * K
  have hc : 12 ≤ c := by unfold c; linarith
  have hc' : 0 < c := by linarith
  let d : τ → ℝ := Sum.elim (fun i => a * letterCost R rule (c / a) δ i)
    (Sum.elim (fun j => 1 * letterCost S step (c / 1) δ j) (fun _ => c))
  have hd (i) : 0 < d i ∧ d i ≤ c := by
    rcases i with i | i | i
    · exact letterCost_bounds old.size i ha ha' hc hδ hδ'
    · exact letterCost_bounds new.size i one_pos le_rfl hc hδ hδ'
    exact ⟨hc', le_rfl⟩
  have hq (i) : 0 < q i ∧ q i ≤ c := by
    have h : 1 ≤ c := by linarith
    rcases i with i | i | i
    · exact ⟨ha, ha'.trans h⟩
    · exact ⟨one_pos, h⟩
    exact ⟨(hp i).1, (hp i).2.trans h⟩
  have lift (i) (a) (ha : a ∈ U i) : ∃ e, v e = a - x i ∧ Scaled q K e := by
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp (hcov i ha)
    obtain ⟨e, hfst, _, hsnd⟩ := hB z hz
    exact ⟨e, by rw [mem_singleton.mp hy, add_sub_cancel_left, hfst], hsnd⟩
  choose! liftWord hWord hwPrice using lift
  have price (u z : Fin 3 → G) (hu : ∀ j, u j ∈ U j) (hz : ∀ j, z j ∈ U j) :
      Scaled q (6 * K) ((∑ j, liftWord j (z j)) - ∑ j, liftWord j (u j)) := by
    intro l g hl hl' hg
    let f := evaluation q g
    have le (y : Fin 3 → G) (hy : ∀ j, y j ∈ U j) :
        |f (∑ j, liftWord j (y j))| ≤ 3 * K := by
      rw [map_sum]
      apply le_trans (abs_sum_le_sum_abs _ _)
      simpa using (sum_le_sum (s := univ) (f := fun j => |f (liftWord j (y j))|) (g := fun _ => K)
        (fun j _ => hwPrice j _ (hy j) l g hl hl' hg))
    change |f _| ≤ _
    rw [map_sub]
    exact (abs_sub _ _).trans (by linarith only [le z hz, le u hu])
  have h : ((Nat.card G).minFac : ℝ) * ∏ i, q i ≤ ∏ i, d i := by
    refine box_levels hne hu v hq hc' hd (fun i => Pi.single i 1) ?_ x liftWord hWord price
    intro t ht f hz hrel u
    have gen (k : κ) : f (Pi.single (.inr (.inr k)) 1) = 0 := hz _ ht
    have w (i : ↥W) : f (Pi.single (.inl i) 1) = 0 := by
      refine old.vanish (v := v) (δ := δ) Sum.inl (fun _ => rfl) ?_ (fun _ => rfl)
        hw ?_ ht hz hrel i
      · exact ha
      intro y hy
      obtain ⟨e, he, he₁, he₂, he₃⟩ := hE y hy
      refine ⟨e, he, on_generators f e ?_, he₃⟩
      rintro (j | j | k)
      · exact Or.inl (he₁ j)
      · exact Or.inl (he₂ j)
      exact Or.inr (gen k)
    have z (i : ↥V) : f (Pi.single (.inr (.inl i)) 1) = 0 := by
      refine new.vanish (v := v) (δ := δ) (fun j => .inr (.inl j)) (fun _ => rfl)
        (fun _ => rfl) hv ?_ ht hz hrel i
      intro y hy
      obtain ⟨e, he, he₁, he₂⟩ := hF y hy
      refine ⟨e, he, on_generators f e ?_, by simpa only [one_mul] using he₂⟩
      rintro (j | j | k)
      · exact Or.inr (w j)
      · exact Or.inl (he₁ j)
      exact Or.inr (gen k)
    apply on_generators
    rintro (j | j | k)
    · exact Or.inr (w j)
    · exact Or.inr (z j)
    exact Or.inr (gen k)
  simp only [q, d, τ, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul,
    div_one, prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, prod_coe_sort,
    one_pow, c] at h
  apply le_of_mul_le_mul_left _ (show 0 < a ^ W.card by positivity)
  convert h using 1 <;> ring

end TwoLevels

end TripleSums
