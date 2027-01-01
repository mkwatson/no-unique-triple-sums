/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Digits
public import TripleSums.Matching

/-!
We count signed sums with different radices at different letters and bound the cost of
adjoining fractions. (Section 4 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

section Core

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Directed substitution rule `k • x ≈ y + w` with `w ∈ (k -
  1) • V` and error in `Cost2 E₀ P
L`. -/
def Arrow (V E₀ P : Finset G) (k L : ℕ) (x y : G) : Prop :=
  ∃ w ∈ (k - 1) • V, Cost2 E₀ P L (k • x - (y + w))

/-- Directed rule edge `x → y` inside `V` at radix `k x`. -/
def Links (k : G → ℕ) (V E₀ P : Finset G) (L : ℕ) (x y : G) : Prop :=
  y ∈ V ∧ Arrow V E₀ P (k x) L x y

private def path (E : G → G → Prop) (V : Finset G) (a : G) : ℕ → G → Prop
  | 0, x => x = a ∨ x = 0
  | n + 1, x => ∃ y ∈ V, E x y ∧ path E V a n y

omit [DecidableEq G] in
private lemma distances {V : Finset G} {a : G} (E : G → G → Prop)
    (he : ∀ U ⊆ V, U.Nonempty → a ∉ U → 0 ∉ U → ∃ z ∈ U,
      ∃ b ∈ V, b ∉ U ∧ E z b) :
    ∃ f : G → ℕ, ∀ x ∈ V, x ≠ a → x ≠ 0 → ∃ y ∈ V,
      E x y ∧ f x = f y + 1 := by
  classical
  let H (x : G) (n : ℕ) := path E V a n x
  have ha (x : G) (hx : x ∈ V) : ∃ n, H x n := by
    let U := V.filter fun z => ¬ ∃ n, H z n
    by_contra bad
    have hU_notMem : a ∉ U := fun h => (mem_filter.mp h).2 ⟨0, by simp [H, path]⟩
    have hU_notMem' : 0 ∉ U := fun h => (mem_filter.mp h).2 ⟨0, by simp [H, path]⟩
    obtain ⟨z, hz, b, hb, hn, e⟩ := he U (filter_subset _ _) ⟨x,
      mem_filter.mpr ⟨hx, bad⟩⟩ hU_notMem hU_notMem'
    have : ∃ n, H b n := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hb, h⟩)
    obtain ⟨n, h⟩ := this
    exact (mem_filter.mp hz).2 ⟨n + 1, by unfold H; rw [path]; exact ⟨b, hb, e, h⟩⟩
  let f := fun x => if h : x ∈ V then Nat.find (ha x h) else 0
  have hf (x) (hx : x ∈ V) : H x (f x) := by
    rw [show f x = Nat.find (ha x hx) by simp [f, hx]]
    exact Nat.find_spec (ha x hx)
  have hm (x) (hx : x ∈ V) {n} (hn : H x n) : f x ≤ n := by
    rw [show f x = Nat.find (ha x hx) by simp [f, hx]]
    exact Nat.find_min' (ha x hx) hn
  refine ⟨f, fun x hx n₁ n₂ => ?_⟩
  have h := hf x hx
  cases e : f x with
  | zero => simp [e, H, path, n₁, n₂] at h
  | succ n =>
    unfold H at h
    rw [e, path] at h
    obtain ⟨y, hy, ex, ey⟩ := h
    have hmSpec := hm y hy (n := n) ey
    have hmSpec' := hm x hx (n := f y + 1) (by unfold H; rw [path]; exact ⟨y, hy, ex, hf y hy⟩)
    exact ⟨y, hy, ex, by omega⟩

omit [DecidableEq G] in
private lemma cut_levels_base {V : Finset G} {a : G} {d k base : ℕ}
    (E : G → G → Prop) (hd : 0 < d) (hk : k < base)
    (he : ∀ U ⊆ V, U.Nonempty → a ∉ U → 0 ∉ U → ∃ z ∈ U,
      ∃ b ∈ V, b ∉ U ∧ E z b) :
    ∃ R : Finset G, a ∈ R ∧ 0 ∈ R ∧ d * R.card ≤ V.card + 2 * d ∧
      ∃ w : G → ℕ, (∀ x, w x ≤ base ^ d) ∧
        ∀ x ∈ V, x ∉ R → ∃ y ∈ V, E x y ∧ k * w x < w y := by
  classical
  obtain ⟨f, hf⟩ := distances E he
  let g := fun x => f x % d
  let B := fun j => V.filter fun x => g x = j
  obtain ⟨j, hj, hm⟩ := (range d).exists_min_image (fun i => (B i).card)
    (nonempty_range_iff.mpr hd.ne')
  have hj' := mem_range.mp hj
  have hb : d * (B j).card ≤ V.card := calc
    _ = ∑ _i ∈ range d, (B j).card := by simp
    _ ≤ ∑ i ∈ range d, (B i).card := sum_le_sum hm
    _ ≤ V.card := by unfold B; rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
  let e := fun x => if g x < j then g x + d - j else g x - j
  have lt (x) : e x < d := by
    have : g x < d := Nat.mod_lt _ hd
    unfold e
    split <;> omega
  let w := fun x => base ^ (d - e x)
  refine ⟨insert a (insert 0 (B j)), by simp, by simp, ?_, w,
    fun x => Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _), ?_⟩
  · have := Nat.mul_le_mul_left d ((card_insert_le a _).trans
      (Nat.add_le_add_right (card_insert_le 0 (B j)) _))
    simp only [Nat.mul_add, mul_one] at this
    omega
  intro x hx hn
  simp only [mem_insert, B, mem_filter, hx, true_and, not_or] at hn
  obtain ⟨y, hy, h, eq⟩ := hf x hx hn.1 hn.2.1
  have eg : g x = (g y + 1) % d := by unfold g; rw [eq, Nat.mod_add_mod]
  have hstep : e x = e y + 1 := by
    have hy' : g y < d := Nat.mod_lt _ hd
    have ex : g x ≠ j := hn.2.2
    by_cases hu : g y + 1 < d
    · rw [Nat.mod_eq_of_lt hu] at eg
      unfold e
      split <;> split <;> omega
    · rw [show g y + 1 = d by omega, Nat.mod_self] at eg
      unfold e
      split <;> split <;> omega
  refine ⟨y, hy, h, ?_⟩
  have hbpos : 0 < base := by omega
  unfold w
  have := lt x
  rw [show d - e y = d - e x + 1 by omega, pow_succ']
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

private def weight (w : G → ℕ) (s : Multiset G) : ℕ := (s.map w).sum

private lemma normal_mixed {V E₀ P R : Finset G} {k : G → ℕ} {T L n : ℕ}
    (hE₀_mem : (0 : G) ∈ E₀) (hk : ∀ x, 0 < k x) (w : G → ℕ) (hw : ∀ x, w x ≤ T)
    (rule : ∀ x ∈ V, x ∉ R → ∃ y ∈ V, Arrow V E₀ P (k x) L x y ∧ k x * w x < w y)
    (j : ℕ) (s : Multiset G) (hs : ∀ z ∈ s, z ∈ V) (hc : s.card = n)
    (budget : n * T ≤ weight w s + j) :
    ∃ u : Multiset G, u.card = n ∧ (∀ z ∈ u, z ∈ V) ∧
      (∀ z, z ∉ R → u.count z < k z) ∧ Cost2 E₀ P (j * L) (s.sum - u.sum) := by
  classical
  induction j using Nat.strong_induction_on generalizing s with
  | h j ih =>
    by_cases done : ∀ z, z ∉ R → s.count z < k z
    · exact ⟨s, hc, hs, done, by rw [sub_self]; exact Cost2.zero hE₀_mem _ _⟩
    push Not at done
    obtain ⟨x, nx, many⟩ := done
    have hx := hs x (Multiset.count_pos.mp ((hk x).trans_le many))
    obtain ⟨y, hy, ⟨v, hv, he⟩, gain⟩ := rule x hx nx
    obtain ⟨b, hb, sub, hbsum⟩ := exists_multiset_of_mem_nsmul hv
    have le : Multiset.replicate (k x) x ≤ s := by
      apply Multiset.le_iff_count.mpr
      intro a
      rw [Multiset.count_replicate]
      split
      · subst a; exact many
      exact Nat.zero_le _
    obtain ⟨c, rfl⟩ := exists_add_of_le le
    let u := (y ::ₘ b) + c
    have hu : ∀ z ∈ u, z ∈ V := by
      intro z hz
      rcases Multiset.mem_add.mp hz with hz | hz
      · rcases Multiset.mem_cons.mp hz with rfl | hz
        · exact hy
        exact sub _ hz
      exact hs _ (Multiset.mem_add.mpr (.inr hz))
    have hpos := hk x
    have hcu : u.card = n := by
      simp only [Multiset.card_add, Multiset.card_replicate] at hc
      simp only [u, Multiset.card_add, Multiset.card_cons, hb]
      omega
    have up : weight w u ≤ n * T := by
      have h := Multiset.sum_le_card_nsmul (u.map w) T (by
        intro a ha
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp ha
        exact hw _)
      rwa [Multiset.card_map, hcu, smul_eq_mul] at h
    have inc : weight w (Multiset.replicate (k x) x + c) < weight w u := by
      simp only [weight, u, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, smul_eq_mul, Multiset.map_cons, Multiset.sum_cons]
      omega
    obtain ⟨v', hv', hv'', cap, cost⟩ := ih (j - 1) (by omega) u hu hcu (by omega)
    refine ⟨v', hv', hv'', cap, ?_⟩
    have eq : (Multiset.replicate (k x) x + c).sum - v'.sum =
        k x • x - (y + b.sum) + (u.sum - v'.sum) := by
      simp only [u, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_cons]
      abel
    rw [eq, show j * L = L + (j - 1) * L by
      rw [add_comm L, ← Nat.succ_mul, show (j - 1).succ = j by omega]]
    rw [hbsum]
    exact he.plus cost

private lemma centered {U : Finset G} (s : Multiset G) (hs : ∀ z ∈ s, z ∈ U) (a : G) :
    s.sum - s.card • a = ∑ z ∈ U, s.count z • (z - a) := by
  have sub : s.toFinset ⊆ U := fun z hz => hs _ (Multiset.mem_toFinset.mp hz)
  rw [← sum_subset sub (f := fun z => s.count z • (z - a)) (fun z _ hn =>
    by simp [Multiset.count_eq_zero.mpr (fun h => hn (Multiset.mem_toFinset.mpr h))])]
  rw [← Finset.sum_multiset_map_count s (fun z => z - a)]
  clear sub hs
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons,
      Multiset.sum_cons, ← ih, succ_nsmul]
    abel

omit [AddCommGroup G] [DecidableEq G] in
private lemma trap_roots {d : ℕ} (E : G → G → Prop) (V : Finset G)
    (big : ∀ U ⊆ V, U.Nonempty → Trap E U → d ≤ U.card) :
    ∃ B : Finset G, d * B.card ≤ V.card ∧
      ∀ U ⊆ V, U.Nonempty → Trap E U → ∃ a ∈ U, a ∈ B := by
  classical
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    let F := V.powerset.filter fun U => U.Nonempty ∧ Trap E U
    by_cases ok : F.Nonempty
    case neg =>
      exact ⟨∅, by simp, fun U hu ne ht => (ok ⟨U,
        mem_filter.mpr ⟨mem_powerset.mpr hu, ne, ht⟩⟩).elim⟩
    obtain ⟨U, hu, minimal⟩ := F.exists_min_image card ok
    obtain ⟨u, ne, ct⟩ := mem_filter.mp hu
    have uv := mem_powerset.mp u
    obtain ⟨a, ha⟩ := ne
    have lt : V \ U ⊂ V := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨a, uv ha, fun h => (mem_sdiff.mp h).2 ha⟩
    obtain ⟨B, hb, hit⟩ := ih _ lt (fun W h => big W (h.trans sdiff_subset))
    refine ⟨insert a B, ?_, fun W hw wn wt => ?_⟩
    · have h := Nat.mul_le_mul_left d (card_insert_le a B)
      rw [mul_add, mul_one] at h
      have := big U uv ⟨a, ha⟩ ct
      have := card_sdiff_add_card_eq_card uv
      omega
    by_cases hn : (U ∩ W).Nonempty
    · have i : Trap E (U ∩ W) := fun x hx y hy => mem_inter.mpr
        ⟨ct x (mem_inter.mp hx).1 y hy, wt x (mem_inter.mp hx).2 y hy⟩
      have l := minimal (U ∩ W) (mem_filter.mpr
        ⟨mem_powerset.mpr (inter_subset_left.trans uv), hn, i⟩)
      have eq := eq_of_subset_of_card_le inter_subset_left l
      exact ⟨a, (mem_inter.mp (show a ∈ U ∩ W by rwa [eq])).2, mem_insert_self _ _⟩
    have sub : W ⊆ V \ U := fun x hx => mem_sdiff.mpr
      ⟨hw hx, fun h => hn ⟨x, mem_inter.mpr ⟨h, hx⟩⟩⟩
    obtain ⟨b, bw, bb⟩ := hit W sub wn wt
    exact ⟨b, bw, mem_insert_of_mem bb⟩

private lemma outsider {U V : Finset G} {n : ℕ} {w : G}
    (hw : w ∈ n • V) (hn : w ∉ n • U) :
    ∃ z ∈ V, z ∉ U ∧ ∃ b ∈ (n - 1) • V, w = z + b := by
  obtain ⟨s, hsc, hsm, hss⟩ := exists_multiset_of_mem_nsmul hw
  have hex : ∃ z ∈ s, z ∉ U := by
    by_contra hall
    push Not at hall
    exact hn (hss ▸ multiset_sum_mem_nsmul hsc hall)
  obtain ⟨z, hzs, hzU⟩ := hex
  have hpos : 0 < n := by rw [← hsc]; exact Multiset.card_pos_iff_exists_mem.mpr ⟨z, hzs⟩
  refine ⟨z, hsm z hzs, hzU, (s.erase z).sum, ?_, ?_⟩
  · apply multiset_sum_mem_nsmul
    · rw [Multiset.card_erase_of_mem hzs, hsc]; rfl
    · intro x hx; exact hsm x (Multiset.mem_of_mem_erase hx)
  · rw [← hss, ← Multiset.sum_cons, Multiset.cons_erase hzs]

private lemma separate_roots (R : Finset G) (s : Multiset G) :
    ∃ u ≤ s, (∀ a ∈ u, a ∉ R) ∧ s.sum - u.sum ∈ s.card • (insert 0 R) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp, by simp⟩
  | @cons a s ih =>
    obtain ⟨u, hu, no, mem⟩ := ih
    rw [Multiset.card_cons, Multiset.sum_cons, succ_nsmul]
    by_cases ha : a ∈ R
    · refine ⟨u, hu.trans (Multiset.le_cons_self _ _), no, ?_⟩
      rw [show a + s.sum - u.sum = s.sum - u.sum + a by abel]
      exact add_mem_add mem (mem_insert_of_mem ha)
    refine ⟨a ::ₘ u, Multiset.cons_le_cons _ hu, ?_, ?_⟩
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact ha
      exact no _ hz
    rw [Multiset.sum_cons, add_sub_add_left_eq_sub, ← add_zero (s.sum - u.sum)]
    exact add_mem_add mem (mem_insert_self _ _)

private lemma denominator {U E₀ P : Finset G} {k : G → ℕ} {x a : G} {d L : ℕ}
    (hE₀_mem : (0 : G) ∈ E₀) (hsym : ∀ z ∈ E₀, -z ∈ E₀)
    (lo : ∀ z, 0 < k z) (hi : ∀ z, k z ≤ 6)
    (hd : 0 < d) (small : U.card < d) (nz : (0 : G) ∉ U)
    (ha : a ∈ U) (hx : x ∈ U)
    (esc : ∀ W ⊆ U, W.Nonempty → a ∉ W → 0 ∉ W →
      ∃ z ∈ W, ∃ b ∈ U, b ∉ W ∧ Arrow U E₀ P (k z) L z b) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 6 ^ d ∧
      Cost2 E₀ P (2 * (6 ^ d * 7 ^ d * L)) (j • (x - a)) := by
  classical
  obtain ⟨R, ar, zr, size, w, hw, rules⟩ := cut_levels_base _ hd (by decide : 6 < 7) esc
  have sr : R.card ≤ 2 := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_left d (show 3 ≤ R.card by omega)
    omega
  have inside (z) (hz : z ∈ U) (ne : z ≠ a) : z ∉ R := by
    intro hr
    have az : a ≠ 0 := by rintro rfl; exact nz ha
    have zz : z ≠ 0 := by rintro rfl; exact nz hz
    have sub : ({z, a, 0} : Finset G) ⊆ R := insert_subset hr
      (insert_subset ar (singleton_subset_iff.mpr zr))
    have h := (card_le_card sub).trans sr
    simp [ne, zz, az] at h
  let N := 6 ^ d
  let T := N * 7 ^ d * L
  have make (i : Fin (N + 1)) :
      ∃ s : Multiset G, s.card = N ∧ (∀ z ∈ s, z ∈ U) ∧
        (∀ z ∈ U, z ≠ a → s.count z < k z) ∧
        Cost2 E₀ P T (i.val • (x - a) - (s.sum - N • a)) := by
    let m := Multiset.replicate i.val x + Multiset.replicate (N - i.val) a
    have le : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
    have sz : m.card = N := by simp [m, Nat.add_sub_of_le le]
    have sub : ∀ z ∈ m, z ∈ U := by
      intro z hz
      rcases Multiset.mem_add.mp hz with h | h
      · exact (Multiset.eq_of_mem_replicate h).symm ▸ hx
      · exact (Multiset.eq_of_mem_replicate h).symm ▸ ha
    obtain ⟨s, hc, hs, cap, e⟩ := normal_mixed hE₀_mem lo w hw (fun z hz nz' => by
      obtain ⟨y, hy, e, up⟩ := rules z hz nz'
      exact ⟨y, hy, e, lt_of_le_of_lt (Nat.mul_le_mul_right _ (hi z)) up⟩)
      (N * 7 ^ d) m sub sz (by omega)
    refine ⟨s, hc, hs, fun z hz ne => cap z (inside z hz ne), ?_⟩
    rw [show i.val • (x - a) - (s.sum - N • a) = m.sum - s.sum by
      simp only [m, Multiset.sum_add, Multiset.sum_replicate, smul_sub]
      nth_rw 1 [show N • a = i.val • a + (N - i.val) • a by rw [← add_smul,
        Nat.add_sub_of_le le]]
      abel]
    exact e
  choose s hc hs cap e using make
  let f (i : Fin (N + 1)) (z : U) : Fin 6 :=
    ⟨(s i).count z.val % 6, Nat.mod_lt _ (by decide)⟩
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) small.le))
  have same : (s i).sum - N • a = (s j).sum - N • a := by
    have u (b) := centered (s b) (hs b) a
    simp only [hc] at u
    rw [u, u]
    apply sum_congr rfl
    intro z hz
    by_cases h : z = a
    · simp [h]
    have eq' := congrArg Fin.val (congrFun eq ⟨z, hz⟩)
    simp only [f, Nat.mod_eq_of_lt ((cap i z hz h).trans_le (hi z)),
      Nat.mod_eq_of_lt ((cap j z hz h).trans_le (hi z))] at eq'
    rw [eq']
  have diff := (e i).minus hsym (e j)
  rw [same, sub_sub_sub_cancel_right] at diff
  have decr (l m : ℕ) (le : m ≤ l) : (l - m) • (x - a) = l • (x - a) - m • (x - a) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← add_smul, Nat.sub_add_cancel le]
  rw [two_mul]
  rcases lt_or_gt_of_ne ne with h | h
  · have lt : i.val < j.val := h
    refine ⟨j.val - i.val, by omega, show j.val - i.val ≤ N by omega, ?_⟩
    rw [decr _ _ lt.le]
    exact diff.rev hsym
  · have lt : j.val < i.val := h
    refine ⟨i.val - j.val, by omega, show i.val - j.val ≤ N by omega, ?_⟩
    rw [decr _ _ lt.le]
    exact diff

private lemma restrict_rule {U V E₀ P : Finset G} {k : G → ℕ} {L : ℕ} {x a : G}
    (ct : Trap (Links k V E₀ P L) U) (xU : x ∈ U) (link : Links k V E₀ P L x a) :
    Arrow U E₀ P (k x) L x a := by
  obtain ⟨ha, w, hw, err⟩ := link
  refine ⟨w, ?_, err⟩
  by_contra hn
  obtain ⟨z, hz, nz, b, hb, rfl⟩ := outsider hw hn
  have pos : 0 < k x - 1 := by
    by_contra h
    push Not at h
    rw [Nat.eq_zero_of_le_zero h, zero_smul, mem_zero] at hw
    exact hn (by rw [Nat.eq_zero_of_le_zero h, zero_smul, mem_zero]; exact hw)
  apply nz
  apply ct x xU z
  refine ⟨hz, b + a, ?_, ?_⟩
  · have hm := add_mem_add hb ha
    rwa [← succ_nsmul, Nat.sub_add_cancel pos] at hm
  · rwa [show z + (b + a) = a + (z + b) by abel]

private lemma trap_size {V E₀ P R : Finset G} {k : G → ℕ} {d L : ℕ}
    (hE₀_mem : (0 : G) ∈ E₀) (hsym : ∀ z ∈ E₀, -z ∈ E₀)
    (lo : ∀ x, 0 < k x) (hi : ∀ x, k x ≤ 6) (hd : 0 < d) (zr : (0 : G) ∈ R)
    (move : ∀ x ∈ V \ R, ∃ y, y ≠ x ∧ Links k V E₀ P L x y)
    (far : ∀ x ∈ V \ R, ∀ a ∈ V, x ≠ a → ∀ j : ℕ, 0 < j → j ≤ 6 ^ d →
      ¬ Cost2 E₀ P (2 * (6 ^ d * 7 ^ d * L)) (j • (x - a)))
    (U : Finset G) (hu : U ⊆ V \ R) (un : U.Nonempty) (ct : Trap (Links k V E₀ P L) U) :
    d ≤ U.card := by
  classical
  let E := Links k V E₀ P L
  let F := U.powerset.filter fun W => W.Nonempty ∧ Trap E W
  obtain ⟨W, hw, hm⟩ := F.exists_min_image card
    ⟨U, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, un, ct⟩⟩
  obtain ⟨sw, ⟨x, hx⟩, wc⟩ := mem_filter.mp hw
  have wu := mem_powerset.mp sw
  have xv := hu (wu hx)
  obtain ⟨a, ne, h⟩ := move x xv
  have ha := wc x hx a h
  apply le_trans _ (card_le_card wu)
  by_contra sm
  push Not at sm
  have nz : (0 : G) ∉ W := fun h' => (mem_sdiff.mp (hu (wu h'))).2 zr
  have esc : ∀ J ⊆ W, J.Nonempty → a ∉ J → (0 : G) ∉ J →
      ∃ z ∈ J, ∃ b ∈ W, b ∉ J ∧ Arrow W E₀ P (k z) L z b := by
    intro J sub jn aj _
    by_contra no
    push Not at no
    have jc : Trap E J := fun z hz b l => Classical.byContradiction fun n =>
      no z hz b (wc _ (sub hz) _ l) n (restrict_rule wc (sub hz) l)
    have le := hm J (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans wu), jn, jc⟩)
    exact aj (eq_of_subset_of_card_le sub le ▸ ha)
  obtain ⟨j, hj, b, e⟩ := denominator hE₀_mem hsym lo hi hd sm nz ha hx esc
  exact far _ xv _ h.1 ne.symm _ hj b e

private lemma powers {V E₀ P R : Finset G} {k : G → ℕ} {d L : ℕ}
    (hi : ∀ x, k x ≤ 6) (hd : 0 < d) (zero : (0 : G) ∈ V)
    (big : ∀ U ⊆ V \ R, U.Nonempty → Trap (Links k V E₀ P L) U → d ≤ U.card) :
    ∃ B : Finset G, d * B.card ≤ 2 * V.card + d * (R.card + 2) ∧
      ∃ w : G → ℕ, (∀ x, w x ≤ 7 ^ d) ∧
        ∀ x ∈ V, x ∉ B → ∃ y ∈ V, Arrow V E₀ P (k x) L x y ∧ k x * w x < w y := by
  classical
  obtain ⟨B, hb, hit⟩ := trap_roots (Links k V E₀ P L) (V \ R) big
  let E := fun x y => (x ∈ B ∪ R ∧ y = 0) ∨ Arrow V E₀ P (k x) L x y
  have leave : ∀ U ⊆ V, U.Nonempty → (0 : G) ∉ U → 0 ∉ U →
      ∃ z ∈ U, ∃ b ∈ V, b ∉ U ∧ E z b := by
    intro U sub un nz _
    by_contra no
    push Not at no
    have out (x) (hx : x ∈ U) : x ∉ B ∪ R := fun h => no _ hx _ zero nz (.inl ⟨h, rfl⟩)
    have ct : Trap (Links k V E₀ P L) U := fun x hx y h => Classical.byContradiction fun ny =>
      no _ hx _ h.1 ny (.inr h.2)
    obtain ⟨a, ha, h⟩ := hit U (fun x hx => mem_sdiff.mpr
      ⟨sub hx, fun h => out _ hx (mem_union_right _ h)⟩) un ct
    exact out _ ha (mem_union_left _ h)
  obtain ⟨F, _, _, sz, w, hw, steps⟩ := cut_levels_base E hd (by decide : 6 < 7) leave
  refine ⟨F ∪ (B ∪ R), ?_, w, hw, fun x hx no => ?_⟩
  · have h := Nat.mul_le_mul_left d ((card_union_le F (B ∪ R)).trans
      (Nat.add_le_add_left (card_union_le B R) _))
    simp only [mul_add] at h ⊢
    have := hb.trans (card_le_card (show V \ R ⊆ V from sdiff_subset))
    omega
  obtain ⟨y, hy, e, up⟩ := steps x hx (fun h => no (mem_union_left _ h))
  exact ⟨y, hy, e.resolve_left (fun h => no (mem_union_right _ h.1)),
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (hi x)) up⟩

private lemma complement_digits {V : Finset G} {k : G → ℕ}
    (zero : (0 : G) ∈ V) (hi : ∀ x, k x ≤ 6)
    {f : G → ℕ} (hf : ∀ a ∈ V, f a < k a) :
    valOn V (fun a => k a - 1) - valOn V f ∈ (6 * V.card) • V := by
  simp only [valOn, ← sum_sub_distrib]
  suffices ∀ U ⊆ V, ∑ a ∈ U, ((k a - 1) • a - f a • a) ∈ (6 * U.card) • V from
    this V Subset.rfl
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    intro sub
    obtain ⟨av, uv⟩ := insert_subset_iff.mp sub
    have eq : (k a - 1) • a - f a • a = (k a - 1 - f a) • a := by
      apply sub_eq_iff_eq_add.mpr
      rw [← add_smul, Nat.sub_add_cancel (by have := hf a av; omega)]
    rw [sum_insert ha, card_insert_of_notMem ha, mul_add, mul_one, add_comm (6 * U.card),
      add_nsmul, eq]
    refine add_mem_add ?_ (ih uv)
    apply nsmul_subset_nsmul_of_zero zero (by have := hi a; omega : k a - 1 - f a ≤ 6)
    exact nsmul_mem_nsmul av

private lemma positive_digits {V E₀ P R : Finset G} {k : G → ℕ} {d L n : ℕ}
    (hE₀_mem : (0 : G) ∈ E₀) (lo : ∀ x, 0 < k x) (w : G → ℕ) (hw : ∀ x, w x ≤ 7 ^ d)
    (rules : ∀ x ∈ V, x ∉ R → ∃ y ∈ V, Arrow V E₀ P (k x) L x y ∧ k x * w x < w y)
    {a : G} (ha : a ∈ n • V) :
    ∃ f : G → ℕ, (∀ x ∈ V, f x < k x) ∧ ∃ r ∈ signedBall n R,
      Cost2 E₀ P (n * 7 ^ d * L) (a - (valOn V f + r)) := by
  obtain ⟨s, hs, sub, hssum⟩ := exists_multiset_of_mem_nsmul ha
  obtain ⟨u, hu, gu, cap, cost⟩ := normal_mixed hE₀_mem lo w hw rules (n *
    7 ^ d) s sub hs (by omega)
  obtain ⟨v, le, free, mem⟩ := separate_roots R u
  rw [hu] at mem
  have count (x) (hx : x ∈ V) : v.count x < k x := by
    by_cases h : x ∈ R
    · rw [Multiset.count_eq_zero.mpr (fun hv => free _ hv h)]
      exact lo _
    exact lt_of_le_of_lt (Multiset.le_iff_count.mp le x) (cap x h)
  have eq : v.sum = valOn V (fun z => v.count z) := by
    have l : v.sum = ∑ z ∈ v.toFinset, v.count z • z := by
      simpa using Finset.sum_multiset_map_count v (fun z => z)
    rw [l]
    exact sum_subset (fun z hz => gu z (Multiset.mem_of_le le (Multiset.mem_toFinset.mp hz)))
      fun z _ hz => by simp [Multiset.count_eq_zero.mpr (fun h => hz (Multiset.mem_toFinset.mpr h))]
  have subR : insert 0 R ⊆ signedBall 1 R := insert_subset
    (zero_mem_signedBall 1 R) (fun _ hx => mem_signedBall_one hx)
  have hr : u.sum - v.sum ∈ signedBall n R := by
    have hmul := nsmul_subset_nsmul_left (n := n) subR mem
    simpa [signedBall_nsmul, mul_one] using hmul
  refine ⟨_, count, u.sum - v.sum, hr, ?_⟩
  rwa [← hssum, ← eq, add_sub_cancel]

private lemma signed_digits {V E₀ P R : Finset G} {k : G → ℕ} {d L : ℕ}
    (hE₀_mem : (0 : G) ∈ E₀) (hsym : ∀ z ∈ E₀, -z ∈ E₀)
    (zero : (0 : G) ∈ V) (lo : ∀ x, 0 < k x) (hi : ∀ x, k x ≤ 6)
    (w : G → ℕ) (hw : ∀ x, w x ≤ 7 ^ d)
    (rules : ∀ x ∈ V, x ∉ R → ∃ y ∈ V, Arrow V E₀ P (k x) L x y ∧ k x * w x < w y)
    (n : ℕ) :
    let t := n + 6 * V.card + n
    (signedBall n V).card ≤ (∏ a ∈ V, k a) * (signedBall t R).card *
      ((t * 7 ^ d * L) • E₀ + signedBall (t * 7 ^ d * L) P).card := by
  intro t
  have hsubV : signedBall 1 V ⊆ V - V := by
    intro x hx
    simp only [signedBall, one_nsmul] at hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_sub.mpr ⟨0, zero, 0, zero, by abel⟩
    rcases mem_union.mp hx with hx | hx
    · exact mem_sub.mpr ⟨x, hx, 0, zero, by abel⟩
    obtain ⟨v, hv, rfl⟩ := mem_neg.mp hx
    exact mem_sub.mpr ⟨0, zero, v, hv, by abel⟩
  let T := valOn V (fun a => k a - 1)
  have incl : signedBall n V + {T} ⊆
      digitBox V k + signedBall t R + ((t * 7 ^ d * L) • E₀ +
        signedBall (t * 7 ^ d * L) P) := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    obtain rfl := mem_singleton.mp hv
    have hu1 : u ∈ n • signedBall 1 V := by simpa [signedBall_nsmul, mul_one] using hu
    have hsub : u ∈ n • (V - V) := nsmul_subset_nsmul_left hsubV hu1
    rw [nsmul_sub] at hsub
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hsub
    obtain ⟨f, hf, r, hr, e⟩ := positive_digits hE₀_mem lo w hw rules hb
    have pos : a + (T - valOn V f) ∈ (n + 6 * V.card) • V := by
      rw [add_nsmul]
      exact add_mem_add ha (complement_digits zero hi hf)
    obtain ⟨g, hg, s, hs, c⟩ := positive_digits hE₀_mem lo w hw rules pos
    have rt : s - r ∈ signedBall t R := by
      rw [sub_eq_add_neg]
      exact signedBall_add_mem hs (neg_mem_signedBall hr)
    have er : Cost2 E₀ P (t * 7 ^ d * L)
        ((a + (T - valOn V f) - (valOn V g + s)) - (b - (valOn V f + r))) := by
      have hminus_left := c.minus hsym e
      rwa [← add_mul, ← add_mul] at hminus_left
    refine mem_add.mpr ⟨valOn V g + (s - r), add_mem_add (valOn_mem_digitBox hg) rt, _, er, ?_⟩
    abel
  rw [← card_add_singleton (signedBall n V) T]
  exact (card_le_card incl).trans (card_add_le.trans
    (Nat.mul_le_mul_right _ (card_add_le.trans (Nat.mul_le_mul_right _ (card_digitBox_le V k)))))

/-- Quantitative two-pool mixed-radix signed growth theorem: Given a seed `V` (`0 ∈ V`), an
initial root set `R` (`0 ∈ R`), mixed radices `0 < k x ≤ 6`, a depth parameter `d > 0`, changed
rules on `V \ R`, and denominator-`≤ 6^d` separation, there exists an enlarged root set `B`
with `d * |B| ≤ 2 * |V| + d * (|R| + 2)` such that for every `n`, letting `t = 2 * n + 6 *
|V|`, `|signedBall n V| ≤ (∏ a ∈ V, k a) * |signedBall t B| * |(t * 7^d *
  L)•E₀ + signedBall (t
* 7^d * L) P|`. -/
theorem signed_growth {V E₀ P R : Finset G} {k : G → ℕ} {d L : ℕ}
    (hE₀_mem : (0 : G) ∈ E₀) (hsym : ∀ z ∈ E₀, -z ∈ E₀)
    (zero : (0 : G) ∈ V) (zr : (0 : G) ∈ R)
    (lo : ∀ x, 0 < k x) (hi : ∀ x, k x ≤ 6) (hd : 0 < d)
    (move : ∀ x ∈ V \ R, ∃ y, y ≠ x ∧ Links k V E₀ P L x y)
    (far : ∀ x ∈ V \ R, ∀ a ∈ V, x ≠ a → ∀ j : ℕ, 0 < j → j ≤ 6 ^ d →
      ¬ Cost2 E₀ P (2 * (6 ^ d * 7 ^ d * L)) (j • (x - a))) :
    ∃ B : Finset G, d * B.card ≤ 2 * V.card + d * (R.card + 2) ∧
      ∀ n : ℕ, let t := n + 6 * V.card + n
        (signedBall n V).card ≤ (∏ a ∈ V, k a) * (signedBall t B).card *
          ((t * 7 ^ d * L) • E₀ + signedBall (t * 7 ^ d * L) P).card := by
  obtain ⟨B, sz, w, hw, rules⟩ :=
    powers hi hd zero (trap_size hE₀_mem hsym lo hi hd zr move far)
  exact ⟨B, sz, signed_digits hE₀_mem hsym zero lo hi w hw rules⟩

end Core

/-! ### Denominator division in arbitrary finite abelian groups -/

section GroupFractions

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]

/-- Integer inverse of `j` modulo `Nat.card G` whenever `0 < j < (Nat.card G).minFac`. -/
noncomputable def invNat (G : Type*) (j : ℕ) : ℕ :=
  (Nat.gcdA j (Nat.card G) % (Nat.card G : ℤ)).toNat

omit [AddCommGroup G] [DecidableEq G] [Finite G] in
private lemma coprime_of_lt_minFac {j : ℕ} (hj0 : 0 < j) (hjp : j < (Nat.card G).minFac) :
    Nat.Coprime j (Nat.card G) := by
  by_contra hnc
  have hgt : 1 < Nat.gcd j (Nat.card G) := by
    have hpos : 0 < Nat.gcd j (Nat.card G) := Nat.gcd_pos_of_pos_left _ hj0
    have hne : Nat.gcd j (Nat.card G) ≠ 1 := hnc
    omega
  have hmin : (Nat.card G).minFac ≤ Nat.gcd j (Nat.card G) :=
    Nat.minFac_le_of_dvd hgt (Nat.gcd_dvd_right j (Nat.card G))
  have hle : Nat.gcd j (Nat.card G) ≤ j := Nat.le_of_dvd hj0 (Nat.gcd_dvd_left j (Nat.card G))
  omega

omit [DecidableEq G] in
/-- Multiplication by `invNat G j` inverts `j • ·` on every element of `G`. -/
theorem invNat_smul_cancel {j : ℕ} (hj0 : 0 < j) (hjp : j < (Nat.card G).minFac) (x : G) :
    invNat G j • (j • x) = x := by
  have hcop : Nat.Coprime j (Nat.card G) := coprime_of_lt_minFac hj0 hjp
  have hNpos : 0 < Nat.card G := Nat.card_pos
  have hNposZ : (0 : ℤ) < (Nat.card G : ℤ) := by exact_mod_cast hNpos
  let a : ℤ := Nat.gcdA j (Nat.card G) % (Nat.card G : ℤ)
  have ha_nn : 0 ≤ a := Int.emod_nonneg _ hNposZ.ne'
  have ha_cast : ((invNat G j : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha_nn
  have hbez : (j : ℤ) * Nat.gcdA j (Nat.card G) +
      (Nat.card G : ℤ) * Nat.gcdB j (Nat.card G) = 1 := by
    have := Nat.gcd_eq_gcd_ab j (Nat.card G)
    rw [hcop.gcd_eq_one] at this
    exact this.symm
  have hmod : (a * (j : ℤ)) % (Nat.card G : ℤ) = 1 % (Nat.card G : ℤ) := by
    have hleft : a ≡ Nat.gcdA j (Nat.card G) [ZMOD (Nat.card G : ℤ)] := Int.mod_modEq _ _
    have hright : a * (j : ℤ) ≡ Nat.gcdA j (Nat.card G) * (j : ℤ) [ZMOD (Nat.card G : ℤ)] :=
      hleft.mul_right (j : ℤ)
    have hthird : Nat.gcdA j (Nat.card G) * (j : ℤ) ≡ 1 [ZMOD (Nat.card G : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨Nat.gcdB j (Nat.card G), ?_⟩
      linarith
    exact hright.trans hthird
  have hdvdZ : (Nat.card G : ℤ) ∣ ((invNat G j * j : ℕ) : ℤ) - 1 := by
    rw [Nat.cast_mul, ha_cast]
    exact Int.ModEq.dvd hmod.symm
  have hpos_prod : 1 ≤ invNat G j * j := by
    by_contra hzero
    have hz : invNat G j * j = 0 := by omega
    rw [hz, Nat.cast_zero, zero_sub] at hdvdZ
    have hleft : (Nat.card G : ℤ) ∣ 1 := dvd_neg.mp hdvdZ
    have hle : Nat.card G ≤ 1 := by
      have := Int.le_of_dvd (by norm_num) hleft
      exact_mod_cast this
    have hmin2 : 2 ≤ (Nat.card G).minFac := by omega
    have hlt2 : 1 < Nat.card G := by
      by_contra hle1
      have hN1 : Nat.card G = 1 := by omega
      rw [hN1, Nat.minFac_one] at hmin2
      omega
    omega
  have hdvdN : Nat.card G ∣ invNat G j * j - 1 := by
    have hsub : ((invNat G j * j - 1 : ℕ) : ℤ) = ((invNat G j * j : ℕ) : ℤ) - 1 := by omega
    rw [← hsub] at hdvdZ
    exact_mod_cast hdvdZ
  obtain ⟨q, hq⟩ := hdvdN
  have hord : Nat.card G • x = 0 := by
    have hleft : addOrderOf x ∣ Nat.card G := addOrderOf_dvd_natCard x
    obtain ⟨m, hm⟩ := hleft
    rw [hm, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  rw [← mul_nsmul, mul_comm j (invNat G j)]
  have heq : invNat G j * j = Nat.card G * q + 1 := by omega
  rw [heq, add_nsmul, one_nsmul, mul_nsmul, hord, smul_zero, zero_add]

/-- Denominator-divided generator set `⋃_{1 ≤ j ≤
  k} j⁻¹ • D` in an arbitrary finite abelian
group. -/
noncomputable def groupFractions (D : Finset G) (k : ℕ) : Finset G :=
  (Icc 1 k).biUnion fun j => D.image fun d => invNat G j • d

omit [Finite G] in
/-- Division by integers up to `k` gives at most `k * D.card` elements. -/
theorem card_groupFractions_le (D : Finset G) (k : ℕ) :
    (groupFractions D k).card ≤ k * D.card := by
  unfold groupFractions
  calc
    ((Icc 1 k).biUnion fun j => D.image fun d => invNat G j • d).card
        ≤ (Icc 1 k).card * D.card :=
      card_biUnion_le_card_mul _ _ D.card (fun _ _ => card_image_le)
    _ = k * D.card := by simp

/-- If `j • x ∈ signedBall L D` with `1 ≤ j ≤ k < minFac |G|`, then `x ∈ signedBall L
(groupFractions D k)`. -/
theorem mem_signedBall_groupFractions {D : Finset G} {k L j : ℕ} {x : G}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkp : k < (Nat.card G).minFac)
    (hx : j • x ∈ signedBall L D) :
    x ∈ signedBall L (groupFractions D k) := by
  have hj0 : 0 < j := by omega
  have hjp : j < (Nat.card G).minFac := lt_of_le_of_lt hjk hkp
  have hmap : ∀ (M : ℕ) {y : G}, y ∈ signedBall M D →
      invNat G j • y ∈ signedBall M (groupFractions D k) := by
    intro M
    induction M with
    | zero =>
      intro y hy
      simp only [signedBall, zero_nsmul, mem_zero] at hy ⊢
      simp [hy]
    | succ l ih =>
      intro y hy
      simp only [signedBall, succ_nsmul] at hy ⊢
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
      rw [smul_add]
      refine add_mem_add (ih ha) ?_
      rcases mem_insert.mp hb with rfl | hb
      · rw [smul_zero]; exact mem_insert_self _ _
      rcases mem_union.mp hb with hb | hb
      · exact mem_insert_of_mem (mem_union_left _
          (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjk⟩, mem_image_of_mem _ hb⟩))
      · obtain ⟨d, hd, rfl⟩ := mem_neg.mp hb
        rw [smul_neg]
        exact mem_insert_of_mem (mem_union_right _
          (neg_mem_neg (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjk⟩,
            mem_image_of_mem _ hd⟩)))
  have hres := hmap L hx
  rwa [invNat_smul_cancel hj0 hjp] at hres

end GroupFractions

end TripleSums
