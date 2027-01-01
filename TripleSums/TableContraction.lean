/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.SignedSums
public import TripleSums.Hitting

/-!
We bound the fibres of a tuple represented as a multiset and treat the cyclic alternative for
equal alphabet sizes. (Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section

section EqualSizeContract

private lemma mem_box_iff {W α : Type*} [Fintype W] [DecidableEq α] {f : W → α} {w z : W} :
    z ∈ box f w ↔ f z = f w := by
  simp [box]

private lemma card_box_pos {W α : Type*} [Fintype W] [DecidableEq α] (f : W → α) (w : W) :
    0 < (box f w).card :=
  card_pos.mpr ⟨w, mem_box_iff.mpr rfl⟩

/-- Equal-size table contraction constant `C_eq h D_dens H_fib`. -/
def eqTableConst (h D_dens H_fib : ℕ) : ℕ :=
  let I_sz := 2 * h
  let tests := (2 ^ I_sz) * (2 ^ I_sz)
  let K_loss := 2 * tests
  let H_mult := H_fib * K_loss ^ (2 ^ I_sz)
  let D_tot := 2 * h * h * D_dens
  (2 * D_tot * (4 * H_mult)) * (2 ^ I_sz * (8 * D_tot * H_mult))

/-- Equal-size active table contraction, with bounded output fibres. Given a dense subset `W ⊆
(Fin h → α)` with `|α|^h ≤ D_dens * |W|` (`D_dens ≥ 1`), an output map `v :
  (Fin h → α) → (Fin
h → α)` with distinct unordered multisets on `W` and output fibres of size at most `H_fib`
(`H_fib ≥ 1`), there exist a mark set `U ⊆ α` of size at most `8 * h *
  √|α|` and a subset `Y ⊆
α` of size `|α| ≤ eqTableConst h D_dens H_fib * |Y|` such that every `x ∈ Y` appears at some
fixed input slot `i` of a tuple `w ∈ W` paired with an output `v w j ≠ x` whose other `2 h - 2`
coordinates all lie in `U`. -/
theorem equal_size_table_contract {α : Type} [Fintype α] [DecidableEq α]
    {h D_dens H_fib : ℕ} (hh : 2 ≤ h) (hD : 1 ≤ D_dens) (hH : 1 ≤ H_fib)
    (hα_pos : 0 < Fintype.card α)
    (W : Finset (Fin h → α)) (v : (Fin h → α) → (Fin h → α))
    (hW_dense : Fintype.card α ^ h ≤ D_dens * W.card)
    (hfib_v : ∀ y : Fin h → α, (W.filter fun w => v w = y).card ≤ H_fib)
    (hdiff : ∀ w ∈ W, (↑(List.ofFn w) : Multiset α) ≠ ↑(List.ofFn (v w))) :
    ∃ i j : Fin h, ∃ U Y : Finset α,
      U.card ≤ 8 * h * Nat.sqrt (Fintype.card α) ∧
      Fintype.card α ≤ eqTableConst h D_dens H_fib * Y.card ∧
      ∀ x ∈ Y, ∃ w ∈ W, w i = x ∧ v w j ≠ x ∧
        (∀ a : Fin h, a ≠ i → w a ∈ U) ∧ (∀ b : Fin h, b ≠ j → v w b ∈ U) := by
  let m := Fintype.card α
  let q := Nat.sqrt m
  have hq : 0 < q := Nat.sqrt_pos.mpr hα_pos
  have hq_sq : q ^ 2 ≤ m := Nat.sqrt_le' m
  have hm_4q : m ≤ 4 * q ^ 2 := by
    have hlt : m < (q + 1) * (q + 1) := Nat.lt_succ_sqrt m
    nlinarith [Nat.mul_le_mul (show q + 1 ≤ 2 * q by omega) (show q + 1 ≤ 2 * q by omega)]
  have hW_pos : 0 < W.card := by
    by_contra hzero
    have hz : W.card = 0 := by omega
    rw [hz, mul_zero] at hW_dense
    exact absurd (Nat.le_zero.mp hW_dense) (pow_pos hα_pos h).ne'
  -- Work on `Wt := ↥W` with joint label map `L : Wt → Slots h → α`.
  let Wt := ↥W
  let L (w : Wt) : Slots h → α := Sum.elim w.val (v w.val)
  let proj (S : Finset (Slots h)) (w : Wt) : Slots h → Option α :=
    fun i => if i ∈ S then some (L w i) else none
  let mass (w : Wt) (S : Finset (Slots h)) : ℕ :=
    (box (proj S) w).card * q ^ (S.card + 1)
  let testsCard := Fintype.card (Finset (Slots h) × Finset (Slots h))
  let K_loss := 2 * testsCard
  have hK_eq : K_loss = 2 * ((2 ^ (2 * h)) * (2 ^ (2 * h))) := by
    simp [K_loss, testsCard, Slots, Fintype.card_prod, Fintype.card_finset,
      Fintype.card_sum, two_mul]
  have hK_pos : 0 < K_loss := by
    rw [hK_eq]; positivity
  -- regular rows `Z ⊆ univ` (`Fintype.card Wt ≤ 2 * Z.card`) with multiplicative submodularity.
  have hreg : ∃ Z : Finset Wt, Fintype.card Wt ≤ 2 * Z.card ∧
      ∀ w ∈ Z, ∀ S T, mass w S * mass w T ≤ K_loss * (mass w (S ∪
        T) * mass w (S ∩ T)) := by
    let r (w : Wt) (p : Finset (Slots h) × Finset (Slots h)) : ℝ :=
      ((box (proj p.1) w).card : ℝ) * ((box (proj p.2) w).card : ℝ) /
        (((box (proj (p.1 ∪ p.2)) w).card : ℝ) * ((box (proj (p.1 ∩ p.2)) w).card : ℝ))
    let f (w : Wt) : ℝ := ∑ p, r w p
    have hpos (w : Wt) (p : Finset (Slots h) × Finset (Slots h)) : 0 ≤ r w p := by
      dsimp [r]; positivity
    have htot : ∑ w : Wt, f w ≤ (testsCard : ℝ) * (Fintype.card Wt : ℝ) := by
      dsimp [f]
      rw [sum_comm]
      calc
        ∑ p : Finset (Slots h) × Finset (Slots h), ∑ w : Wt, r w p
            ≤ ∑ _p : Finset (Slots h) × Finset (Slots h), (Fintype.card Wt : ℝ) := by
          refine sum_le_sum fun p _ => local_submod (proj p.1) (proj p.2) (proj (p.1 ∩ p.2))
            (proj (p.1 ∪ p.2)) ?_ ?_ ?_
          · intro x y hxy; funext i; by_cases hi : i ∈ p.1 ∩ p.2
            · have hi1 := (mem_inter.mp hi).1
              simpa [proj, hi, hi1] using congrFun hxy i
            · simp [proj, hi]
          · intro x y hxy; funext i; by_cases hi : i ∈ p.1 ∩ p.2
            · have hi2 := (mem_inter.mp hi).2
              simpa [proj, hi, hi2] using congrFun hxy i
            · simp [proj, hi]
          · intro x y hcutSpec hle_right; funext i; by_cases hi : i ∈ p.1 ∪ p.2
            · rcases mem_union.mp hi with hi1 | hi2
              · simpa [proj, hi, hi1] using congrFun hcutSpec i
              · simpa [proj, hi, hi2] using congrFun hle_right i
            · simp [proj, hi]
        _ = (testsCard : ℝ) * (Fintype.card Wt : ℝ) := by simp [testsCard]
    let Z := univ.filter fun w : Wt => f w ≤ (K_loss : ℝ)
    refine ⟨Z, ?_, ?_⟩
    · have hcompl : (Zᶜ.card : ℝ) * (K_loss : ℝ) ≤ (testsCard :
        ℝ) * (Fintype.card Wt : ℝ) := by
        calc
          (Zᶜ.card : ℝ) * (K_loss : ℝ) = ∑ _w ∈ Zᶜ, (K_loss : ℝ) := by simp
          _ ≤ ∑ w ∈ Zᶜ, f w := sum_le_sum fun w hw => le_of_not_ge fun h =>
            (mem_compl.mp hw) (mem_filter.mpr ⟨mem_univ _, h⟩)
          _ ≤ ∑ w : Wt, f w := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
            sum_nonneg fun p _ => hpos w p
          _ ≤ (testsCard : ℝ) * (Fintype.card Wt : ℝ) := htot
      have hnat : Zᶜ.card * (2 * testsCard) ≤ testsCard * Fintype.card Wt := by
        exact_mod_cast hcompl
      have htc_pos : 0 < testsCard := Fintype.card_pos
      have hle : Zᶜ.card * 2 ≤ Fintype.card Wt := by
        apply Nat.le_of_mul_le_mul_right _ htc_pos
        linarith
      have hsumZ := card_compl_add_card Z
      omega
    · intro w hw S T
      have hlb : r w (S, T) ≤ f w := single_le_sum (fun p _ => hpos w p) (mem_univ _)
      have hden_pos : 0 < ((box (proj (S ∪ T)) w).card : ℝ) *
        ((box (proj (S ∩ T)) w).card : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (card_box_pos _ _)) (Nat.cast_pos.mpr (card_box_pos _ _))
      have hmul := (div_le_iff₀ hden_pos).mp (hlb.trans (mem_filter.mp hw).2)
      have hnat : (box (proj S) w).card * (box (proj T) w).card ≤
          K_loss * ((box (proj (S ∪ T)) w).card * (box (proj (S ∩ T)) w).card) := by
        exact_mod_cast hmul
      dsimp only [mass]
      have hexp : S.card + 1 + (T.card + 1) = (S ∪ T).card + 1 + ((S ∩ T).card + 1) := by
        have := card_union_add_card_inter S T; omega
      calc
        (box (proj S) w).card * q ^ (S.card + 1) * ((box (proj T) w).card * q ^ (T.card + 1))
            = ((box (proj S) w).card * (box (proj T) w).card) * q ^ (S.card +
              1 + (T.card + 1)) := by
          rw [pow_add]; ring
        _ ≤ (K_loss * ((box (proj (S ∪ T)) w).card * (box (proj (S ∩ T)) w).card)) *
              q ^ ((S ∪ T).card + 1 + ((S ∩ T).card + 1)) := by
          rw [hexp]; exact Nat.mul_le_mul_right _ hnat
        _ = K_loss * ((box (proj (S ∪ T)) w).card * q ^ ((S ∪ T).card + 1) *
              ((box (proj (S ∩ T)) w).card * q ^ ((S ∩ T).card + 1))) := by
          rw [pow_add]; ring
  obtain ⟨Z, hZ, hZsub⟩ := hreg
  -- small mass on imbalanced cuts (`S.toLeft.card ≠ S.toRight.card`).
  have hsmall : ∀ (w : Wt) (S : Finset (Slots h)), S.toLeft.card ≠ S.toRight.card →
      mass w S ≤ H_fib * m ^ h := by
    intro w S hne
    have hcard : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
    have haux (t : ℕ) (ht : S.card + 1 ≤ 2 * t) : q ^ (S.card + 1) ≤ m ^ t := by
      calc q ^ (S.card + 1) ≤ q ^ (2 * t) := Nat.pow_le_pow_right hq ht
        _ = (q ^ 2) ^ t := pow_mul q 2 t
        _ ≤ m ^ t := Nat.pow_le_pow_left hq_sq t
    have hfix (g : Wt → Fin h → α) (hg : ∀ y, (univ.filter fun z : Wt =>
      g z = y).card ≤ H_fib)
        (T : Finset (Fin h)) (heq : ∀ z ∈ box (proj S) w, ∀ i ∈ T, g z i = g w i) :
        (box (proj S) w).card * m ^ T.card ≤ H_fib * m ^ h := by
      let rem (z : Wt) : ↥(Tᶜ) → α := fun i => g z i.val
      have hfib : (box (proj S) w).card =
          ∑ r : ↥(Tᶜ) → α, ((box (proj S) w).filter fun z => rem z = r).card :=
        card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      have hfib_le (r : ↥(Tᶜ) → α) : ((box (proj S) w).filter fun z =>
        rem z = r).card ≤ H_fib := by
        let y : Fin h → α := fun i => if hi : i ∈ T then g w i else r ⟨i, mem_compl.mpr hi⟩
        have hsub : ((box (proj S) w).filter fun z => rem z = r) ⊆ univ.filter fun z =>
          g z = y := by
          intro z hz
          obtain ⟨hzb, hzr⟩ := mem_filter.mp hz
          refine mem_filter.mpr ⟨mem_univ _, funext fun i => ?_⟩
          dsimp [y]
          by_cases hi : i ∈ T
          · simp [hi, heq z hzb i hi]
          · simp only [hi, ↓reduceDIte]
            exact congrFun hzr ⟨i, mem_compl.mpr hi⟩
        exact (card_le_card hsub).trans (hg y)
      have hle : (box (proj S) w).card ≤ H_fib * m ^ Tᶜ.card := by
        calc
          (box (proj S) w).card ≤ ∑ _r : ↥(Tᶜ) → α, H_fib :=
            hfib ▸ sum_le_sum fun r _ => hfib_le r
          _ = Fintype.card (↥(Tᶜ) → α) * H_fib := by rw [sum_const, card_univ, smul_eq_mul]
          _ = H_fib * m ^ Tᶜ.card := by rw [Fintype.card_fun, Fintype.card_coe, mul_comm]
      calc
        (box (proj S) w).card * m ^ T.card ≤ (H_fib * m ^ Tᶜ.card) * m ^ T.card :=
          Nat.mul_le_mul_right _ hle
        _ = H_fib * m ^ (Tᶜ.card + T.card) := by rw [pow_add]; ring
        _ = H_fib * m ^ h := by rw [card_compl_add_card, Fintype.card_fin]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- More right slots: fix `v`.
      have hgv : ∀ y, (univ.filter fun z : Wt => v z.val = y).card ≤ H_fib := by
        intro y
        have hsub : (univ.filter fun z : Wt => v z.val = y).image Subtype.val ⊆
            W.filter fun z => v z = y := by
          intro z hz
          obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
          exact mem_filter.mpr ⟨z'.prop, (mem_filter.mp hz').2⟩
        have hle := card_le_card hsub
        rw [card_image_of_injective _ Subtype.val_injective] at hle
        exact hle.trans (hfib_v y)
      exact (Nat.mul_le_mul_left _ (haux S.toRight.card (by omega))).trans
        (hfix (fun z => v z.val) hgv S.toRight fun z hz i hi => by
          have h := congrFun (mem_box_iff.mp hz) (Sum.inr i)
          have hin : Sum.inr i ∈ S := mem_toRight.mp hi
          simp only [proj, hin, ↓reduceIte, Option.some.injEq, L, Sum.elim_inr] at h
          exact h)
    · -- More left slots: fix `u` (injective on `Wt`, fibre `≤ 1 ≤ H_fib`).
      have hgu : ∀ y, (univ.filter fun z : Wt => z.val = y).card ≤ H_fib := by
        intro y
        have hle : (univ.filter fun z : Wt => z.val = y).card ≤ 1 :=
          card_le_one.mpr fun a ha b hb =>
            Subtype.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
        exact hle.trans hH
      exact (Nat.mul_le_mul_left _ (haux S.toLeft.card (by omega))).trans
        (hfix Subtype.val hgu S.toLeft fun z hz i hi => by
          have h := congrFun (mem_box_iff.mp hz) (Sum.inl i)
          have hin : Sum.inl i ∈ S := mem_toLeft.mp hi
          simp only [proj, hin, ↓reduceIte, Option.some.injEq, L, Sum.elim_inl] at h
          exact h)
  -- apply `cut_pair` to each `w ∈ Z` and pigeonhole over `(i, j) : Fin h × Fin h`.
  let H_mult := H_fib * K_loss ^ (Fintype.card (Finset (Slots h)))
  have hH_mult_eq : H_mult = H_fib * (2 * (2 ^ (2 * h) * 2 ^ (2 * h))) ^ (2 ^ (2 * h)) := by
    simp [H_mult, hK_eq, Slots, Fintype.card_finset, Fintype.card_sum, two_mul]
  let P_good (w : Wt) (r : Fin h × Fin h) : Prop :=
    w.val r.1 ≠ v w.val r.2 ∧
      ∀ T, Sum.inl r.1 ∈ T → Sum.inr r.2 ∉ T → mass w T ≤ H_mult * m ^ h
  have hex_r (w : Wt) (hw : w ∈ Z) : ∃ r : Fin h × Fin h, P_good w r := by
    obtain ⟨i, j, hne, hcut⟩ := cut_pair w.val (v w.val) (hdiff w.val w.prop)
      (fun S => (mass w S : ℝ)) (K := (K_loss : ℝ)) (B := ((H_fib * m ^ h : ℕ) : ℝ))
      (by exact_mod_cast hK_pos) (by positivity) (fun _ => by positivity)
      (fun S hS => Nat.cast_le.mpr (hsmall w S hS))
      (fun S T => by exact_mod_cast hZsub w hw S T)
    refine ⟨(i, j), hne, fun T ha hb => ?_⟩
    have hcutSpec := hcut T ha hb
    have hcast : ((H_fib * m ^ h : ℕ) : ℝ) * (K_loss : ℝ) ^ Fintype.card (Finset (Slots h)) =
        ((H_mult * m ^ h : ℕ) : ℝ) := by
      dsimp [H_mult]; push_cast; ring
    rw [hcast] at hcutSpec
    exact_mod_cast hcutSpec
  let D_sl (r : Fin h × Fin h) := Z.filter fun w => P_good w r
  have hcovZ : Z ⊆ univ.biUnion D_sl := fun w hw => by
    obtain ⟨r, hr⟩ := hex_r w hw
    exact mem_biUnion.mpr ⟨r, mem_univ _, mem_filter.mpr ⟨hw, hr⟩⟩
  have : NeZero h := ⟨by omega⟩
  obtain ⟨r, _, hr_max⟩ := exists_max_image (univ : Finset (Fin h × Fin h))
    (fun r => (D_sl r).card) univ_nonempty
  let S_good := D_sl r
  let D_tot := 2 * h * h * D_dens
  have hS_dense : m ^ h ≤ D_tot * S_good.card := by
    have hcardZ_le : Z.card ≤ (h * h) * S_good.card := by
      have := (card_le_card hcovZ).trans (card_biUnion_le.trans (sum_le_sum hr_max))
      simpa [Fintype.card_prod, mul_comm] using this
    have hcardW_le : W.card ≤ 2 * Z.card := by simpa [Wt] using hZ
    calc
      m ^ h ≤ D_dens * W.card := hW_dense
      _ ≤ D_dens * (2 * Z.card) := Nat.mul_le_mul_left _ hcardW_le
      _ ≤ D_dens * (2 * (h * h * S_good.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcardZ_le)
      _ = D_tot * S_good.card := by dsimp [D_tot]; ring
  -- heavy fibres on coordinate `Sum.inl r.1` and `common_sample` on remaining slots.
  let a : Slots h := Sum.inl r.1
  let b : Slots h := Sum.inr r.2
  have hab : a ≠ b := by simp [a, b]
  let F_fib (x : α) := S_good.filter fun w => L w a = x
  have hlight (x : α) : (F_fib x).card * m ≤ 4 * H_mult * m ^ h := by
    rcases (F_fib x).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · simp [he]
    have hsub : F_fib x ⊆ box (proj {a}) w := by
      intro z hz
      apply mem_box_iff.mpr
      funext i
      by_cases hi : i = a
      · subst hi
        simp [proj, (mem_filter.mp hz).2, (mem_filter.mp hw).2]
      · simp [proj, hi]
    have hcost := (mem_filter.mp (mem_filter.mp hw).1).2.2 {a} (mem_singleton_self _)
      (by simp [a])
    simp only [mass, card_singleton] at hcost
    calc
      (F_fib x).card * m ≤ (box (proj {a}) w).card * (4 * q ^ 2) :=
        Nat.mul_le_mul (card_le_card hsub) hm_4q
      _ = 4 * ((box (proj {a}) w).card * q ^ (1 + 1)) := by ring
      _ ≤ 4 * (H_mult * m ^ h) := Nat.mul_le_mul_left 4 hcost
      _ = 4 * H_mult * m ^ h := by ring
  let X_heavy := (univ : Finset α).filter fun x => m ^ h ≤ 2 * D_tot * m * (F_fib x).card
  have hX_size : m ≤ 2 * D_tot * (4 * H_mult) * X_heavy.card := by
    have hstep (x : α) :
        2 * D_tot * m * (F_fib x).card ≤ m ^ h + if x ∈ X_heavy then 2 *
          D_tot * (4 * H_mult) * m ^ h else 0 := by
      by_cases hx : x ∈ X_heavy
      · simp only [hx, ↓reduceIte]
        have hmul' := Nat.mul_le_mul_left (2 * D_tot) (hlight x)
        have hcardD_eq : 2 * D_tot * ((F_fib x).card * m) = 2 * D_tot * m *
          (F_fib x).card := by ring
        have hD_eq : 2 * D_tot * (4 * H_mult * m ^ h) = 2 * D_tot * (4 * H_mult) * m ^ h := by ring
        omega
      · simp only [hx, ↓reduceIte, add_zero]
        exact le_of_not_ge fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hsum := sum_le_sum (s := (univ : Finset α)) fun x _ => hstep x
    have hsum_F : ∑ x : α, (F_fib x).card = S_good.card :=
      (card_eq_sum_card_fiberwise (f := fun w => L w a) (fun _ _ => mem_univ _)).symm
    rw [← mul_sum, hsum_F, sum_add_distrib, ← sum_filter,
      show univ.filter (fun x => x ∈ X_heavy) = X_heavy by ext; simp,
      sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul] at hsum
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hα_pos h)
    have hm_dense := Nat.mul_le_mul_left m hS_dense
    nlinarith only [hsum, hm_dense]
  -- Apply `common_sample` with `k = 4 * q`, `C = 8 * D_tot * H_mult`.
  have : Nonempty α := Fintype.card_pos_iff.mp hα_pos
  have : NeZero (4 * q) := ⟨by omega⟩
  let remI := ((univ : Finset (Slots h)).erase a).erase b
  let V_fib (x : ↥X_heavy) := ↥(F_fib x.val)
  have hV_ne (x : ↥X_heavy) : Nonempty (V_fib x) := by
    apply Nonempty.to_subtype
    apply card_pos.mp
    have hx := (mem_filter.mp x.prop).2
    by_contra hzero
    have hz : (F_fib x.val).card = 0 := by omega
    rw [hz, mul_zero] at hx
    exact absurd (Nat.le_zero.mp hx) (pow_pos hα_pos h).ne'
  let obs (x : ↥X_heavy) (w : V_fib x) (j : ↥remI) : α := L w.val j.val
  let C_sp : ℝ := (8 * D_tot * H_mult : ℕ)
  have hC_sp_pos : 0 < C_sp := by
    dsimp [C_sp, D_tot, H_mult]; positivity
  have hspread (x : ↥X_heavy) :
      Spread (FinLaw.flat (V_fib x)) (FinLaw.flat α) (obs x) (4 * q) C_sp := by
    apply spread_of_prob
    intro T val
    let U_agree := univ.filter fun w : V_fib x => ∀ j ∈ T, obs x w j = val j
    have hVc : Fintype.card (V_fib x) = (F_fib x.val).card := Fintype.card_coe _
    simp only [FinLaw.flat, sum_const, nsmul_eq_mul, prod_const, ← div_eq_mul_inv, hVc]
    rw [inv_pow]
    suffices hmain : (U_agree.card : ℝ) / ((F_fib x.val).card : ℝ) ≤
        C_sp * ((4 * q : ℕ) : ℝ) ^ T.card * ((m : ℝ) ^ T.card)⁻¹ by
      refine le_trans (le_of_eq ?_) hmain
      congr 1; exact_mod_cast congrArg Finset.card (by ext w; simp [U_agree] : _ = U_agree)
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by
      have := Fintype.card_pos (α := V_fib x); simpa [V_fib] using this))]
    have hm_pos_r : (0 : ℝ) < (m : ℝ) ^ T.card := by positivity
    have hrewrite : C_sp * ((4 * q : ℕ) : ℝ) ^ T.card * ((m :
      ℝ) ^ T.card)⁻¹ * ((F_fib x.val).card : ℝ) =
        (C_sp * ((4 * q : ℕ) : ℝ) ^ T.card * ((F_fib x.val).card :
          ℝ)) / ((m : ℝ) ^ T.card) := by ring
    rw [hrewrite, le_div_iff₀ hm_pos_r]
    -- Show `U_agree.card * m ^ T.card ≤ (8 * D_tot * H_mult) * (4 * q) ^ T.card * (F_fib
    -- x).card` in `ℕ`.
    suffices hnat : U_agree.card * m ^ T.card ≤
        (8 * D_tot * H_mult) * (4 * q) ^ T.card * (F_fib x.val).card by
      have hcast : ((U_agree.card * m ^ T.card : ℕ) : ℝ) ≤
          (((8 * D_tot * H_mult) * (4 * q) ^ T.card * (F_fib x.val).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      dsimp only [C_sp]
      push_cast at hcast ⊢
      exact hcast
    rcases U_agree.eq_empty_or_nonempty with hUe | ⟨w₀, hw₀⟩
    · simp [hUe]
    let Vset : Finset (Slots h) := insert a (T.image Subtype.val)
    have hskip (j : ↥remI) : j.val ≠ a ∧ j.val ≠ b :=
      ⟨(mem_erase.mp (mem_erase.mp j.prop).2).1, (mem_erase.mp j.prop).1⟩
    have ha_not : a ∉ T.image Subtype.val := fun h => by
      obtain ⟨j, _, hj⟩ := mem_image.mp h; exact (hskip j).1 hj
    have hb_not : b ∉ Vset := fun h => by
      have hsymm := (mem_insert.mp h).resolve_left hab.symm
      obtain ⟨j, _, hj⟩ := mem_image.mp hsymm; exact (hskip j).2 hj
    have hV_card : Vset.card = T.card + 1 := by
      rw [card_insert_of_notMem ha_not, card_image_of_injective _ Subtype.val_injective]
    have hsub_box : U_agree.image Subtype.val ⊆ box (proj Vset) w₀.val := by
      intro z hz
      obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
      apply mem_box_iff.mpr
      funext i
      by_cases hi : i ∈ Vset
      · simp only [proj, hi, ↓reduceIte, Option.some.injEq]
        rcases mem_insert.mp hi with rfl | hi'
        · exact (mem_filter.mp z'.prop).2.trans (mem_filter.mp w₀.prop).2.symm
        · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi'
          exact ((mem_filter.mp hz').2 j hj).trans ((mem_filter.mp hw₀).2 j hj).symm
      · simp [proj, hi]
    have hbox_cost : U_agree.card * q ^ (T.card + 2) ≤ H_mult * m ^ h := by
      have hcard' := card_le_card hsub_box
      rw [card_image_of_injective _ Subtype.val_injective] at hcard'
      have hfilter := (mem_filter.mp (mem_filter.mp w₀.prop).1).2.2 Vset (mem_insert_self
        _ _) hb_not
      simp only [mass, hV_card] at hfilter
      exact (Nat.mul_le_mul_right _ hcard').trans hfilter
    have hx_heavy := (mem_filter.mp x.prop).2
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hq 2)
    calc
      U_agree.card * m ^ T.card * q ^ 2
          ≤ U_agree.card * (4 * q * q) ^ T.card * q ^ 2 := by
        apply Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left _ _))
        rw [mul_assoc, ← sq]; exact hm_4q
      _ = (U_agree.card * q ^ (T.card + 2)) * (4 * q) ^ T.card := by
        rw [mul_pow (4 * q) q]; ring
      _ ≤ (H_mult * (2 * D_tot * (4 * q ^ 2) * (F_fib x.val).card)) * (4 * q) ^ T.card := by
        apply Nat.mul_le_mul_right
        exact hbox_cost.trans (Nat.mul_le_mul_left _ (hx_heavy.trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_4q))))
      _ = (8 * D_tot * H_mult) * (4 * q) ^ T.card * (F_fib x.val).card * q ^ 2 := by ring
  obtain ⟨U_mark, Y_sub, hUcard, _, hYcard, hYhit⟩ :=
    common_sample (univ : Finset ↥X_heavy) (FinLaw.flat α) V_fib
      (fun x => FinLaw.flat (V_fib x)) obs hC_sp_pos fun x _ => hspread x
  have hrem_le : Fintype.card ↥remI ≤ 2 * h := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans (by simp [Slots, two_mul])
  refine ⟨r.1, r.2, U_mark, Y_sub.image Subtype.val, ?_, ?_, ?_⟩
  · calc
      U_mark.card ≤ Fintype.card ↥remI * (4 * q) := hUcard
      _ ≤ (2 * h) * (4 * q) := Nat.mul_le_mul_right _ hrem_le
      _ = 8 * h * q := by ring
  · have hYnat : X_heavy.card ≤ 2 ^ (2 * h) * (8 * D_tot * H_mult) * Y_sub.card := by
      have hcard_le : (2 : ℝ) ^ Fintype.card ↥remI ≤ (2 : ℝ) ^ (2 * h) :=
        pow_le_pow_right₀ (by norm_num) hrem_le
      have hcardX_le : (X_heavy.card : ℝ) ≤ (2 : ℝ) ^ (2 * h) * C_sp *
        (Y_sub.card : ℝ) := by
        rw [card_univ, Fintype.card_coe] at hYcard
        exact hYcard.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard_le hC_sp_pos.le) (Nat.cast_nonneg _))
      dsimp [C_sp] at hcardX_le
      exact_mod_cast hcardX_le
    rw [card_image_of_injective _ Subtype.val_injective]
    dsimp [eqTableConst]
    rw [← hH_mult_eq]
    calc
      m ≤ 2 * D_tot * (4 * H_mult) * X_heavy.card := hX_size
      _ ≤ 2 * D_tot * (4 * H_mult) * (2 ^ (2 * h) * (8 * D_tot * H_mult) * Y_sub.card) :=
        Nat.mul_le_mul_left _ hYnat
      _ = 2 * D_tot * (4 * H_mult) * (2 ^ (2 * h) * (8 * D_tot * H_mult)) * Y_sub.card := by ring
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw⟩ := hYhit t ht
    refine ⟨w.val.val, w.val.prop, (mem_filter.mp w.prop).2, ?_, ?_, ?_⟩
    · have hne := (mem_filter.mp (mem_filter.mp w.prop).1).2.1
      have heq : w.val.val r.1 = t.val := (mem_filter.mp w.prop).2
      exact fun h => hne (heq.trans h.symm)
    · intro i hi
      exact hw ⟨Sum.inl i, mem_erase.mpr ⟨by simp [b], mem_erase.mpr ⟨by simp [a,
        hi], mem_univ _⟩⟩⟩
    · intro j hj
      exact hw ⟨Sum.inr j, mem_erase.mpr ⟨by simp [b, hj],
        mem_erase.mpr ⟨by simp [a], mem_univ _⟩⟩⟩

end EqualSizeContract

/-! ### Depth-1 star contraction via pseudoforest 3-coloring -/

/-- Depth-1 star contraction. Given `X ⊆ R` and any fixed-point-free mate map `f : α → α`
sending `X` into `R`, there exists a subset `R' ⊆ R` with `3 * R'.card + X.card ≤ 3 * R.card`
such that every deleted vertex `x ∈ R \ R'` belongs to `X` and satisfies `f x ∈ R'` (a depth-1
star merge into `R'`). -/
theorem depth1_star_dominate {α : Type*} [DecidableEq α]
    (R X : Finset α) (hXR : X ⊆ R) (f : α → α)
    (hf_mem : ∀ x ∈ X, f x ∈ R) (hf_ne : ∀ x ∈ X, f x ≠ x) :
    ∃ R' ⊆ R, 3 * R'.card + X.card ≤ 3 * R.card ∧
      ∀ x ∈ R \ R', x ∈ X ∧ f x ∈ R' := by
  -- 3-color the functional graph on `X` with no monochromatic edge `x → f x`.
  have h3col : ∀ (n : ℕ) (S : Finset α), S.card = n → (∀ x ∈ S, f x ≠ x) →
      ∃ c : α → Fin 3, ∀ x ∈ S, f x ∈ S → c (f x) ≠ c x := by
    intro n
    induction n with
    | zero =>
      intro S hSc _
      exact ⟨fun _ => 0, fun x hx => (notMem_empty x (card_eq_zero.mp hSc ▸ hx)).elim⟩
    | succ n ih =>
      intro S hSc hne
      have hSne : S.Nonempty := card_pos.mp (by omega)
      -- Pick `v ∈ S` minimizing in-degree inside `S`; average in-degree is `≤ 1`, so `inDeg
      -- v ≤ 1`.
      let inN (v : α) := S.filter fun x => f x = v
      obtain ⟨v, hvS, hv_min⟩ := exists_min_image S (fun v => (inN v).card) hSne
      have hin_le1 : (inN v).card ≤ 1 := by
        have hsum : ∑ u ∈ S, (inN u).card ≤ S.card := by
          have hcardS_mem : (S.filter fun x => f x ∈ S).card = ∑ u ∈ S, (inN u).card := by
            rw [card_eq_sum_card_fiberwise (s := S.filter fun x => f x ∈ S) (f := f) (t := S)
              (fun x hx => (mem_filter.mp hx).2)]
            refine sum_congr rfl fun u hu => ?_
            congr 1; ext x; simp only [inN, mem_filter]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hu⟩, h.2⟩⟩
          rw [← hcardS_mem]
          exact card_le_card (filter_subset _ _)
        have hcardS_mem' : S.card * (inN v).card ≤ ∑ u ∈ S, (inN u).card := by
          simpa [sum_const, smul_eq_mul] using sum_le_sum fun u hu => hv_min u hu
        have hSpos : 0 < S.card := by omega
        nlinarith
      let S' := S.erase v
      have hS'c : S'.card = n := by rw [card_erase_of_mem hvS, hSc]; omega
      obtain ⟨c', hc'⟩ := ih S' hS'c fun x hx => hne x (mem_of_mem_erase hx)
      -- At most 2 forbidden colors for `v`: `c' (f v)` and (if `inN v` is nonempty) `c' u`.
      let forb : Finset (Fin 3) := {c' (f v)} ∪ (inN v).image c'
      have hforb_card : forb.card ≤ 2 := by
        calc
          forb.card ≤ ({c' (f v)} : Finset (Fin 3)).card + ((inN v).image c').card :=
            card_union_le _ _
          _ ≤ 1 + (inN v).card := by
            rw [card_singleton]
            exact Nat.add_le_add_left card_image_le 1
          _ ≤ 2 := by omega
      have hex_col : ∃ k : Fin 3, k ∉ forb := by
        by_contra hall
        push Not at hall
        have hsub : (univ : Finset (Fin 3)) ⊆ forb := fun k _ => hall k
        have hconst_le : 3 ≤ forb.card := by
          simpa using card_le_card hsub
        omega
      obtain ⟨k, hk⟩ := hex_col
      refine ⟨fun x => if x = v then k else c' x, fun x hx hfx => ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hne_fv : f x ≠ x := hne x hx
        simp only [hne_fv, ↓reduceIte]
        intro heq
        exact hk (mem_union_left _ (mem_singleton.mpr heq.symm))
      · by_cases hfxv : f x = v
        · simp only [hxv, hfxv, ↓reduceIte]
          intro heq
          exact hk (mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,
            hfxv⟩, heq.symm⟩))
        · simp only [hxv, hfxv, ↓reduceIte]
          exact hc' x (mem_erase.mpr ⟨hxv, hx⟩) (mem_erase.mpr ⟨hfxv, hfx⟩)
  obtain ⟨c, hc⟩ := h3col X.card X rfl hf_ne
  let cls (k : Fin 3) := X.filter fun x => c x = k
  have hsum_cls : ∑ k : Fin 3, (cls k).card = X.card :=
    (card_eq_sum_card_fiberwise (f := c) (fun _ _ => mem_univ _)).symm
  obtain ⟨k₀, _, hk₀_max⟩ := exists_max_image (univ : Finset (Fin 3)) (fun k =>
    (cls k).card) univ_nonempty
  have h3_ge : X.card ≤ 3 * (cls k₀).card := by
    have := sum_le_sum (s := (univ : Finset (Fin 3))) fun k hk => hk₀_max k hk
    rw [hsum_cls, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact this
  let C := cls k₀
  have hCX : C ⊆ X := filter_subset _ _
  have hCR : C ⊆ R := hCX.trans hXR
  refine ⟨R \ C, sdiff_subset, ?_, ?_⟩
  · have hsd : (R \ C).card + C.card = R.card := card_sdiff_add_card_eq_card hCR
    dsimp only [C] at hsd ⊢
    omega
  · intro x hx
    have hxC : x ∈ C := by
      obtain ⟨hxR, hxNot⟩ := mem_sdiff.mp hx
      by_contra hnotC
      exact hxNot (mem_sdiff.mpr ⟨hxR, hnotC⟩)
    have hxX : x ∈ X := hCX hxC
    refine ⟨hxX, mem_sdiff.mpr ⟨hf_mem x hxX, fun hfxC => ?_⟩⟩
    exact hc x hxX (hCX hfxC) ((mem_filter.mp hfxC).2.trans (mem_filter.mp hxC).2.symm)

/-! ### Output-multiset grouping / cyclic repair (`j₁ = j₂ = j₃ = 0` step) -/

/-- Multiset bag of an ordered `h`-tuple. -/
def tupleBag {α : Type*} {h : ℕ} (u : Fin h → α) : Multiset α :=
  ↑(List.ofFn u)

lemma card_tupleBag_fibre_le {α : Type*} [DecidableEq α] {h : ℕ}
    (W : Finset (Fin h → α)) (m : Multiset α) :
    (W.filter fun u => tupleBag u = m).card ≤ h ^ h := by
  by_cases hmc : m.card = h
  · let S := m.toFinset
    have hS_le : S.card ≤ h := (Multiset.toFinset_card_le m).trans hmc.le
    have hsub : (W.filter fun u => tupleBag u = m) ⊆
        Fintype.piFinset fun _ : Fin h => S := by
      intro u hu
      have hbu : tupleBag u = m := (mem_filter.mp hu).2
      refine Fintype.mem_piFinset.mpr fun i => Multiset.mem_toFinset.mpr ?_
      rw [← hbu]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    calc
      (W.filter fun u => tupleBag u = m).card
          ≤ (Fintype.piFinset fun _ : Fin h => S).card := card_le_card hsub
      _ = S.card ^ h := by simp [Fintype.card_piFinset]
      _ ≤ h ^ h := Nat.pow_le_pow_left hS_le h
  · have hempty : (W.filter fun u => tupleBag u = m) = ∅ := by
      ext u
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro _ hbu
      have : (tupleBag u).card = h := by simp [tupleBag]
      exact hmc (hbu ▸ this)
    simp [hempty]

/-- Output-multiset grouping / cyclic shift for `j₁ = j₂ = j₃ = 0`.
Given a table `W ⊆ (Fin h → G)` and an output map `g : (Fin h → G) → (Fin h → G)` with
`tupleBag (g w) ≠ tupleBag w` and `∑ i, w i - ∑ i, g w i ∈ E`, there exist a subset `W'
⊆ W`
with `W.card ≤ 2 * W'.card` and a repaired output map `v : (Fin h → G) → (Fin h → G)`
such that:
1. `∀ w ∈ W', tupleBag (v w) ≠ tupleBag w`,
2. `∀ y, (W'.filter fun w => v w = y).card ≤ h ^ h`,
3. `∀ w ∈ W', ∑ i, w i - ∑ i, v w i ∈ E + (-E)` (in particular `signedBall (2 * L) P`
if `E = signedBall L P`). -/
theorem output_fibre_or_cyclic_repair {G : Type*} [AddCommGroup G] [DecidableEq G]
    {h : ℕ} (W : Finset (Fin h → G)) (g : (Fin h → G) → (Fin h → G))
    (E : Finset G) (hE_mem : (0 : G) ∈ E)
    (hdiff : ∀ w ∈ W, tupleBag (g w) ≠ tupleBag w)
    (herr : ∀ w ∈ W, (∑ i, w i) - (∑ i, g w i) ∈ E) :
    ∃ W' ⊆ W, W.card ≤ 2 * W'.card ∧
      ∃ v : (Fin h → G) → (Fin h → G),
        (∀ w ∈ W', v w = g w ∨ v w ∈ W) ∧
        (∀ w ∈ W', tupleBag (v w) ≠ tupleBag w) ∧
        (∀ y : Fin h → G, (W'.filter fun w => v w = y).card ≤ h ^ h) ∧
        (∀ w ∈ W', (∑ i, w i) - (∑ i, v w i) ∈ E + (-E)) := by
  -- For each output bag `b`, let `inBags b` be the set of distinct input bags mapping to `b`.
  let inBags (b : Multiset G) : Finset (Multiset G) :=
    (W.filter fun w => tupleBag (g w) = b).image tupleBag
  let W_single := W.filter fun w => (inBags (tupleBag (g w))).card ≤ 1
  let W_multi := W.filter fun w => 1 < (inBags (tupleBag (g w))).card
  have hpart : W.card = W_single.card + W_multi.card := by
    have hleft := card_filter_add_card_filter_not (s := W)
      (p := fun w => (inBags (tupleBag (g w))).card ≤ 1)
    simpa only [W_single, W_multi, not_le] using hleft.symm
  by_cases hhalf : W.card ≤ 2 * W_single.card
  · -- `g` itself already has fibre `≤ h ^ h` on `W_single`.
    refine ⟨W_single, filter_subset _ _, hhalf, g, fun _ _ => .inl rfl,
      fun w hw => hdiff w (mem_filter.mp hw).1, ?_, ?_⟩
    · intro y
      rcases (W_single.filter fun w => g w = y).eq_empty_or_nonempty with he | ⟨w₀, hw₀⟩
      · simp [he]
      have hw₀W : w₀ ∈ W := (mem_filter.mp (mem_filter.mp hw₀).1).1
      have hw₀_le1 : (inBags (tupleBag (g w₀))).card ≤ 1 :=
        (mem_filter.mp (mem_filter.mp hw₀).1).2
      have hgw₀ : g w₀ = y := (mem_filter.mp hw₀).2
      have hsub : (W_single.filter fun w => g w = y) ⊆
          W.filter fun w => tupleBag w = tupleBag w₀ := by
        intro w hw
        have hwW : w ∈ W := (mem_filter.mp (mem_filter.mp hw).1).1
        have hgw : g w = y := (mem_filter.mp hw).2
        have hmem1 : tupleBag w ∈ inBags (tupleBag (g w₀)) :=
          mem_image.mpr ⟨w, mem_filter.mpr ⟨hwW, by rw [hgw, hgw₀]⟩, rfl⟩
        have hmem0 : tupleBag w₀ ∈ inBags (tupleBag (g w₀)) :=
          mem_image.mpr ⟨w₀, mem_filter.mpr ⟨hw₀W, rfl⟩, rfl⟩
        exact mem_filter.mpr ⟨hwW, card_le_one.mp hw₀_le1 _ hmem1 _ hmem0⟩
      exact (card_le_card hsub).trans (card_tupleBag_fibre_le W (tupleBag w₀))
    · intro w hw
      have hleft := herr w (mem_filter.mp hw).1
      simpa using add_mem_add hleft (neg_mem_neg hE_mem)
  · -- `W_multi` has `W.card ≤ 2 * W_multi.card`; cyclically permute `inBags b`.
    have hmulti : W.card ≤ 2 * W_multi.card := by omega
    -- For each `b` with `(inBags b).card ≥ 2`, choose a fixed-point-free bijection `cyc b` on
    -- `inBags b`
    -- (cyclic shift on `Fin k`, `k ≥ 2`), and for each `m ∈ inBags b` choose a witness `rep
    -- b m ∈ W`.
    have hcyc_ex (b : Multiset G) :
        ∃ σ : Multiset G → Multiset G,
          1 < (inBags b).card →
            (∀ m ∈ inBags b, σ m ∈ inBags b ∧ σ m ≠ m) ∧
            Set.InjOn σ (inBags b) := by
      by_cases hright : 1 < (inBags b).card
      · let k := (inBags b).card
        let e : Fin k ≃ ↥(inBags b) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
        let shift (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
        have hshift_ne (i : Fin k) : shift i ≠ i := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [shift] at hv
          by_cases hlt : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have heq : i.val + 1 = k := by omega
            rw [heq, Nat.mod_self] at hv; omega
        have hshift_inj : Function.Injective shift := by
          intro i j hij
          have hv := congrArg Fin.val hij
          dsimp [shift] at hv
          by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
          · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; exact Fin.ext (by omega)
          · have heqj : j.val + 1 = k := by omega
            rw [Nat.mod_eq_of_lt hi, heqj, Nat.mod_self] at hv; omega
          · have heqi : i.val + 1 = k := by omega
            rw [heqi, Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
          · exact Fin.ext (by omega)
        let σ (m : Multiset G) : Multiset G :=
          if hm : m ∈ inBags b then (e (shift (e.symm ⟨m, hm⟩))).val else m
        refine ⟨σ, fun _ => ⟨fun m hm => ?_, fun m₁ hm₁ m₂ hm₂ he => ?_⟩⟩
        · simp only [σ, hm, ↓reduceDIte]
          refine ⟨(e (shift (e.symm ⟨m, hm⟩))).prop, fun heq => ?_⟩
          have hsub : e (shift (e.symm ⟨m, hm⟩)) = ⟨m, hm⟩ := Subtype.ext heq
          have hinv := congrArg e.symm hsub
          rw [Equiv.symm_apply_apply] at hinv
          exact hshift_ne _ hinv
        · dsimp only [σ] at he
          split_ifs at he
          · have hsub : e (shift (e.symm ⟨m₁, hm₁⟩)) = e (shift (e.symm ⟨m₂,
              hm₂⟩)) := Subtype.ext he
            have hleft := e.symm.injective (hshift_inj (e.injective hsub))
            exact congrArg Subtype.val hleft
          all_goals contradiction
      · exact ⟨id, fun h => (hright h).elim⟩
    choose cyc hcyc using hcyc_ex
    have hrep_ex (b m : Multiset G) :
        ∃ u : Fin h → G, m ∈ inBags b → u ∈ W ∧ tupleBag (g u) = b ∧
          tupleBag u = m := by
      by_cases hm : m ∈ inBags b
      · obtain ⟨u, hu, hbu⟩ := mem_image.mp hm
        obtain ⟨huW, hgu⟩ := mem_filter.mp hu
        exact ⟨u, fun _ => ⟨huW, hgu, hbu⟩⟩
      · exact ⟨fun _ => 0, fun h => (hm h).elim⟩
    choose rep hrep using hrep_ex
    let v (w : Fin h → G) : Fin h → G :=
      rep (tupleBag (g w)) (cyc (tupleBag (g w)) (tupleBag w))
    refine ⟨W_multi, filter_subset _ _, hmulti, v, ?_, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨hwW, hgt⟩ := mem_filter.mp hw
      have hmin : tupleBag w ∈ inBags (tupleBag (g w)) :=
        mem_image.mpr ⟨w, mem_filter.mpr ⟨hwW, rfl⟩, rfl⟩
      have hcm := (hcyc (tupleBag (g w)) hgt).1 (tupleBag w) hmin
      exact .inr (hrep (tupleBag (g w)) (cyc (tupleBag (g w)) (tupleBag w)) hcm.1).1
    · -- `tupleBag (v w) ≠ tupleBag w`
      intro w hw
      obtain ⟨hwW, hgt⟩ := mem_filter.mp hw
      have hmin : tupleBag w ∈ inBags (tupleBag (g w)) :=
        mem_image.mpr ⟨w, mem_filter.mpr ⟨hwW, rfl⟩, rfl⟩
      have hcm := (hcyc (tupleBag (g w)) hgt).1 (tupleBag w) hmin
      have hru := hrep (tupleBag (g w)) (cyc (tupleBag (g w)) (tupleBag w)) hcm.1
      rw [show tupleBag (v w) = cyc (tupleBag (g w)) (tupleBag w) from hru.2.2]
      exact hcm.2
    · -- Output fibre of `v` on `W_multi` is `≤ h ^ h`.
      intro y
      rcases (W_multi.filter fun w => v w = y).eq_empty_or_nonempty with he | ⟨w₀, hw₀⟩
      · simp [he]
      obtain ⟨hw₀M, hv₀⟩ := mem_filter.mp hw₀
      obtain ⟨hw₀W, hgt₀⟩ := mem_filter.mp hw₀M
      let b₀ := tupleBag (g w₀)
      have hmin₀ : tupleBag w₀ ∈ inBags b₀ := mem_image.mpr ⟨w₀,
        mem_filter.mpr ⟨hw₀W, rfl⟩, rfl⟩
      have hcm₀ := (hcyc b₀ hgt₀).1 (tupleBag w₀) hmin₀
      have hru₀ := hrep b₀ (cyc b₀ (tupleBag w₀)) hcm₀.1
      have hgy : tupleBag (g y) = b₀ := hv₀ ▸ hru₀.2.1
      have hsub : (W_multi.filter fun w => v w = y) ⊆
          W.filter fun w => tupleBag w = tupleBag w₀ := by
        intro w hw
        obtain ⟨hwM, hvw⟩ := mem_filter.mp hw
        obtain ⟨hwW, hgt⟩ := mem_filter.mp hwM
        have hmin : tupleBag w ∈ inBags (tupleBag (g w)) :=
          mem_image.mpr ⟨w, mem_filter.mpr ⟨hwW, rfl⟩, rfl⟩
        have hcm := (hcyc (tupleBag (g w)) hgt).1 (tupleBag w) hmin
        have hru := hrep (tupleBag (g w)) (cyc (tupleBag (g w)) (tupleBag w)) hcm.1
        have hgb : tupleBag (g w) = b₀ := by
          have hleft : tupleBag (g y) = tupleBag (g w) := hvw ▸ hru.2.1
          exact hleft.symm.trans hgy
        have hcyc_eq : cyc b₀ (tupleBag w) = cyc b₀ (tupleBag w₀) := by
          have hleft : tupleBag y = cyc (tupleBag (g w)) (tupleBag w) := hvw ▸ hru.2.2
          have hright : tupleBag y = cyc b₀ (tupleBag w₀) := hv₀ ▸ hru₀.2.2
          rw [hgb] at hleft
          exact hleft.symm.trans hright
        exact mem_filter.mpr ⟨hwW, (hcyc b₀ hgt₀).2 (hgb ▸ hmin) hmin₀ hcyc_eq⟩
      exact (card_le_card hsub).trans (card_tupleBag_fibre_le W (tupleBag w₀))
    · -- Error bound: `∑ w - ∑ v w = (∑ w - ∑ g w) - (∑ v w - ∑ g (v w)) ∈ E + (-E)`.
      intro w hw
      obtain ⟨hwW, hgt⟩ := mem_filter.mp hw
      have hmin : tupleBag w ∈ inBags (tupleBag (g w)) :=
        mem_image.mpr ⟨w, mem_filter.mpr ⟨hwW, rfl⟩, rfl⟩
      have hcm := (hcyc (tupleBag (g w)) hgt).1 (tupleBag w) hmin
      have hru := hrep (tupleBag (g w)) (cyc (tupleBag (g w)) (tupleBag w)) hcm.1
      have hsum_eq : ∑ i, g (v w) i = ∑ i, g w i := by
        have hleft : (tupleBag (g (v w))).sum = (tupleBag (g w)).sum :=
          congrArg Multiset.sum hru.2.1
        simpa [tupleBag, List.sum_ofFn] using hleft
      have hdiff_id : (∑ i, w i) - (∑ i, v w i) =
          ((∑ i, w i) - (∑ i, g w i)) + -((∑ i, v w i) - (∑ i, g (v w) i)) := by
        rw [hsum_eq]; abel
      rw [hdiff_id]
      exact add_mem_add (herr w hwW) (neg_mem_neg (herr (v w) hru.1))

end

end TripleSums
