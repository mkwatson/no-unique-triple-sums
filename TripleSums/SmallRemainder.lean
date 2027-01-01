/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Absorption
public import TripleSums.TableContraction
public import TripleSums.BinaryReduction

/-!
We cover external points and eliminate the remainder when its size is below the threshold for
repeated capture. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Embedding of `Bag3 R_S` into `Bag3 R` induced by `R_S ⊆ R`. -/
def embBag3Sub {R R_S : Finset G} (hsub : R_S ⊆ R) (M : Bag3 R_S) : Bag3 R :=
  ⟨M.val.map fun x => ⟨x.val, hsub x.prop⟩, by simp [M.prop]⟩

omit [DecidableEq G] in
lemma bag3Sum_embBag3Sub {R R_S : Finset G} (hsub : R_S ⊆ R) (u : Fin 3 → ↥R_S) :
    bag3Sum (embBag3Sub hsub (toBag3 u)) = ∑ i : Fin 3, (u i).val := by
  have hleft : embBag3Sub hsub (toBag3 u) =
      toBag3 (fun i => (⟨(u i).val, hsub (u i).prop⟩ : ↥R)) := by
    apply Subtype.ext
    simp [embBag3Sub, toBag3, bag]
  rw [hleft, bag3Sum_toBag3]

/-- Fixed-point-free cyclic permutation on a finite set of cardinality at least `2`. -/
private lemma exists_derange_finset {α : Type*} (S : Finset α) (hS : 2 ≤ S.card) :
    ∃ f : ↥S → ↥S, (∀ x, f x ≠ x) ∧ Function.Injective f := by
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  have hpos : 0 < S.card := by omega
  let shift (i : Fin S.card) : Fin S.card := ⟨(i.val + 1) % S.card, Nat.mod_lt _ hpos⟩
  have hne : ∀ i : Fin S.card, shift i ≠ i := fun i h => by
    have hv := congrArg Fin.val h; dsimp only [shift] at hv
    by_cases hlt : i.val + 1 < S.card
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : i.val + 1 = S.card := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hinj : Function.Injective shift := fun i j hij => by
    have hv := congrArg Fin.val hij; dsimp only [shift] at hv
    by_cases hi : i.val + 1 < S.card <;> by_cases hj : j.val + 1 < S.card
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; exact Fin.ext (by omega)
    · have heqj : j.val + 1 = S.card := by omega
      rw [Nat.mod_eq_of_lt hi, heqj, Nat.mod_self] at hv; omega
    · have heqi : i.val + 1 = S.card := by omega
      rw [heqi, Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
    · exact Fin.ext (by omega)
  refine ⟨fun x => e.symm (shift (e x)), fun x h => ?_,
    e.symm.injective.comp (hinj.comp e.injective)⟩
  have hcongr := congrArg e h
  rw [Equiv.apply_symm_apply] at hcongr
  exact hne (e x) hcongr

omit [AddCommGroup G] in
/-- Fixed-point-free cluster-preserving map on the union `D_in` of clusters with `≥ 2` bags in
`R_S`. -/
lemma exists_internal_bag_shift {R R_S : Finset G} (hsub : R_S ⊆ R)
    (cl : Bag3 R → Bag3 R) :
    let clS (M : Bag3 R_S) : Bag3 R := cl (embBag3Sub hsub M)
    let D_in : Finset (Bag3 R_S) :=
      Finset.univ.filter fun M => 2 ≤ (Finset.univ.filter fun M' => clS M' = clS M).card
    ∃ τ : Bag3 R_S → Bag3 R_S,
      (∀ M ∈ D_in, τ M ∈ D_in ∧ clS (τ M) = clS M ∧ τ M ≠ M) ∧
      Set.InjOn τ (D_in : Set (Bag3 R_S)) := by
  classical
  intro clS D_in
  have hex_c (c : Bag3 R) :
      ∃ f : Bag3 R_S → Bag3 R_S,
        2 ≤ (Finset.univ.filter fun M : Bag3 R_S => clS M = c).card →
          (∀ M, clS M = c → clS (f M) = c ∧ f M ≠ M) ∧
          Set.InjOn f ((Finset.univ.filter fun M : Bag3 R_S => clS M = c) : Set (Bag3 R_S)) := by
    let Fc := Finset.univ.filter fun M : Bag3 R_S => clS M = c
    by_cases hright : 2 ≤ Fc.card
    · obtain ⟨g, hg_ne, hg_inj⟩ := exists_derange_finset Fc hright
      let f (M : Bag3 R_S) : Bag3 R_S := if h : M ∈ Fc then (g ⟨M, h⟩).val else M
      refine ⟨f, fun _ => ⟨fun M hM => ?_, fun M₁ hfst M₂ hsnd heq => ?_⟩⟩
      · have hMF : M ∈ Fc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩
        simp only [f, hMF, ↓reduceDIte]
        exact ⟨(Finset.mem_filter.mp (g ⟨M, hMF⟩).prop).2,
          fun h => hg_ne ⟨M, hMF⟩ (Subtype.ext h)⟩
      · have hM₁ : M₁ ∈ Fc := Finset.mem_coe.mp hfst
        have hM₂ : M₂ ∈ Fc := Finset.mem_coe.mp hsnd
        simp only [f, hM₁, hM₂, ↓reduceDIte] at heq
        exact congrArg Subtype.val (hg_inj (Subtype.ext heq))
    · exact ⟨id, fun h => (hright h).elim⟩
  choose fC hfC using hex_c
  let τ (M : Bag3 R_S) : Bag3 R_S := fC (clS M) M
  refine ⟨τ, fun M hM => ?_, fun M₁ hfst M₂ hsnd heq => ?_⟩
  · have hright : 2 ≤ (Finset.univ.filter fun M' : Bag3 R_S => clS M' = clS M).card :=
      (Finset.mem_filter.mp hM).2
    have hsp := (hfC (clS M) hright).1 M rfl
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsp.1]; exact hright⟩, hsp.1,
      hsp.2⟩
  · have huniv_eq : 2 ≤ (Finset.univ.filter fun M' : Bag3 R_S => clS M' = clS M₁).card :=
      (Finset.mem_filter.mp hfst).2
    have huniv_eq' : 2 ≤ (Finset.univ.filter fun M' : Bag3 R_S => clS M' = clS M₂).card :=
      (Finset.mem_filter.mp hsnd).2
    have hcl1 : clS (τ M₁) = clS M₁ := ((hfC (clS M₁) huniv_eq).1 M₁ rfl).1
    have hcl2 : clS (τ M₂) = clS M₂ := ((hfC (clS M₂) huniv_eq').1 M₂ rfl).1
    have hcl_eq : clS M₁ = clS M₂ := hcl1.symm.trans ((congrArg clS heq).trans hcl2)
    have hτ_eq : fC (clS M₁) M₁ = fC (clS M₁) M₂ := by simpa [τ, hcl_eq] using heq
    exact (hfC (clS M₁) huniv_eq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl_eq.symm⟩) hτ_eq

/-- Internal contradiction (`T*_in`): if at least half of `R_S^3` lies in internal clusters of
`cl`, then `equal_size_table_contract` (`h = 3, D_dens = 2, H_fib = 27`) yields a small mark
set `U` contradicting `PackingHalted` on `R_S`. -/
theorem internal_contradiction :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type} [AddCommGroup G] [DecidableEq G]
        {R R_S F₀ F_S : Finset G} {r₀ r_cl M_mark M_rad : ℕ} {θ s : ℝ},
        S₀ ≤ s →
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        R_S.Nonempty → (hRSR : R_S ⊆ R) → F₀ ⊆ F_S →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) * Real.exp (-1000 * s0) →
        ((F_S \ F₀).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) →
        (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (M_mark : ℝ) →
        r_cl + 4 ≤ M_rad * r₀ →
        θ ≤ Real.exp (-2 * s0) →
        ∀ (cl : Bag3 R → Bag3 R),
          (∀ M₁ M₂ : Bag3 R, cl M₁ = cl M₂ →
            bag3Sum M₁ - bag3Sum M₂ ∈ ballOn F_S r_cl) →
          let T_in : Finset (Fin 3 → ↥R_S) :=
            Finset.univ.filter fun u =>
              2 ≤ (Finset.univ.filter fun M : Bag3 R_S =>
                cl (embBag3Sub hRSR M) = cl (embBag3Sub hRSR (toBag3 u))).card
          Fintype.card ↥R_S ^ 3 ≤ 2 * T_in.card →
          False := by
  let C_eq : ℕ := eqTableConst 3 2 27
  let L_thr : ℝ := max ((10 : ℝ) ^ (25 : ℕ)) ((Real.log ((C_eq : ℝ) + 10) + 10) ^ 2)
  refine ⟨Real.exp L_thr, by
    have hconst_le : (2 : ℝ) ≤ L_thr :=
        (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ)).trans (le_max_left _ _)
    have := Real.add_one_le_exp L_thr; linarith, ?_⟩
  intro G _ _ R R_S F₀ F_S r₀ r_cl M_mark M_rad θ s hs s0 hRSne hRSR hF0S hPack
    hRS_ub hFS_bud hMmark hrad hθ cl hdiam T_in hTin_dense
  classical
  have hlogs : L_thr ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s := (le_max_left _ _).trans hlogs
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hs0_ge : (10 ^ 15 : ℝ) ≤ s0 := by
    have hpow_le : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s0 :=
      Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 ^ 15 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le, hpow_eq]
  have hCeq_lt_exp : (C_eq : ℝ) < Real.exp (2 * s0) := by
    have hsq : (Real.log ((C_eq : ℝ) + 10) + 10) ^ 2 ≤ Real.log s :=
        (le_max_right _ _).trans hlogs
    have hnn : 0 ≤ Real.log ((C_eq : ℝ) + 10) + 10 := by
      have : 0 ≤ Real.log ((C_eq : ℝ) + 10) :=
        Real.log_nonneg (by have : (0 : ℝ) ≤ (C_eq : ℝ) := Nat.cast_nonneg _; linarith)
      linarith
    have hsqrt : Real.log ((C_eq : ℝ) + 10) + 10 ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact (Real.le_sqrt hnn hlogs_pos.le).mpr hsq
    have hhalf_le : (Real.log s) ^ ((1 : ℝ) / 2) ≤ s0 :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num at hlogs25; linarith) (by norm_num)
    have hlt : Real.log ((C_eq : ℝ) + 10) < 2 * s0 := by linarith only [hsqrt, hhalf_le, hs0_ge]
    have hpos10 : (0 : ℝ) < (C_eq : ℝ) + 10 := by positivity
    have hexp := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_log hpos10] at hexp; linarith only [hexp]
  -- Construct the output map `v : (Fin 3 → ↥R_S) → (Fin 3 → ↥R_S)` on `T_in`.
  let clS (M : Bag3 R_S) : Bag3 R := cl (embBag3Sub hRSR M)
  let D_in : Finset (Bag3 R_S) :=
    Finset.univ.filter fun M => 2 ≤ (Finset.univ.filter fun M' => clS M' = clS M).card
  obtain ⟨τ, hτ_spec, hτ_inj⟩ := exists_internal_bag_shift hRSR cl
  choose rep hrep using fun M : Bag3 R_S => exists_tuple_of_bag3 M
  let v (u : Fin 3 → ↥R_S) : Fin 3 → ↥R_S := rep (τ (toBag3 u))
  have hTin_inD : ∀ u ∈ T_in, toBag3 u ∈ D_in := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  have hfib_v : ∀ y : Fin 3 → ↥R_S, (T_in.filter fun u => v u = y).card ≤ 27 := by
    intro y
    rcases (T_in.filter fun u => v u = y).eq_empty_or_nonempty with he | ⟨u₀, hu₀⟩
    · simp [he]
    have hu₀T := (Finset.mem_filter.mp hu₀).1
    have hu₀v : v u₀ = y := (Finset.mem_filter.mp hu₀).2
    have hsub : T_in.filter (fun u => v u = y) ⊆
        T_in.filter fun u => tupleBag u =
          tupleBag u₀ := by
      intro u hu
      have huT := (Finset.mem_filter.mp hu).1
      have huv : v u = y := (Finset.mem_filter.mp hu).2
      have hbag_v : τ (toBag3 u) = τ (toBag3 u₀) := by
        calc τ (toBag3 u) = toBag3 (v u) := (hrep _).symm
          _ = toBag3 (v u₀) := by rw [huv, hu₀v]
          _ = τ (toBag3 u₀) := hrep _
      have heq : toBag3 u = toBag3 u₀ := hτ_inj (hTin_inD u huT) (hTin_inD u₀ hu₀T) hbag_v
      exact Finset.mem_filter.mpr ⟨huT, congrArg Subtype.val heq⟩
    have hfib_le := card_tupleBag_fibre_le T_in
      (tupleBag u₀)
    exact (Finset.card_le_card hsub).trans (by simpa using hfib_le)
  have hdiff_v : ∀ u ∈ T_in,
      (↑(List.ofFn u) : Multiset ↥R_S) ≠ ↑(List.ofFn (v u)) := by
    intro u hu heq
    have htoBag3_eq : toBag3 (v u) = toBag3 u := Subtype.ext heq.symm
    rw [hrep] at htoBag3_eq
    exact (hτ_spec (toBag3 u) (hTin_inD u hu)).2.2 htoBag3_eq
  have hRS_pos_nat : 0 < Fintype.card ↥R_S := by
    rw [Fintype.card_coe]; exact Finset.card_pos.mpr hRSne
  obtain ⟨i, j, U_sub, Y_sub, hU_card, hY_card, hY_spec⟩ :=
    equal_size_table_contract (α := ↥R_S) (h := 3)
      (D_dens := 2) (H_fib := 27) (by decide) (by decide) (by decide)
      hRS_pos_nat T_in v hTin_dense hfib_v hdiff_v
  let U_val : Finset G := U_sub.image Subtype.val
  let Y_val : Finset G := Y_sub.image Subtype.val
  have hUval_card : (U_val.card : ℝ) ≤ 24 * s * Real.exp (-500 * s0) := by
    have hsqrt_le : (Nat.sqrt R_S.card : ℝ) ≤ s * Real.exp (-500 * s0) := by
      have hsq : ((Nat.sqrt R_S.card : ℝ)) ^ 2 ≤ (s * Real.exp (-500 * s0)) ^ 2 := by
        have hnat : Nat.sqrt R_S.card * Nat.sqrt R_S.card ≤ R_S.card := Nat.sqrt_le _
        have hcardsqrt_le : ((Nat.sqrt R_S.card : ℝ)) ^ 2 ≤ (R_S.card : ℝ) := by
          rw [sq]; exact_mod_cast hnat
        have hs_eq : (s * Real.exp (-500 * s0)) ^ 2 = s ^ (2 : ℝ) * Real.exp (-1000 * s0) := by
          rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast,
            show (2 : ℕ) * (-500 * s0) = -1000 * s0 by push_cast; ring,
            show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
        linarith only [hcardsqrt_le, hRS_ub, hs_eq]
      nlinarith [sq_nonneg ((Nat.sqrt R_S.card : ℝ) - s * Real.exp (-500 * s0)),
        Nat.cast_nonneg (α := ℝ) (Nat.sqrt R_S.card), show (0 : ℝ) ≤
          s * Real.exp (-500 * s0) by positivity]
    have hcardU_le : U_val.card ≤ 24 * Nat.sqrt R_S.card := by
      have hcard := Finset.card_image_le (f := Subtype.val) (s := U_sub)
      rw [Fintype.card_coe] at hU_card
      exact hcard.trans (by omega)
    have h1R : (U_val.card : ℝ) ≤ 24 * (Nat.sqrt R_S.card : ℝ) := by exact_mod_cast hcardU_le
    linarith only [h1R, mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 24)]
  have hmark_le : ((F_S \ F₀) ∪ U_val).card ≤ M_mark := by
    have hexp_huge : (200 : ℝ) ≤ Real.exp (480.8 * s0) := by
      have := Real.add_one_le_exp (480.8 * s0); linarith only [this, hs0_ge]
    have hU_tiny : (U_val.card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) := by
      have hs_le : 200 * (s * Real.exp (-500 * s0)) ≤ s * Real.exp (-19.2 * s0) := by
        calc 200 * (s * Real.exp (-500 * s0))
            ≤ Real.exp (480.8 * s0) * (s * Real.exp (-500 * s0)) :=
              mul_le_mul_of_nonneg_right hexp_huge (by positivity)
          _ = s * (Real.exp (480.8 * s0) * Real.exp (-500 * s0)) := by ring
          _ = s * Real.exp (-19.2 * s0) := by rw [← Real.exp_add]; congr 2; ring
      have hUval_eq : 24 * s * Real.exp (-500 * s0) = 24 * (s * Real.exp (-500 * s0)) := by ring
      have hM_eq : (0.9 : ℝ) * s * Real.exp (-19.2 * s0) = 0.9 * (s * Real.exp (-19.2 * s0)) := by
        ring
      linarith only [hUval_card, hUval_eq, hs_le, hMmark, hM_eq,
        show (0 : ℝ) ≤ s * Real.exp (-500 * s0) by positivity,
        show (0 : ℝ) ≤ s * Real.exp (-19.2 * s0) by positivity]
    have htot : (((F_S \ F₀) ∪ U_val).card : ℝ) ≤ (M_mark : ℝ) := by
      have hcardF_le : (((F_S \ F₀) ∪ U_val).card : ℝ) ≤
          ((F_S \ F₀).card : ℝ) + (U_val.card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      linarith only [hcardF_le, hFS_bud, hU_tiny, Nat.cast_nonneg (α := ℝ) M_mark]
    exact_mod_cast htot
  have hY_sub_filt : Y_val ⊆ R_S.filter fun x => ∃ y ∈ R_S, y ≠ x ∧
      x - y ∈ ballOn (F₀ ∪ ((F_S \ F₀) ∪ U_val)) (M_rad * r₀) := by
    intro x hx
    obtain ⟨x_s, hx_s, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hwT, hwi, hwne, hwa, hwb⟩ := hY_spec x_s hx_s
    refine Finset.mem_filter.mpr ⟨x_s.prop, (v w j).val, (v w j).prop,
      fun h => hwne (Subtype.ext h), ?_⟩
    have hFS_in : F_S ⊆ F₀ ∪ ((F_S \ F₀) ∪ U_val) := fun a ha => by
      by_cases hzero : a ∈ F₀
      · exact Finset.mem_union_left _ hzero
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hzero⟩))
    have hU_in : U_val ⊆ F₀ ∪ ((F_S \ F₀) ∪ U_val) :=
      Finset.subset_union_right.trans Finset.subset_union_right
    have hcl_eq : cl (embBag3Sub hRSR (toBag3 w)) = cl (embBag3Sub hRSR (toBag3 (v w))) := by
      have htoBag3_eq : toBag3 (v w) = τ (toBag3 w) := hrep _
      rw [htoBag3_eq]; exact (hτ_spec (toBag3 w) (hTin_inD w hwT)).2.1.symm
    have hsum_err : (∑ a : Fin 3, (w a).val) - (∑ b : Fin 3, (v w b).val) ∈
        ballOn (F₀ ∪ ((F_S \ F₀) ∪ U_val)) r_cl := by
      have hd := hdiam _ _ hcl_eq
      simp only [bag3Sum_embBag3Sub] at hd
      exact ballOn_mono hFS_in le_rfl hd
    have hsum_A : (∑ a ∈ (Finset.univ : Finset (Fin 3)).erase i, (w a).val) ∈
        ballOn (F₀ ∪ ((F_S \ F₀) ∪ U_val)) 2 := by
      have hcarduniv_eq : ((Finset.univ : Finset (Fin 3)).erase i).card = 2 := by simp
      have hmem : ∀ a ∈ (Finset.univ : Finset (Fin 3)).erase i,
          (w a).val ∈ ballOn (F₀ ∪ ((F_S \ F₀) ∪ U_val)) 1 := fun a ha =>
        mem_ballOn_one (hU_in (Finset.mem_image_of_mem _ (hwa a (Finset.mem_erase.mp ha).1)))
      have hsum_b : ∀ (S : Finset (Fin 3)) (f : Fin 3 → G),
          (∀ a ∈ S, f a ∈ ballOn (F₀ ∪ ((F_S \ F₀) ∪ U_val)) 1) →
          (∑ a ∈ S, f a) ∈ ballOn (F₀ ∪ ((F_S \ F₀) ∪ U_val)) S.card := by
        intro S f hf
        induction S using Finset.induction_on with
        | empty => simp [zero_mem_ballOn]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_comm]
          exact add_mem_ballOn (hf a (Finset.mem_insert_self _ _))
            (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
      rw [← hcarduniv_eq]; exact hsum_b _ _ hmem
    have hsum_B : (∑ b ∈ (Finset.univ : Finset (Fin 3)).erase j, (v w b).val) ∈
        ballOn (F₀ ∪ ((F_S \ F₀) ∪ U_val)) 2 := by
      have hcarduniv_eq : ((Finset.univ : Finset (Fin 3)).erase j).card = 2 := by simp
      have hmem : ∀ b ∈ (Finset.univ : Finset (Fin 3)).erase j,
          (v w b).val ∈ ballOn (F₀ ∪ ((F_S \ F₀) ∪ U_val)) 1 := fun b hb =>
        mem_ballOn_one (hU_in (Finset.mem_image_of_mem _ (hwb b (Finset.mem_erase.mp hb).1)))
      have hsum_b : ∀ (S : Finset (Fin 3)) (f : Fin 3 → G),
          (∀ b ∈ S, f b ∈ ballOn (F₀ ∪ ((F_S \ F₀) ∪ U_val)) 1) →
          (∑ b ∈ S, f b) ∈ ballOn (F₀ ∪ ((F_S \ F₀) ∪ U_val)) S.card := by
        intro S f hf
        induction S using Finset.induction_on with
        | empty => simp [zero_mem_ballOn]
        | insert b s hb ih =>
          rw [Finset.sum_insert hb, Finset.card_insert_of_notMem hb, add_comm]
          exact add_mem_ballOn (hf b (Finset.mem_insert_self _ _))
            (ih fun c hc => hf c (Finset.mem_insert_of_mem hc))
      rw [← hcarduniv_eq]; exact hsum_b _ _ hmem
    have hcomb := add_mem_ballOn (sub_mem_ballOn hsum_err hsum_A) hsum_B
    have halg : ((∑ a : Fin 3, (w a).val) - (∑ b : Fin 3, (v w b).val)) -
        (∑ a ∈ Finset.univ.erase i, (w a).val) +
        (∑ b ∈ Finset.univ.erase j, (v w b).val) = x_s.val - (v w j).val := by
      rw [← hwi, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      abel
    rw [halg] at hcomb
    exact ballOn_mono le_rfl (by omega) hcomb
  have hY_le_θ : (Y_sub.card : ℝ) ≤ Real.exp (-2 * s0) * (R_S.card : ℝ) := by
    have hcardY_eq : Y_val.card = Y_sub.card := Finset.card_image_of_injective _
      Subtype.val_injective
    have hcard := (by exact_mod_cast (hcardY_eq ▸ Finset.card_le_card hY_sub_filt) :
      (Y_sub.card : ℝ) ≤ _).trans (hPack ((F_S \ F₀) ∪ U_val) hmark_le)
    exact hcard.trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _))
  have hRS_le_CY : (R_S.card : ℝ) ≤ (C_eq : ℝ) * (Y_sub.card : ℝ) := by
    rw [Fintype.card_coe] at hY_card; exact_mod_cast hY_card
  have hRS_pos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  have hcontra : (R_S.card : ℝ) < (R_S.card : ℝ) := by
    calc (R_S.card : ℝ) ≤ (C_eq : ℝ) * (Y_sub.card : ℝ) := hRS_le_CY
      _ ≤ (C_eq : ℝ) * (Real.exp (-2 * s0) * (R_S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hY_le_θ (Nat.cast_nonneg _)
      _ < Real.exp (2 * s0) * (Real.exp (-2 * s0) * (R_S.card : ℝ)) :=
          mul_lt_mul_of_pos_right hCeq_lt_exp (by positivity)
      _ = (Real.exp (2 * s0) * Real.exp (-2 * s0)) * (R_S.card : ℝ) := by ring
      _ = (R_S.card : ℝ) := by rw [← Real.exp_add]; simp
  exact lt_irrefl _ hcontra

/-- Auxiliary numeric bounds for `recursive_absorb` for the small remainder (`T*_out`). -/
private lemma small_absorption_budget {c_min s M C_card : ℝ}
    (hcmin : 0 < c_min) (hcmin1 : c_min ≤ 1)
    (hs0 : 0 < s) (hs1 : 1 < s) (hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s)
    (hs0_ge : (10 ^ 15 : ℝ) ≤ (Real.log s) ^ ((3 : ℝ) / 5))
    (hC_exp : (100000 / c_min + 100000) ^ 4 ≤ Real.exp ((Real.log s) ^ ((3 : ℝ) / 5)))
    (hM_lb : (1 / 4 : ℝ) * s ^ (1.0005 : ℝ) ≤ M)
    (hM_ub : M ≤ s ^ (2 : ℝ) * Real.exp (-1000 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hC_ub : C_card ≤ s * Real.exp (25 * (Real.log s) ^ ((3 : ℝ) / 5))) :
    let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
    let r : ℝ := Real.exp (-45 * s0)
    let η : ℝ := Real.exp (-280 * s0)
    let B_bound : ℝ := 12 * Real.exp (280 * s0)
    (∀ (k : ℕ), 2 ≤ k → k ≤ 3 → 4 * 3 ≤ Nat.ceil (η * M ^ (k - 1))) ∧
    (∀ (k : ℕ), 2 ≤ k → k ≤ 3 →
      8 * (3 : ℝ) * (2 * (3 : ℝ)) * (Nat.ceil (η * M ^ (k - 1)) : ℝ) ≤
        c_min * r ^ (2 * 3) * M ^ (k - 1)) ∧
    (9 : ℝ) * (1 + 2 * B_bound) +
      (2 * (3 : ℝ)) * (2 * r * C_card + 256 * (2 * (3 : ℝ)) / c_min) +
      (1 + (3 : ℝ) * B_bound) * hitMarkBudget 3 c_min r M ≤
      s * Real.exp (-19.5 * s0) := by
  intro s0 r η B_bound
  change (10 ^ 15 : ℝ) ≤ s0 at hs0_ge
  change (100000 / c_min + 100000) ^ 4 ≤ Real.exp s0 at hC_exp
  change M ≤ s ^ (2 : ℝ) * Real.exp (-1000 * s0) at hM_ub
  change C_card ≤ s * Real.exp (25 * s0) at hC_ub
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM_lb
  have hM_ge1 : 1 ≤ M := by
    have hconst_leBound : (4 : ℝ) ≤ s ^ (1.0005 : ℝ) :=
      (by norm_num at hlogs25; linarith only [hlogs25] : (4 : ℝ) ≤ Real.log s).trans
        (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
    linarith only [hM_lb, hconst_leBound]
  have hs_exp_big : Real.exp (400 * s0) ≤ s ^ (0.5 : ℝ) := by
    have hs0_le : 400 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
      mul_s0_le_tiny_logs hlogs25 (by norm_num)
    rw [Real.rpow_def_of_pos hs0]
    exact Real.exp_le_exp.mpr (by norm_num at hs0_le; linarith only [hs0_le, hlogs_pos])
  have hηM_ge : (100 : ℝ) ≤ η * M := by
    have hconst_leUpper : (400 : ℝ) ≤ s ^ (0.5 : ℝ) :=
      (by norm_num at hlogs25; linarith only [hlogs25] : (400 : ℝ) ≤ Real.log s).trans
        (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
    have hexps0_le : 400 * Real.exp (280 * s0) ≤ s ^ (1.0005 : ℝ) := by
      calc 400 * Real.exp (280 * s0) ≤ s ^ (0.5 : ℝ) * s ^ (0.5 : ℝ) :=
            mul_le_mul hconst_leUpper ((Real.exp_le_exp.mpr (by linarith only
              [hs0_ge])).trans hs_exp_big)
              (Real.exp_pos _).le (by positivity)
        _ = s ^ (1 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (1.0005 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    have hm :=
        mul_le_mul_of_nonneg_left (hexps0_le.trans (by linarith only [hM_lb] :
          s ^ (1.0005 : ℝ) ≤
        4 * M))
      (Real.exp_pos (-280 * s0)).le
    have hlhs : Real.exp (-280 * s0) * (400 * Real.exp (280 * s0)) = 400 := by
      rw [mul_left_comm, ← Real.exp_add]; simp
    dsimp only [η]; linarith only [hm, hlhs]
  have hηM_pow : ∀ k : ℕ, 2 ≤ k → (100 : ℝ) ≤ η * M ^ (k - 1) := fun k hk => by
    have hpow : M ≤ M ^ (k - 1) := by
      simpa using pow_le_pow_right₀ hM_ge1 (show 1 ≤ k - 1 by omega)
    exact hηM_ge.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
  have hcinv_exp : 100000 / c_min ≤ Real.exp s0 := by
    have hc_one : (1 : ℝ) ≤ 100000 / c_min + 100000 := by
      have : (0 : ℝ) ≤ 100000 / c_min := by positivity
      linarith
    have hc_leBound : 100000 / c_min + 100000 ≤ (100000 / c_min + 100000) ^ 4 :=
      le_self_pow₀ hc_one (by decide)
    linarith only [hc_leBound, hC_exp]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk2 _
    have hconst_leUpper : (12 : ℝ) ≤ (Nat.ceil (η * M ^ (k - 1)) : ℝ) :=
      (by norm_num : (12 : ℝ) ≤ 100).trans ((hηM_pow k hk2).trans (Nat.le_ceil _))
    exact_mod_cast hconst_leUpper
  · intro k hk2 _
    have hceil_le : (Nat.ceil (η * M ^ (k - 1)) : ℝ) ≤ 2 * (η * M ^ (k - 1)) := by
      have hadd := Nat.ceil_lt_add_one (by positivity : 0 ≤ η * M ^ (k - 1))
      have hc_leBound := hηM_pow k hk2
      linarith only [hadd, hc_leBound]
    have hr6 : r ^ (2 * 3) = Real.exp (-270 * s0) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hr6]
    have h288_le : 288 * Real.exp (-280 * s0) ≤ c_min * Real.exp (-270 * s0) := by
      have hc_leUpper : 288 / c_min ≤ Real.exp (10 * s0) := by
        have hc_leBound : 288 / c_min ≤ 100000 / c_min :=
            div_le_div_of_nonneg_right (by norm_num) hcmin.le
        exact hc_leBound.trans (hcinv_exp.trans (Real.exp_le_exp.mpr (by linarith only [hs0_ge])))
      have hconst_leUpper : 288 ≤ c_min * Real.exp (10 * s0) := by
        have := (div_le_iff₀ hcmin).mp hc_leUpper; linarith only [this]
      have hexp := mul_le_mul_of_nonneg_right hconst_leUpper (Real.exp_pos (-280 * s0)).le
      have hrhs : c_min * Real.exp (10 * s0) * Real.exp (-280 * s0) =
          c_min * Real.exp (-270 * s0) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
      linarith only [hexp, hrhs]
    calc 8 * (3 : ℝ) * (2 * (3 : ℝ)) * (Nat.ceil (η * M ^ (k - 1)) : ℝ)
        ≤ 144 * (2 * (η * M ^ (k - 1))) := by linarith only [hceil_le]
      _ = (288 * Real.exp (-280 * s0)) * M ^ (k - 1) := by dsimp only [η]; ring
      _ ≤ (c_min * Real.exp (-270 * s0)) * M ^ (k - 1) :=
          mul_le_mul_of_nonneg_right h288_le (by positivity)
  · -- Bound the three terms of `S_mark.card` by `(1/3) * s * exp(-19.5 * s0)` each.
    have hterm1 : (9 : ℝ) * (1 + 2 * B_bound) ≤ (1 / 3 : ℝ) * (s * Real.exp (-19.5 * s0)) :=
        by
      have hB_le : 9 * (1 + 2 * B_bound) ≤ 300 * Real.exp (280 * s0) := by
        have h1e : (1 : ℝ) ≤ Real.exp (280 * s0) := Real.one_le_exp (by linarith only [hs0_ge])
        dsimp only [B_bound]; linarith only [h1e]
      have hconst_le'' : (900 : ℝ) ≤ Real.exp (100 * s0) := by
        have := Real.add_one_le_exp (100 * s0); linarith only [this, hs0_ge]
      have hexps0_le' : 900 * Real.exp (299.5 * s0) ≤ s := by
        calc 900 * Real.exp (299.5 * s0)
            ≤ Real.exp (100 * s0) * Real.exp (299.5 * s0) :=
              mul_le_mul_of_nonneg_right hconst_le'' (Real.exp_pos _).le
          _ = Real.exp (399.5 * s0) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (400 * s0) := Real.exp_le_exp.mpr (by linarith only [hs0_ge])
          _ ≤ s ^ (0.5 : ℝ) := hs_exp_big
          _ ≤ s := by
              calc s ^ (0.5 : ℝ) ≤ s ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
                _ = s := Real.rpow_one s
      have hexp := mul_le_mul_of_nonneg_right hexps0_le' (Real.exp_pos (-19.5 * s0)).le
      have hlhs : 900 * Real.exp (299.5 * s0) * Real.exp (-19.5 * s0) = 900 * Real.exp (280 * s0) :=
          by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith only [hB_le, hexp, hlhs]
    have hterm2 : (2 * (3 : ℝ)) * (2 * r * C_card + 256 * (2 * (3 : ℝ)) / c_min) ≤
        (1 / 3 : ℝ) * (s * Real.exp (-19.5 * s0)) := by
      have hrc : 12 * r * C_card ≤ (1 / 6 : ℝ) * (s * Real.exp (-19.5 * s0)) := by
        have hconst_le' : (72 : ℝ) ≤ Real.exp (0.5 * s0) := by
          have := Real.add_one_le_exp (0.5 * s0); linarith only [this, hs0_ge]
        have hcardr_le : 12 * r * C_card ≤ 12 * (s * Real.exp (-20 * s0)) := by
          have hmul' := mul_le_mul_of_nonneg_left hC_ub (by positivity : 0 ≤ 12 * r)
          have hrhs : 12 * r * (s * Real.exp (25 * s0)) = 12 * (s * Real.exp (-20 * s0)) := by
            dsimp only [r]
            rw [show 12 * Real.exp (-45 * s0) * (s * Real.exp (25 * s0)) =
              12 * (s * (Real.exp (-45 * s0) * Real.exp (25 * s0))) by ring, ← Real.exp_add]
            congr 3; ring
          linarith only [hmul', hrhs]
        have hs_le : 72 * (s * Real.exp (-20 * s0)) ≤ s * Real.exp (-19.5 * s0) := by
          calc 72 * (s * Real.exp (-20 * s0))
              ≤ Real.exp (0.5 * s0) * (s * Real.exp (-20 * s0)) :=
                mul_le_mul_of_nonneg_right hconst_le' (by positivity)
            _ = s * (Real.exp (0.5 * s0) * Real.exp (-20 * s0)) := by ring
            _ = s * Real.exp (-19.5 * s0) := by rw [← Real.exp_add]; congr 2; ring
        linarith only [hcardr_le, hs_le]
      have hconst : 6 * (256 * 6 / c_min) ≤ (1 / 6 : ℝ) * (s * Real.exp (-19.5 * s0)) := by
        have hc_leUpper : 6 * (6 * (256 * 6 / c_min)) ≤ 100000 / c_min := by
          rw [show (6 : ℝ) * (6 * (256 * 6 / c_min)) = 55296 / c_min by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hcmin.le
        have hexps0_le' : Real.exp (20.5 * s0) ≤ s := by
          calc Real.exp (20.5 * s0) ≤ Real.exp (400 * s0) :=
              Real.exp_le_exp.mpr (by linarith only [hs0_ge])
            _ ≤ s ^ (0.5 : ℝ) := hs_exp_big
            _ ≤ s := by
                calc s ^ (0.5 : ℝ) ≤ s ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
                  _ = s := Real.rpow_one s
        have hexp := mul_le_mul_of_nonneg_right hexps0_le' (Real.exp_pos (-19.5 * s0)).le
        have hlhs : Real.exp (20.5 * s0) * Real.exp (-19.5 * s0) = Real.exp s0 := by
          rw [← Real.exp_add]; congr 1; ring
        linarith only [hc_leUpper, hcinv_exp, hexp, hlhs]
      linarith only [hrc, hconst]
    have hterm3 : (1 + (3 : ℝ) * B_bound) * hitMarkBudget 3 c_min r M ≤
        (1 / 3 : ℝ) * (s * Real.exp (-19.5 * s0)) := by
      -- Bound `hitMarkBudget 3 c_min r M ≤ exp(2 s0) * (s * exp(-365 s0) + 1)`.
      set ρ_min : ℝ := c_min / 8 * r ^ (2 * 3)
      set C₁_max : ℝ := max (1 : ℝ) (16 / c_min)
      have hC₁_eq : C₁_max = 16 / c_min := max_eq_right (by
        have : 1 ≤ 16 / c_min := by rw [one_le_div hcmin]; linarith only [hcmin1]
        exact this)
      have hC₁_le : C₁_max ≤ 100000 / c_min := by
        rw [hC₁_eq]; exact div_le_div_of_nonneg_right (by norm_num) hcmin.le
      have hρ_eq : ρ_min = (c_min / 8) * Real.exp (-270 * s0) := by
        dsimp only [ρ_min, r]; rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
      have hM_div_ρ : M / ρ_min ≤ (8 / c_min) * s ^ (2 : ℝ) * Real.exp (-730 * s0) := by
        rw [hρ_eq]
        have hpos_den : 0 < (c_min / 8) * Real.exp (-270 * s0) := by positivity
        rw [div_le_iff₀ hpos_den]
        have hrhs : (8 / c_min) * s ^ (2 : ℝ) * Real.exp (-730 * s0) *
            ((c_min / 8) * Real.exp (-270 * s0)) = s ^ (2 : ℝ) * Real.exp (-1000 * s0) := by
          have hc8 : (8 / c_min) * (c_min / 8) = 1 := by
            rw [div_mul_div_comm, mul_comm (8 : ℝ) c_min, div_self (by positivity)]
          calc _ = ((8 / c_min) * (c_min / 8)) * s ^ (2 : ℝ) *
                (Real.exp (-730 * s0) * Real.exp (-270 * s0)) := by ring
            _ = s ^ (2 : ℝ) * Real.exp (-1000 * s0) := by
                rw [hc8, one_mul, ← Real.exp_add]; congr 2; ring
        linarith only [hM_ub, hrhs]
      have hsq_Mρ : ((100000 / c_min + 100000) * (s * Real.exp (-365 * s0))) ^ 2 =
          (100000 / c_min + 100000) ^ 2 * (s ^ (2 : ℝ) * Real.exp (-730 * s0)) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * (-365 * s0) = -730 * s0 by push_cast; ring,
          show s ^ 2 = s ^ (2 : ℝ) by norm_cast]
      have hsqrt_Mρ : Real.sqrt (M / ρ_min) ≤
          (100000 / c_min + 100000) * (s * Real.exp (-365 * s0)) := by
        have hsqrtM_le : Real.sqrt (M / ρ_min) ≤
            Real.sqrt (((100000 / c_min + 100000) * (s * Real.exp (-365 * s0))) ^ 2) := by
          refine Real.sqrt_le_sqrt (hM_div_ρ.trans ?_)
          rw [hsq_Mρ]
          have hc_le'' : 8 / c_min ≤ (100000 / c_min + 100000) ^ 2 := by
            have hle_left' : 8 / c_min ≤ 100000 / c_min + 100000 := by
              have := div_le_div_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 100000) hcmin.le
              linarith
            have hge1 : (1 : ℝ) ≤ 100000 / c_min + 100000 := by
              have : (0 : ℝ) ≤ 100000 / c_min := by positivity
              linarith
            exact hle_left'.trans (le_self_pow₀ hge1 (by decide))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hc_le'' (by positivity)
        rwa [Real.sqrt_sq (by positivity)] at hsqrtM_le
      have hsqrt_CMρ : 2 * Real.sqrt (C₁_max * M / ρ_min) ≤
          Real.exp s0 * (s * Real.exp (-365 * s0)) := by
        have hC₁_le' : C₁_max * M / ρ_min ≤ (100000 / c_min + 100000) ^ 2 *
            (s ^ (2 : ℝ) * Real.exp (-730 * s0)) := by
          rw [mul_div_assoc]
          have hmul := mul_le_mul hC₁_le hM_div_ρ (by positivity) (by positivity)
          have hprod : (100000 / c_min) * (8 / c_min) ≤ (100000 / c_min + 100000) ^ 2 := by
            have hc_le'' : 8 / c_min ≤ 100000 / c_min + 100000 := by
              have := div_le_div_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 100000) hcmin.le
              linarith
            have hc_le : 100000 / c_min ≤ 100000 / c_min + 100000 := by linarith
            rw [sq]; exact mul_le_mul hc_le hc_le'' (by positivity) (by positivity)
          calc C₁_max * (M / ρ_min)
              ≤ (100000 / c_min) * ((8 / c_min) * s ^ (2 : ℝ) * Real.exp (-730 * s0)) := hmul
            _ = ((100000 / c_min) * (8 / c_min)) * (s ^ (2 : ℝ) * Real.exp (-730 * s0)) := by ring
            _ ≤ (100000 / c_min + 100000) ^ 2 * (s ^ (2 : ℝ) * Real.exp (-730 * s0)) :=
                mul_le_mul_of_nonneg_right hprod (by positivity)
        have hsqrtC₁_le : Real.sqrt (C₁_max * M / ρ_min) ≤
            (100000 / c_min + 100000) * (s * Real.exp (-365 * s0)) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ (100000 / c_min + 100000) *
            (s * Real.exp (-365 * s0)))]
          exact Real.sqrt_le_sqrt (hC₁_le'.trans_eq hsq_Mρ.symm)
        have h2le : 2 * (100000 / c_min + 100000) ≤ Real.exp s0 := by
          set X : ℝ := 100000 / c_min + 100000
          have hge2 : (2 : ℝ) ≤ X := by
            have : (0 : ℝ) ≤ 100000 / c_min := by positivity
            dsimp only [X]; linarith
          have hX2 : 2 * X ≤ X ^ 2 := by nlinarith only [hge2]
          have hX4 : X ^ 2 ≤ X ^ 4 := by
            rw [show X ^ 4 = X ^ 2 * X ^ 2 by ring]
            nlinarith only [hX2, hge2, sq_nonneg X]
          exact (hX2.trans hX4).trans hC_exp
        calc 2 * Real.sqrt (C₁_max * M / ρ_min)
            ≤ 2 * ((100000 / c_min + 100000) * (s * Real.exp (-365 * s0))) := by
              linarith only [hsqrtC₁_le]
          _ = (2 * (100000 / c_min + 100000)) * (s * Real.exp (-365 * s0)) := by ring
          _ ≤ Real.exp s0 * (s * Real.exp (-365 * s0)) :=
              mul_le_mul_of_nonneg_right h2le (by positivity)
      have hbranch2 : (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) *
          ((1 + 4 * C₁_max) * (2 : ℝ) ^ (2 * 3) * (16 * Real.sqrt (M / ρ_min)) + 1) ≤
          Real.exp s0 * (s * Real.exp (-365 * s0) + 1) := by
        have h100_le : (100000 : ℝ) ≤ 100000 / c_min + 100000 := by
          have : (0 : ℝ) ≤ 100000 / c_min := by positivity
          linarith
        have hcoef : (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) *
            ((1 + 4 * C₁_max) * (2 : ℝ) ^ (2 * 3) * 16) * (100000 / c_min + 100000) ≤
            Real.exp s0 := by
          have hC₁_le' : 1 + 4 * C₁_max ≤ 100000 / c_min + 100000 := by
            rw [hC₁_eq]
            have hc_le' : 4 * (16 / c_min) ≤ 100000 / c_min := by
              rw [show (4 : ℝ) * (16 / c_min) = 64 / c_min by ring]
              exact div_le_div_of_nonneg_right (by norm_num) hcmin.le
            linarith only [hc_le']
          have hpow_le : (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) * ((2 :
            ℝ) ^ (2 * 3) * 16) ≤
              (100000 / c_min + 100000) ^ 2 := by
            have hnum : (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * 3) * 16) ≤
                100000 ^ 2 := by
              norm_num
            exact hnum.trans (pow_le_pow_left₀ (by norm_num) h100_le 2)
          have hexp : (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) *
              ((1 + 4 * C₁_max) * (2 : ℝ) ^ (2 * 3) * 16) * (100000 / c_min + 100000) ≤
              (100000 / c_min + 100000) ^ 4 := by
            have heq : (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) *
                ((1 + 4 * C₁_max) * (2 : ℝ) ^ (2 * 3) * 16) * (100000 / c_min + 100000) =
                ((2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * 3) * 16)) *
                ((1 + 4 * C₁_max) * (100000 / c_min + 100000)) := by ring
            rw [heq, show (100000 / c_min + 100000) ^ 4 =
              (100000 / c_min +
                100000) ^ 2 * ((100000 / c_min + 100000) * (100000 / c_min + 100000)) by ring]
            exact mul_le_mul hpow_le (mul_le_mul_of_nonneg_right hC₁_le' (by positivity))
              (by positivity)
              (by positivity)
          exact hexp.trans hC_exp
        have hconst1 : (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) ≤ Real.exp s0 := by
          have hpow_le : (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) ≤
            (100000 / c_min + 100000) ^ 4 :=
              by
            exact (by norm_num : (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) ≤ 100000 ^ 4).trans
              (pow_le_pow_left₀ (by norm_num) h100_le 4)
          exact hpow_le.trans hC_exp
        have hmul1 : (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) *
            ((1 + 4 * C₁_max) * (2 : ℝ) ^ (2 * 3) * (16 * Real.sqrt (M / ρ_min))) ≤
            Real.exp s0 * (s * Real.exp (-365 * s0)) := by
          have hle := mul_le_mul_of_nonneg_left hsqrt_Mρ
            (by positivity : 0 ≤ (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) *
              ((1 + 4 * C₁_max) * (2 : ℝ) ^ (2 * 3) * 16))
          calc _ = (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) *
                ((1 + 4 * C₁_max) * (2 : ℝ) ^ (2 * 3) * 16) * Real.sqrt (M / ρ_min) := by ring
            _ ≤ (2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) *
                ((1 + 4 * C₁_max) * (2 : ℝ) ^ (2 * 3) * 16) *
                ((100000 / c_min + 100000) * (s * Real.exp (-365 * s0))) := hle
            _ = ((2 : ℝ) ^ (2 * 3) * ((2 * 3 : ℕ) : ℝ) *
                ((1 + 4 * C₁_max) * (2 : ℝ) ^ (2 * 3) * 16) * (100000 / c_min + 100000)) *
                (s * Real.exp (-365 * s0)) := by ring
            _ ≤ Real.exp s0 * (s * Real.exp (-365 * s0)) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
        rw [mul_add, mul_one, mul_add, mul_one]
        exact add_le_add hmul1 hconst1
      have hbud_le : hitMarkBudget 3 c_min r M ≤
          Real.exp s0 * (s * Real.exp (-365 * s0) + 1) := by
        unfold hitMarkBudget
        exact max_le (hsqrt_CMρ.trans (by nlinarith [Real.exp_pos s0])) hbranch2
      have h13B : 1 + 3 * B_bound ≤ 40 * Real.exp (280 * s0) := by
        have h1e : (1 : ℝ) ≤ Real.exp (280 * s0) := Real.one_le_exp (by linarith only [hs0_ge])
        dsimp only [B_bound]; linarith only [h1e]
      have hprod := mul_le_mul h13B hbud_le (by
        unfold hitMarkBudget; exact le_trans (by positivity) (le_max_left _ _))
        (by positivity)
      have ha : 40 * Real.exp (280 * s0) * (Real.exp s0 * (s * Real.exp (-365 * s0))) ≤
          (1 / 6 : ℝ) * (s * Real.exp (-19.5 * s0)) := by
        have hconst_le : (240 : ℝ) ≤ Real.exp (64.5 * s0) := by
          have := Real.add_one_le_exp (64.5 * s0); linarith only [this, hs0_ge]
        have hs_le : 240 * (s * Real.exp (-84 * s0)) ≤ s * Real.exp (-19.5 * s0) := by
          calc 240 * (s * Real.exp (-84 * s0))
              ≤ Real.exp (64.5 * s0) * (s * Real.exp (-84 * s0)) :=
                mul_le_mul_of_nonneg_right hconst_le (by positivity)
            _ = s * (Real.exp (64.5 * s0) * Real.exp (-84 * s0)) := by ring
            _ = s * Real.exp (-19.5 * s0) := by rw [← Real.exp_add]; congr 2; ring
        have heq : 40 * Real.exp (280 * s0) * (Real.exp s0 * (s * Real.exp (-365 * s0))) =
            40 * (s * Real.exp (-84 * s0)) := by
          calc _ = 40 * (s * (Real.exp (280 * s0) * Real.exp s0 * Real.exp (-365 * s0))) := by ring
            _ = 40 * (s * Real.exp (-84 * s0)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 3; ring
        linarith only [hs_le, heq]
      have hb : 40 * Real.exp (280 * s0) * Real.exp s0 ≤
          (1 / 6 : ℝ) * (s * Real.exp (-19.5 * s0)) := by
        have hconst_le : (240 : ℝ) ≤ Real.exp (99.5 * s0) := by
          have := Real.add_one_le_exp (99.5 * s0); linarith only [this, hs0_ge]
        have hexps0_le : 240 * Real.exp (300.5 * s0) ≤ s := by
          calc 240 * Real.exp (300.5 * s0)
              ≤ Real.exp (99.5 * s0) * Real.exp (300.5 * s0) :=
                mul_le_mul_of_nonneg_right hconst_le (Real.exp_pos _).le
            _ = Real.exp (400 * s0) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ s ^ (0.5 : ℝ) := hs_exp_big
            _ ≤ s := by
                calc s ^ (0.5 : ℝ) ≤ s ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
                  _ = s := Real.rpow_one s
        have hexp' := mul_le_mul_of_nonneg_right hexps0_le (Real.exp_pos (-19.5 * s0)).le
        have hlhs : 240 * Real.exp (300.5 * s0) * Real.exp (-19.5 * s0) =
            240 * (Real.exp (280 * s0) * Real.exp s0) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        linarith only [hexp', hlhs]
      have hsplit : 40 * Real.exp (280 * s0) * (Real.exp s0 * (s * Real.exp (-365 * s0) + 1)) =
          40 * Real.exp (280 * s0) * (Real.exp s0 * (s * Real.exp (-365 * s0))) +
          40 * Real.exp (280 * s0) * Real.exp s0 := by ring
      linarith only [hprod, hsplit, ha, hb]
    linarith only [hterm1, hterm2, hterm3]

/-- Exiting-triple absorption (`T*_out`): if at least half of `R_S^3` lies in exiting clusters,
`recursive_absorb` absorbs a fixed positive constant fraction of `R_S` into `V + V + B_{r_cl +
3 r_S + 45}(F_S ∪ S_mark)` with `|S_mark| ≤ s exp(-19.5 s₀)`. -/
theorem cover_external_points :
    ∃ (c_abs S₀ : ℝ), 0 < c_abs ∧ 2 ≤ S₀ ∧
      ∀ {G : Type} [AddCommGroup G] [DecidableEq G]
        {R R_S V F_S : Finset G} {r_S r_cl : ℕ} {s : ℝ},
        S₀ ≤ s →
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        R_S.Nonempty → (hRSR : R_S ⊆ R) → (0 : G) ∈ V →
        (1 / 4 : ℝ) * s ^ (1.0005 : ℝ) ≤ (R_S.card : ℝ) →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) * Real.exp (-1000 * s0) →
        (V.card : ℝ) ≤ s * Real.exp (25 * s0) →
        (∀ x ∈ R \ R_S, x ∈ V + V + ballOn F_S r_S) →
        ∀ (cl : Bag3 R → Bag3 R),
          (∀ M : Bag3 R, 2 ≤ (Finset.univ.filter fun M' : Bag3 R => cl M' = cl M).card) →
          (∀ M₁ M₂ : Bag3 R, cl M₁ = cl M₂ →
            bag3Sum M₁ - bag3Sum M₂ ∈ ballOn F_S r_cl) →
          let T_out : Finset (Fin 3 → ↥R_S) :=
            Finset.univ.filter fun u =>
              (Finset.univ.filter fun M : Bag3 R_S =>
                cl (embBag3Sub hRSR M) = cl (embBag3Sub hRSR (toBag3 u))).card < 2
          (1 / 2 : ℝ) * (R_S.card : ℝ) ^ 3 ≤ (T_out.card : ℝ) →
          ∃ S_mark : Finset G,
            (S_mark.card : ℝ) ≤ s * Real.exp (-19.5 * s0) ∧
            c_abs * (R_S.card : ℝ) ≤
              ((R_S ∩ (V + V + ballOn (F_S ∪ S_mark) (r_cl + 3 * r_S + 45))).card : ℝ) :=
                by
  let c₀ : ℝ := 1 / 14
  let c_min : ℝ := c₀ / densityFactor 3 ^ 9
  have hcmin_pos : 0 < c_min := by
    have := densityFactor_pos 3; dsimp only [c_min, c₀]; positivity
  have hcmin_le1 : c_min ≤ 1 := by
    have hdensityFac_one : 1 ≤ densityFactor 3 ^ 9 :=
      one_le_pow₀ (densityFactor_ge_one 3)
    have hc_le : c_min ≤ c₀ := div_le_self (by norm_num) hdensityFac_one
    dsimp only [c₀] at hc_le; linarith
  let C_loss : ℝ := max (1 / c_min) (hitLossConst 3 c_min)
  have hCloss_pos : 0 < C_loss := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let L_thr : ℝ := max ((10 : ℝ) ^ (25 : ℕ))
    ((Real.log ((100000 / c_min + 100000) ^ 4 + 10) + 10) ^ 2)
  refine ⟨1 / C_loss, Real.exp L_thr, by positivity, by
    have hconst_le : (2 : ℝ) ≤ L_thr :=
        (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ)).trans (le_max_left _ _)
    have := Real.add_one_le_exp L_thr; linarith, ?_⟩
  intro G _ _ R R_S V F_S r_S r_cl s hs s0 hRSne hRSR h0V hRS_lb hRS_ub hV_ub hRS_cov
    cl hcl2 hdiam T_out hTout_ge
  classical
  have hlogs : L_thr ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s := (le_max_left _ _).trans hlogs
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hs1 : 1 < s := by
    have := Real.exp_lt_exp.mpr hlogs_pos; rwa [Real.exp_zero, Real.exp_log hs0] at this
  have hs0_ge : (10 ^ 15 : ℝ) ≤ s0 := by
    have hpow_le : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s0 :=
      Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 ^ 15 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le, hpow_eq]
  have hC_exp : (100000 / c_min + 100000) ^ 4 ≤ Real.exp s0 := by
    have hsq : (Real.log ((100000 / c_min + 100000) ^ 4 + 10) + 10) ^ 2 ≤ Real.log s :=
      (le_max_right _ _).trans hlogs
    have hnn : 0 ≤ Real.log ((100000 / c_min + 100000) ^ 4 + 10) + 10 := by
      have hpos4 : (0 : ℝ) ≤ (100000 / c_min + 100000) ^ 4 := by positivity
      have : 0 ≤ Real.log ((100000 / c_min + 100000) ^ 4 + 10) := Real.log_nonneg (by linarith)
      linarith
    have hsqrt : Real.log ((100000 / c_min + 100000) ^ 4 + 10) + 10 ≤
        (Real.log s) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact (Real.le_sqrt hnn hlogs_pos.le).mpr hsq
    have hhalf : (Real.log s) ^ ((1 : ℝ) / 2) ≤ s0 :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num at hlogs25; linarith) (by norm_num)
    have hlt : Real.log ((100000 / c_min + 100000) ^ 4 + 10) ≤ s0 := by
        linarith only [hsqrt, hhalf]
    have hexp := Real.exp_le_exp.mpr hlt
    rw [Real.exp_log (by positivity)] at hexp; linarith only [hexp]
  -- For every `u ∈ T_out`, pick a cluster mate `w' : Fin 3 → ↥R` with some entry ∉
  -- `R_S`.
  have hex_mate : ∀ u : Fin 3 → ↥R_S, u ∈ T_out →
      ∃ w' : Fin 3 → ↥R, cl (toBag3 w') = cl (embBag3Sub hRSR (toBag3 u)) ∧
        ∃ k : Fin 3, (w' k).val ∉ R_S := by
    intro u hu
    have hlt2 := (Finset.mem_filter.mp hu).2
    have hge2 := hcl2 (embBag3Sub hRSR (toBag3 u))
    have hex_ne : ∃ M' : Bag3 R, cl M' = cl (embBag3Sub hRSR (toBag3 u)) ∧
        M' ≠ embBag3Sub hRSR (toBag3 u) := by
      obtain ⟨M₁, hM₁, M₂, hM₂, hfirstPair⟩ := Finset.one_lt_card.mp (by omega : 1 <
        (Finset.univ.filter fun M' : Bag3 R => cl M' = cl (embBag3Sub hRSR (toBag3 u))).card)
      by_cases hdensityFac_one : M₁ = embBag3Sub hRSR (toBag3 u)
      · exact ⟨M₂, (Finset.mem_filter.mp hM₂).2,
          fun h => hfirstPair (hdensityFac_one.trans h.symm)⟩
      · exact ⟨M₁, (Finset.mem_filter.mp hM₁).2, hdensityFac_one⟩
    obtain ⟨M', hclM', hneM'⟩ := hex_ne
    obtain ⟨w', hw'⟩ := exists_tuple_of_bag3 M'
    refine ⟨w', hw'.symm ▸ hclM', ?_⟩
    by_contra hall
    push Not at hall
    let wS : Fin 3 → ↥R_S := fun k => ⟨(w' k).val, hall k⟩
    have hemb_eq : embBag3Sub hRSR (toBag3 wS) = M' := by
      rw [← hw']; apply Subtype.ext
      simp [embBag3Sub, toBag3, wS, bag]
    have hne_bag : toBag3 wS ≠ toBag3 u :=
        fun h => hneM' (hemb_eq ▸ congrArg (embBag3Sub hRSR) h)
    have hpair : ({toBag3 wS, toBag3 u} : Finset (Bag3 R_S)) ⊆
        Finset.univ.filter fun M : Bag3 R_S =>
          cl (embBag3Sub hRSR M) = cl (embBag3Sub hRSR (toBag3 u)) := by
      intro M hM
      rcases Finset.mem_insert.mp hM with rfl | hM'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hemb_eq, hclM']⟩
      · rw [Finset.mem_singleton.mp hM']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hcard := (Finset.card_pair hne_bag).symm.trans_le (Finset.card_le_card hpair)
    omega
  let mate (u : Fin 3 → ↥R_S) : Fin 3 → ↥R :=
    if h : u ∈ T_out then (hex_mate u h).choose else fun i => ⟨(u i).val, hRSR (u i).prop⟩
  have hmate_spec : ∀ u ∈ T_out,
      cl (toBag3 (mate u)) = cl (embBag3Sub hRSR (toBag3 u)) ∧
      ∃ k : Fin 3, (mate u k).val ∉ R_S := fun u hu => by
    simp only [mate, hu, ↓reduceDIte]; exact (hex_mate u hu).choose_spec
  let inMask (u : Fin 3 → ↥R_S) : Finset (Fin 3) :=
    Finset.univ.filter fun k => (mate u k).val ∈ R_S
  let Masks : Finset (Finset (Fin 3)) := Finset.univ.erase Finset.univ
  have hMasks_card : Masks.card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
    rfl
  have hMasks_ne : Masks.Nonempty := Finset.card_pos.mp (by omega)
  have hmask_mem : ∀ u ∈ T_out, inMask u ∈ Masks := fun u hu => by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    obtain ⟨k, hk⟩ := (hmate_spec u hu).2
    have hm : k ∈ inMask u := heq.symm ▸ Finset.mem_univ k
    exact hk (Finset.mem_filter.mp hm).2
  obtain ⟨S_in, hSin_M, hSin_max⟩ :=
    Masks.exists_max_image (fun S => (T_out.filter fun u => inMask u = S).card) hMasks_ne
  let T_sub := T_out.filter fun u => inMask u = S_in
  have hTsub_ge : c₀ * (R_S.card : ℝ) ^ 3 ≤ (T_sub.card : ℝ) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := inMask) (s := T_out) (t := Masks) hmask_mem
    have hcardT_le : T_out.card ≤ 7 * T_sub.card := by
      rw [hfib]
      calc ∑ S ∈ Masks, (T_out.filter fun u => inMask u = S).card
          ≤ ∑ _S ∈ Masks, T_sub.card := Finset.sum_le_sum fun S hS => hSin_max S hS
        _ = 7 * T_sub.card := by rw [Finset.sum_const, hMasks_card, smul_eq_mul]
    have h7R : (T_out.card : ℝ) ≤ 7 * (T_sub.card : ℝ) := by exact_mod_cast hcardT_le
    dsimp only [c₀]; linarith only [hTout_ge, h7R]
  -- Set up `I_in = Fin 3`, `I_out = ↥S_in`, `I_free = ↥(S_inᶜ) × Fin 2` for
  -- `recursive_absorb`.
  have hSin_lt3 : S_in.card < 3 := by
    have hne := (Finset.mem_erase.mp hSin_M).1
    have hle : S_in.card ≤ 3 := by
      simpa using Finset.card_le_univ S_in
    have hne3 : S_in.card ≠ 3 := fun hthird => hne (Finset.eq_univ_of_card S_in (by
      simpa using hthird))
    omega
  let A_act : Finset (Fin 3) := Finset.univ
  let F_act : Finset (↥(S_inᶜ) × Fin 2) := Finset.univ
  let toAct (u : Fin 3 → ↥R_S) : A_act → ↥R_S := fun a => u a.1
  let fromAct (w : A_act → ↥R_S) : Fin 3 → ↥R_S := fun i => w ⟨i, Finset.mem_univ i⟩
  have htoAct_inj : Function.Injective toAct := fun u₁ u₂ h => funext fun i =>
    congrFun h ⟨i, Finset.mem_univ i⟩
  let T_act : Finset (A_act → ↥R_S) := T_sub.image toAct
  have hTact_card : T_act.card = T_sub.card := Finset.card_image_of_injective _ htoAct_inj
  have hdecomp : ∀ x : G, x ∈ R \ R_S →
      ∃ p : G × G, p.1 ∈ V ∧ p.2 ∈ V ∧ x - (p.1 + p.2) ∈ ballOn F_S r_S :=
        fun x hx => by
    obtain ⟨vv, hvv, e, he, hsum⟩ := Finset.mem_add.mp (hRS_cov x hx)
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Finset.mem_add.mp hvv
    exact ⟨(v₁, v₂), hv₁, hv₂,
      by rwa [show x - (v₁ + v₂) = e by rw [← hsum]; abel]⟩
  let pairOf (x : G) : G × G := if h : x ∈ R \ R_S then (hdecomp x h).choose else (0, 0)
  have hpairOf_spec : ∀ x ∈ R \ R_S,
      (pairOf x).1 ∈ V ∧ (pairOf x).2 ∈ V ∧
      x - ((pairOf x).1 + (pairOf x).2) ∈ ballOn F_S r_S := fun x hx => by
    simp only [pairOf, hx, ↓reduceDIte]; exact (hdecomp x hx).choose_spec
  let u_out (w : A_act → ↥R_S) (k : ↥S_in) : ↥R_S :=
    if h : (mate (fromAct w) k.1).val ∈ R_S then ⟨(mate (fromAct w) k.1).val, h⟩
    else ⟨(fromAct w 0).val, (fromAct w 0).prop⟩
  let f_free (w : A_act → ↥R_S) (p : ↥(S_inᶜ) × Fin 2) : G :=
    if p.2 = 0 then (pairOf (mate (fromAct w) p.1.1).val).1
    else (pairOf (mate (fromAct w) p.1.1).val).2
  let E_ball : Finset G := ballOn F_S (r_cl + 3 * r_S)
  have hF_card : F_act.card = 2 * (3 - S_in.card) := by
    have hcomp : S_inᶜ.card = 3 - S_in.card := by
      have := Finset.card_compl_add_card S_in
      rw [Fintype.card_fin] at this
      omega
    simp only [F_act, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      hcomp, mul_comm]
  have hIout_card : Fintype.card ↥S_in = S_in.card := Fintype.card_coe _
  obtain ⟨hΛ_floor, hΛ_small, hSmark_ub⟩ :=
    small_absorption_budget hcmin_pos hcmin_le1 hs0 hs1 hlogs25 hs0_ge hC_exp hRS_lb hRS_ub hV_ub
  let r_s : ℝ := Real.exp (-45 * s0)
  let η_s : ℝ := Real.exp (-280 * s0)
  let B_bd : ℝ := 12 * Real.exp (280 * s0)
  have hr_lt1 : r_s < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hs0_ge])
  have hB_ge1 : 1 ≤ B_bd := by
    have := Real.one_le_exp (by linarith only [hs0_ge] : 0 ≤ 280 * s0)
    dsimp only [B_bd]; linarith only [this]
  have hB_heavy : ∀ dV : ℕ, dV ≤ 2 * 3 → 2 * (dV : ℝ) / η_s ≤ B_bd := fun dV hdV => by
    have hdVR : (dV : ℝ) ≤ 6 := by exact_mod_cast hdV
    dsimp only [η_s, B_bd]
    rw [show (-280 : ℝ) * s0 = -(280 * s0) by ring, Real.exp_neg, div_inv_eq_mul]
    nlinarith [Real.exp_pos (280 * s0)]
  have heq_T : ∀ w ∈ T_act,
      (∀ a (_ : a ∈ (∅ : Finset (Fin 3))),
        (fun _ _ =>
          (0 : G)) w a ∈ (fun _ _ => (∅ : Finset G)) a (w ⟨a, Finset.mem_univ a⟩)) ∧
      (∀ p ∈ F_act, f_free w p ∈ V) ∧
      (∑ a : A_act, (w a : G)) - (∑ k : ↥S_in, (u_out w k : G)) -
        (∑ a ∈ (∅ : Finset (Fin 3)), (0 : G)) - (∑ p ∈ F_act, f_free w p) ∈ E_ball := by
    intro w hw
    obtain ⟨u, huSub, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨huOut, huMask⟩ := Finset.mem_filter.mp huSub
    have hfrom : fromAct (toAct u) = u := by funext i; rfl
    have hin_mem : ∀ k : ↥S_in, (mate u k.1).val ∈ R_S := fun k => by
      have hk : k.1 ∈ inMask u := by rw [huMask]; exact k.2
      exact (Finset.mem_filter.mp hk).2
    have hout_mem : ∀ k : ↥(S_inᶜ), (mate u k.1).val ∈ R \ R_S := fun k => by
      refine Finset.mem_sdiff.mpr ⟨(mate u k.1).prop, fun hmem => ?_⟩
      let x : Fin 3 := k.1
      have hnot : x ∉ S_in := Finset.mem_compl.mp k.2
      have hin : x ∈ inMask u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      rw [huMask] at hin
      exact hnot hin
    refine ⟨fun a ha => by simp at ha, fun p _ => ?_, ?_⟩
    · dsimp only [f_free]; rw [hfrom]
      have hsp := hpairOf_spec _ (hout_mem p.1)
      split_ifs <;> [exact hsp.1; exact hsp.2.1]
    · have hsum_in : (∑ a : A_act, ((toAct u a) : G)) = ∑ i : Fin 3, (u i).val := by
        simp [A_act, toAct]
      have hsum_out : (∑ k : ↥S_in, (u_out (toAct u) k : G)) = ∑ k ∈ S_in, (mate u k).val :=
          by
        rw [← Finset.sum_attach S_in (fun k => (mate u k).val)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hmk := hin_mem k
        simp only [u_out, hfrom, hmk, ↓reduceDIte]
      have hsum_free : (∑ p ∈ F_act, f_free (toAct u) p) =
          ∑ k ∈ S_inᶜ, ((pairOf (mate u k).val).1 + (pairOf (mate u k).val).2) := by
        dsimp only [F_act]
        rw [Fintype.sum_prod_type, ← Finset.sum_attach S_inᶜ]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fin.sum_univ_two]; dsimp only [f_free]; rw [hfrom]; simp
      have hsum_mate : (∑ i : Fin 3, (mate u i).val) =
          (∑ k ∈ S_in, (mate u k).val) + ∑ k ∈ S_inᶜ, (mate u k).val := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      have hcl_err : (∑ i : Fin 3, (u i).val) - (∑ i : Fin 3, (mate u i).val) ∈
          ballOn F_S r_cl := by
        have hd := hdiam _ _ (hmate_spec u huOut).1.symm
        rw [bag3Sum_embBag3Sub, bag3Sum_toBag3] at hd
        exact hd
      have herr_c : (∑ k ∈ S_inᶜ, ((mate u k).val -
          ((pairOf (mate u k).val).1 + (pairOf (mate u k).val).2))) ∈
          ballOn F_S (3 * r_S) := by
        have hsum_b : ∀ (S : Finset (Fin 3)) (g : Fin 3 → G),
            (∀ k ∈ S, g k ∈ ballOn F_S r_S) →
            (∑ k ∈ S, g k) ∈ ballOn F_S (S.card * r_S) := by
          intro S g hg
          induction S using Finset.induction_on with
          | empty => simp [zero_mem_ballOn]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
            exact add_mem_ballOn (hg a (Finset.mem_insert_self _ _))
              (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
        have hsum' := hsum_b S_inᶜ (fun k => (mate u k).val -
            ((pairOf (mate u k).val).1 + (pairOf (mate u k).val).2))
          (fun k hk => (hpairOf_spec _ (hout_mem ⟨k, hk⟩)).2.2)
        have hle : S_inᶜ.card * r_S ≤ 3 * r_S :=
          Nat.mul_le_mul_right r_S (by simpa using Finset.card_le_univ S_inᶜ)
        exact ballOn_mono le_rfl hle hsum'
      have hcomb := add_mem_ballOn hcl_err herr_c
      have halg : (∑ a : A_act, (toAct u a : G)) - (∑ k : ↥S_in, (u_out (toAct u) k : G)) -
          (∑ a ∈ (∅ : Finset (Fin 3)), (0 : G)) - (∑ p ∈ F_act, f_free (toAct u) p) =
          ((∑ i : Fin 3, (u i).val) - (∑ i : Fin 3, (mate u i).val)) +
          ∑ k ∈
            S_inᶜ, ((mate u k).val - ((pairOf (mate u k).val).1 + (pairOf (mate u k).val).2)) :=
            by
        rw [hsum_in, hsum_out, hsum_free, hsum_mate, Finset.sum_sub_distrib]; simp; abel
      rw [halg]; exact hcomb
  obtain ⟨S_mark, Y, hSmark_card, hY_card, hY_abs⟩ :=
    recursive_absorb (I_in := Fin 3) (I_out := ↥S_in)
      (I_free := ↥(S_inᶜ) × Fin 2) 3 (by decide) V h0V R_S hRSne
      (r := r_s) (η := η_s) (B_bound := B_bd)
      (Real.exp_pos _) hr_lt1 (Real.exp_pos _) hB_ge1 hB_heavy hΛ_floor
      9 A_act ∅ F_act E_ball c₀ T_act (fun _ _ => ∅) u_out (fun _ _ => 0) f_free
      (by rw [hF_card]; simp [A_act]; omega)
      (by simp [A_act]) (by rw [hF_card]; omega) (Finset.empty_subset _)
      (by rw [hIout_card]; simp [A_act]; omega)
      (by rw [hF_card, hIout_card]; simp [A_act])
      (by dsimp only [c₀]; norm_num) (by dsimp only [c₀]; norm_num)
      hΛ_small (by rw [hTact_card]; simpa [A_act] using hTsub_ge)
      (fun a ha => by simp at ha) heq_T
  refine ⟨S_mark, hSmark_card.trans hSmark_ub, ?_⟩
  obtain ⟨k45, hk45⟩ : ∃ k : ℕ, k = 45 := ⟨45, rfl⟩
  rw [← hk45]
  have hY_cov : Y.image Subtype.val ⊆
      R_S ∩ (V + V + ballOn (F_S ∪ S_mark) (r_cl + 3 * r_S + k45)) := by
    intro x hx
    obtain ⟨xs, hxs, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_inter.mpr ⟨xs.prop, ?_⟩
    have habs := hY_abs xs hxs
    rw [two_nsmul] at habs
    obtain ⟨vv, hvv, ee, hee, hsum⟩ := Finset.mem_add.mp habs
    obtain ⟨e1, he1, e2, he2, rfl⟩ := Finset.mem_add.mp hee
    have hrad45 : 5 * (A_act.card + F_act.card) ≤ k45 := by
      rw [hk45, hF_card]; simp [A_act]; omega
    have he1' : e1 ∈ ballOn (F_S ∪ S_mark) (r_cl + 3 * r_S) :=
      ballOn_mono Finset.subset_union_left le_rfl he1
    have he2' : e2 ∈ ballOn (F_S ∪ S_mark) k45 :=
      ballOn_mono Finset.subset_union_right hrad45 he2
    rw [← hsum]
    exact Finset.add_mem_add hvv (add_mem_ballOn he1' he2')
  have hY_lb : (1 / C_loss) * (R_S.card : ℝ) ≤ (Y.card : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hCloss_pos, mul_comm]
    exact hY_card
  have hY_img : (Y.image Subtype.val).card = Y.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  exact hY_lb.trans (by exact_mod_cast (hY_img ▸ Finset.card_le_card hY_cov))

/-- The small remainder bound: whenever `s^1.0005 / 4 ≤ |R_S| ≤ s^2 exp(-1000 s₀)`, adds no
alphabet letters (`V_add = ∅`), adds at most `s exp(-19.5 s₀)` marks, and covers a fixed
constant fraction `c_abs * |R_S|` of `R_S`. -/
theorem eliminate_small_remainder :
    ∃ (c_abs S₀ : ℝ), 0 < c_abs ∧ 2 ≤ S₀ ∧
      ∀ {G : Type} [AddCommGroup G] [DecidableEq G]
        {R R_S V F₀ F_S : Finset G} {r₀ r_S r_cl M_mark M_rad : ℕ} {θ s : ℝ},
        S₀ ≤ s →
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        R_S.Nonempty → R_S ⊆ R → (0 : G) ∈ V → F₀ ⊆ F_S →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
        (1 / 4 : ℝ) * s ^ (1.0005 : ℝ) ≤ (R_S.card : ℝ) →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) * Real.exp (-1000 * s0) →
        (V.card : ℝ) ≤ s * Real.exp (25 * s0) →
        ((F_S \ F₀).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) →
        (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (M_mark : ℝ) →
        r_cl + 4 ≤ M_rad * r₀ →
        θ ≤ Real.exp (-2 * s0) →
        (∀ x ∈ R \ R_S, x ∈ V + V + ballOn F_S r_S) →
        ∀ (cl : Bag3 R → Bag3 R),
          (∀ M : Bag3 R, 2 ≤ (Finset.univ.filter fun M' : Bag3 R => cl M' = cl M).card) →
          (∀ M₁ M₂ : Bag3 R, cl M₁ = cl M₂ →
            bag3Sum M₁ - bag3Sum M₂ ∈ ballOn F_S r_cl) →
          ∃ S_mark : Finset G,
            (S_mark.card : ℝ) ≤ s * Real.exp (-19.5 * s0) ∧
            c_abs * (R_S.card : ℝ) ≤
              ((R_S ∩ (V + V + ballOn (F_S ∪ S_mark) (r_cl + 3 * r_S + 45))).card : ℝ) :=
                by
  obtain ⟨S₁, hS₁_2, hTin⟩ := internal_contradiction
  obtain ⟨c_abs, S₂, hc_pos, hS₂_2, hTout⟩ := cover_external_points
  refine ⟨c_abs, max S₁ S₂, hc_pos, hS₁_2.trans (le_max_left _ _), ?_⟩
  intro G _ _ R R_S V F₀ F_S r₀ r_S r_cl M_mark M_rad θ s hs s0 hRSne hRSR h0V hF0S hPack
    hRS_lb hRS_ub hV_ub hFS_bud hMmark hrad hθ hRS_cov cl hcl2 hdiam
  classical
  let T_in : Finset (Fin 3 → ↥R_S) :=
    Finset.univ.filter fun u =>
      2 ≤ (Finset.univ.filter fun M : Bag3 R_S =>
        cl (embBag3Sub hRSR M) = cl (embBag3Sub hRSR (toBag3 u))).card
  let T_out : Finset (Fin 3 → ↥R_S) :=
    Finset.univ.filter fun u =>
      (Finset.univ.filter fun M : Bag3 R_S =>
        cl (embBag3Sub hRSR M) = cl (embBag3Sub hRSR (toBag3 u))).card < 2
  have hpart : T_in.card + T_out.card = Fintype.card ↥R_S ^ 3 := by
    have hleft :=
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3 → ↥R_S)))
      (p := fun u => 2 ≤ (Finset.univ.filter fun M : Bag3 R_S =>
        cl (embBag3Sub hRSR M) = cl (embBag3Sub hRSR (toBag3 u))).card)
    have hcard : (Finset.univ : Finset (Fin 3 → ↥R_S)).card = Fintype.card ↥R_S ^ 3 := by
      simp
    simpa only [T_in, T_out, not_le, hcard] using hleft
  by_cases hhalf : Fintype.card ↥R_S ^ 3 ≤ 2 * T_in.card
  · exact (hTin ((le_max_left _ _).trans hs) hRSne hRSR hF0S hPack hRS_ub hFS_bud hMmark hrad hθ
      cl hdiam hhalf).elim
  · have hTout_ge : (1 / 2 : ℝ) * (R_S.card : ℝ) ^ 3 ≤ (T_out.card : ℝ) := by
      have hnat : Fintype.card ↥R_S ^ 3 ≤ 2 * T_out.card := by omega
      rw [Fintype.card_coe] at hnat
      have hR : (R_S.card : ℝ) ^ 3 ≤ 2 * (T_out.card : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    exact hTout ((le_max_right _ _).trans hs) hRSne hRSR h0V hRS_lb hRS_ub hV_ub hRS_cov
      cl hcl2 hdiam hTout_ge

end

end TripleSums
