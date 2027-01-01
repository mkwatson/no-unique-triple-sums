/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.WingAbsorption
public import TripleSums.SquareCover

/-!
We locate the two cores inside the union of the wings and exclude the possibility that both
cores are small. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise

/-! ### Inclusions for split cores -/

/-- Charging the outer core to the error leaves the inner core and the first wing. -/
private lemma split_core_subset_inner_core_union_wing {G : Type*} [AddCommGroup G] [DecidableEq G]
    (W₁ U₂ I₁ I₂ E₀ : Finset G) (h0E₀ : (0 : G) ∈ E₀) :
    let V_sp := W₁ ∪ U₂ ∪ I₁ ∪ I₂
    let InC4 : G → G → Prop := fun u v => IsSplitCorePair W₁ U₂ I₂ u v
    let V₃ := insert (0 : G) U₂ ∪ insert (0 : G) U₂ ∪ I₂
    let InC3 : G → G → Prop := fun u v =>
      u ∈ insert (0 : G) U₂ ∨ v ∈ insert (0 : G) U₂ ∨
        (u ∈ insert (0 : G) U₂ ∧ v ∈ insert (0 : G) U₂)
    let _ : DecidableRel InC4 := Classical.decRel InC4
    let _ : DecidableRel InC3 := Classical.decRel InC3
    coreSumset V_sp InC4 + E₀ ⊆ (coreSumset V₃ InC3 ∪ I₁) + cost2Ball E₀ W₁ 2 := by
  intro V_sp InC4 V₃ InC3 _ _ a ha
  obtain ⟨uv, huv, e, he, rfl⟩ := Finset.mem_add.mp ha
  obtain ⟨⟨u, v⟩, hpair, rfl⟩ := Finset.mem_image.mp huv
  obtain ⟨huvV, hinc⟩ := Finset.mem_filter.mp hpair
  obtain ⟨huV, hvV⟩ := Finset.mem_product.mp huvV
  have hcp3 : CorePairProp V₃ InC3 :=
    corePairProp_three_parts (insert 0 U₂) (insert 0 U₂) I₂ (Finset.mem_insert_self 0 U₂)
  have he2 : e ∈ (2 : ℕ) • E₀ :=
    nsmul_subset_nsmul_of_zero h0E₀ (by decide : 1 ≤ 2)
      (by simpa [one_nsmul] using he)
  have h2_of_W1 : ∀ x ∈ W₁, ∀ y ∈ V_sp,
      x + y + e ∈ (coreSumset V₃ InC3 ∪ I₁) + cost2Ball E₀ W₁ 2 := by
    intro x hxW y hyV
    have hxB : x ∈ signedBall 1 W₁ := mem_signedBall_one hxW
    have hxB2 : x ∈ signedBall 2 W₁ := by
      simpa using signedBall_add_mem hxB (zero_mem_signedBall 1 W₁)
    have hxe : x + e ∈ cost2Ball E₀ W₁ 2 :=
      Finset.mem_add.mpr ⟨e, he2, x, hxB2, by abel⟩
    simp only [V_sp, Finset.mem_union] at hyV
    rcases hyV with ((hyW | hyU) | hyI1) | hyI2
    · have hxyB : x + y ∈ signedBall 2 W₁ :=
        signedBall_add_mem hxB (mem_signedBall_one hyW)
      exact Finset.mem_add.mpr ⟨0, Finset.mem_union_left _ (zero_mem_coreSumset hcp3),
        x + y + e, Finset.mem_add.mpr ⟨e, he2, x + y, hxyB, by abel⟩, by abel⟩
    · have hyV3 : y ∈ V₃ := Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem hyU))
      exact Finset.mem_add.mpr ⟨y, Finset.mem_union_left _ (mem_coreSumset_of_mem_V hcp3 hyV3),
        x + e, hxe, by abel⟩
    · exact Finset.mem_add.mpr ⟨y, Finset.mem_union_right _ hyI1, x + e, hxe, by abel⟩
    · have hyV3 : y ∈ V₃ := Finset.mem_union_right _ hyI2
      exact Finset.mem_add.mpr ⟨y, Finset.mem_union_left _ (mem_coreSumset_of_mem_V hcp3 hyV3),
        x + e, hxe, by abel⟩
  rcases hinc with huW | hvW | ⟨hU12, huUI, hvUI⟩
  · exact h2_of_W1 u huW v hvV
  · rw [add_comm u v]; exact h2_of_W1 v hvW u huV
  · have huV3 : u ∈ V₃ := by
      rcases huUI with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem h))
      · exact Finset.mem_union_right _ h
    have hvV3 : v ∈ V₃ := by
      rcases hvUI with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem h))
      · exact Finset.mem_union_right _ h
    have hinc3 : InC3 u v := by
      rcases hU12 with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h))
    exact Finset.mem_add.mpr ⟨u + v, Finset.mem_union_left _ (add_mem_coreSumset huV3 hvV3 hinc3),
      e, Finset.mem_add.mpr ⟨e, he2, 0, zero_mem_signedBall 2 W₁, add_zero e⟩, rfl⟩

/-- Charging the inner core to the error leaves zero and the second wing. -/
private lemma inner_core_subset_zero_union_wing {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U₂ I₂ E₁ : Finset G) (h0E₁ : (0 : G) ∈ E₁) :
    let V₃ := insert (0 : G) U₂ ∪ insert (0 : G) U₂ ∪ I₂
    let InC3 : G → G → Prop := fun u v =>
      u ∈ insert (0 : G) U₂ ∨ v ∈ insert (0 : G) U₂ ∨
        (u ∈ insert (0 : G) U₂ ∧ v ∈ insert (0 : G) U₂)
    let _ : DecidableRel InC3 := Classical.decRel InC3
    coreSumset V₃ InC3 + E₁ ⊆
      (coreSumset ({0} : Finset G) (fun _ _ => True) ∪ I₂) + cost2Ball E₁ U₂ 2 := by
  intro V₃ InC3 _ a ha
  obtain ⟨uv, huv, e, he, rfl⟩ := Finset.mem_add.mp ha
  obtain ⟨⟨u, v⟩, hpair, rfl⟩ := Finset.mem_image.mp huv
  obtain ⟨huvV, hinc⟩ := Finset.mem_filter.mp hpair
  obtain ⟨huV, hvV⟩ := Finset.mem_product.mp huvV
  have h0core : (0 : G) ∈ coreSumset ({0} : Finset G) (fun _ _ => True) :=
    zero_mem_coreSumset (corePairProp_fullSquare (Finset.mem_singleton_self 0))
  have hmem_ball1 : ∀ x ∈ insert (0 : G) U₂, x ∈ signedBall 1 U₂ :=
    fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · exact zero_mem_signedBall 1 U₂
    · exact mem_signedBall_one hxU
  have he2 : e ∈ (2 : ℕ) • E₁ :=
    nsmul_subset_nsmul_of_zero h0E₁ (by decide : 1 ≤ 2)
      (by simpa [one_nsmul] using he)
  have hhandle : ∀ x ∈ insert (0 : G) U₂, ∀ y ∈ V₃,
      x + y + e ∈ (coreSumset ({0} : Finset G) (fun _ _ =>
        True) ∪ I₂) + cost2Ball E₁ U₂ 2 := by
    intro x hxU y hyV
    have hxB : x ∈ signedBall 1 U₂ := hmem_ball1 x hxU
    simp only [V₃, Finset.mem_union] at hyV
    rcases hyV with (hyU | hyU) | hyI2
    · have hxyB : x + y ∈ signedBall 2 U₂ :=
        signedBall_add_mem hxB (hmem_ball1 y hyU)
      exact Finset.mem_add.mpr ⟨0, Finset.mem_union_left _ h0core, x + y + e,
        Finset.mem_add.mpr ⟨e, he2, x + y, hxyB, by abel⟩, by abel⟩
    · have hxyB : x + y ∈ signedBall 2 U₂ :=
        signedBall_add_mem hxB (hmem_ball1 y hyU)
      exact Finset.mem_add.mpr ⟨0, Finset.mem_union_left _ h0core, x + y + e,
        Finset.mem_add.mpr ⟨e, he2, x + y, hxyB, by abel⟩, by abel⟩
    · have hxB2 : x ∈ signedBall 2 U₂ := by
        simpa using signedBall_add_mem hxB (zero_mem_signedBall 1 U₂)
      exact Finset.mem_add.mpr ⟨y, Finset.mem_union_right _ hyI2, x + e,
        Finset.mem_add.mpr ⟨e, he2, x, hxB2, by abel⟩, by abel⟩
  rcases hinc with hu | hv | ⟨hu, _⟩
  · exact hhandle u hu v hvV
  · rw [add_comm u v]; exact hhandle v hv u huV
  · exact hhandle u hu v hvV

/-- Charging both cores leaves only zero and the two wings. -/
private lemma split_core_subset_zero_union_wings {G : Type*} [AddCommGroup G] [DecidableEq G]
    (W₁ U₂ I₁ I₂ E₀ : Finset G) (h0E₀ : (0 : G) ∈ E₀) :
    let V_sp := W₁ ∪ U₂ ∪ I₁ ∪ I₂
    let InC4 : G → G → Prop := fun u v => IsSplitCorePair W₁ U₂ I₂ u v
    let _ : DecidableRel InC4 := Classical.decRel InC4
    coreSumset V_sp InC4 + E₀ ⊆
      (coreSumset ({0} : Finset G) (fun _ _ => True) ∪ (I₁ ∪ I₂)) +
        cost2Ball E₀ (W₁ ∪ U₂) 2 := by
  intro V_sp InC4 _ a ha
  obtain ⟨uv, huv, e, he, rfl⟩ := Finset.mem_add.mp ha
  obtain ⟨⟨u, v⟩, hpair, rfl⟩ := Finset.mem_image.mp huv
  obtain ⟨huvV, hinc⟩ := Finset.mem_filter.mp hpair
  obtain ⟨huV, hvV⟩ := Finset.mem_product.mp huvV
  have h0core : (0 : G) ∈ coreSumset ({0} : Finset G) (fun _ _ => True) :=
    zero_mem_coreSumset (corePairProp_fullSquare (Finset.mem_singleton_self 0))
  have he2 : e ∈ (2 : ℕ) • E₀ :=
    nsmul_subset_nsmul_of_zero h0E₀ (by decide : 1 ≤ 2)
      (by simpa [one_nsmul] using he)
  have hhandle : ∀ x ∈ W₁ ∪ U₂, ∀ y ∈ V_sp,
      x + y + e ∈ (coreSumset ({0} : Finset G) (fun _ _ => True) ∪ (I₁ ∪ I₂)) +
        cost2Ball E₀ (W₁ ∪ U₂) 2 := by
    intro x hxWU y hyV
    have hxB : x ∈ signedBall 1 (W₁ ∪ U₂) := mem_signedBall_one hxWU
    simp only [V_sp, Finset.mem_union] at hyV
    rcases hyV with ((hyW | hyU) | hyI1) | hyI2
    · have hyB : y ∈ signedBall 1 (W₁ ∪ U₂) :=
        mem_signedBall_one (Finset.mem_union_left _ hyW)
      exact Finset.mem_add.mpr ⟨0, Finset.mem_union_left _ h0core, x + y + e,
        Finset.mem_add.mpr ⟨e, he2, x + y,
          signedBall_add_mem hxB hyB, by abel⟩, by abel⟩
    · have hyB : y ∈ signedBall 1 (W₁ ∪ U₂) :=
        mem_signedBall_one (Finset.mem_union_right _ hyU)
      exact Finset.mem_add.mpr ⟨0, Finset.mem_union_left _ h0core, x + y + e,
        Finset.mem_add.mpr ⟨e, he2, x + y,
          signedBall_add_mem hxB hyB, by abel⟩, by abel⟩
    · have hxB2 : x ∈ signedBall 2 (W₁ ∪ U₂) := by
        simpa using signedBall_add_mem hxB (zero_mem_signedBall 1 (W₁ ∪ U₂))
      exact Finset.mem_add.mpr ⟨y, Finset.mem_union_right _ (Finset.mem_union_left _ hyI1), x + e,
        Finset.mem_add.mpr ⟨e, he2, x, hxB2, by abel⟩, by abel⟩
    · have hxB2 : x ∈ signedBall 2 (W₁ ∪ U₂) := by
        simpa using signedBall_add_mem hxB (zero_mem_signedBall 1 (W₁ ∪ U₂))
      exact Finset.mem_add.mpr ⟨y,
        Finset.mem_union_right _ (Finset.mem_union_right _ hyI2), x + e,
        Finset.mem_add.mpr ⟨e, he2, x, hxB2, by abel⟩, by abel⟩
  rcases hinc with huW | hvW | ⟨huU | hvU, _, _⟩
  · exact hhandle u (Finset.mem_union_left _ huW) v hvV
  · rw [add_comm u v]; exact hhandle v (Finset.mem_union_left _ hvW) u huV
  · exact hhandle u (Finset.mem_union_right _ huU) v hvV
  · rw [add_comm u v]; exact hhandle v (Finset.mem_union_right _ hvU) u huV

/-- The four-part cover with the stated size and separation bounds rules out `d₂ < 10 ^ (-7) *
s`. -/
theorem small_two_core_impossible
    {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A W₁ U₂ I₁ I₂ F_fin : Finset G} {r_fin d₁ d₂ Δ₂ : ℕ}
    (hAne : A.Nonempty) (hU : Uniform A 3 2)
    (hA_T2 : (A.card : ℝ) ≤ (Real.log ((Nat.card G).minFac : ℝ) / Real.log 5) ^ 2)
    (hs_exp : Real.exp ((10 : ℝ) ^ (25 : ℕ)) ≤ Real.sqrt (A.card : ℝ))
    (hd₁₂ : d₁ ≤ d₂) (hW₁_c : W₁.card ≤ d₁ + 1) (hU₂_c : U₂.card ≤ d₂)
    (hΔ₂_hi : (Δ₂ : ℝ) ≤ (Real.sqrt (A.card : ℝ)) ^ ((17 : ℝ) / 1000))
    (hI₁_deg : I₁.card * (d₁ - Δ₂) ≤ 2 * A.card)
    (hI₂_deg : I₂.card * (d₂ - Δ₂) ≤ 2 * A.card)
    (hI₁_rpow : (I₁.card : ℝ) ≤ (Real.sqrt (A.card : ℝ)) ^ ((101 : ℝ) / 100))
    (hI₂_rpow : (I₂.card : ℝ) ≤ (Real.sqrt (A.card : ℝ)) ^ ((101 : ℝ) / 100))
    (hF_13 : (F_fin.card : ℝ) ≤
      Real.sqrt (A.card : ℝ) * Real.exp (-13 * (Real.log (Real.sqrt (A.card :
        ℝ))) ^ ((3 : ℝ) / 5)))
    (hr_36 : Real.log (2 + (r_fin : ℝ)) ≤
      Real.exp (3.6 * (Real.log (Real.sqrt (A.card : ℝ))) ^ ((3 : ℝ) / 5)))
    (hcov : let _ : DecidableRel (IsSplitCorePair W₁ U₂ I₂) := Classical.decRel _
      A ⊆ coreSumset (W₁ ∪ U₂ ∪ I₁ ∪ I₂) (IsSplitCorePair W₁ U₂ I₂) +
        signedBall r_fin F_fin)
    (hd₂_small : (d₂ : ℝ) < (10 : ℝ) ^ (-7 : ℤ) * Real.sqrt (A.card : ℝ)) : False := by
  set s : ℝ := Real.sqrt (A.card : ℝ)
  have eb := largeScaleBounds_of_exp_le hs_exp
  have hs0 : 0 < s := eb.hs_pos
  have hs1 : 1 < s := eb.hs_gt1
  have hs_sq : s ^ (2 : ℕ) = (A.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hrpow_mono : ∀ {a b : ℝ}, a ≤ b → s ^ a ≤ s ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le hs1.le h
  have hconst_le : ∀ {K : ℝ}, K ≤ (10 : ℝ) ^ (50 : ℕ) →
    K ≤ s ^ ((1 : ℝ) / 1000000) := fun h =>
    h.trans eb.hconst_le_rpow
  have h1_le_rpow : ∀ {a : ℝ}, 0 ≤ a → (1 : ℝ) ≤ s ^ a :=
    fun h => Real.one_le_rpow hs1.le h
  have hlogP_ge : (1.6 : ℝ) * s < Real.log ((Nat.card G).minFac : ℝ) := by
    have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hlogP_nn : 0 ≤ Real.log ((Nat.card G).minFac : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.minFac_pos (Nat.card G))
    have hs_le_T : s ≤ Real.log ((Nat.card G).minFac : ℝ) / Real.log 5 := by
      dsimp only [s]; rw [Real.sqrt_le_left (by positivity)]; exact hA_T2
    nlinarith only [(le_div_iff₀ hlog5_pos).mp hs_le_T, log5_gt_16', hs0]
  set E₀ : Finset G := signedBall r_fin F_fin
  have h0E₀ : (0 : G) ∈ E₀ := zero_mem_radius_ball r_fin F_fin
  have hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀ := fun _ hx => neg_mem_radius_ball hx
  let k : ℕ := Nat.ceil s
  have hk_lo : s ≤ (k : ℝ) := Nat.le_ceil s
  have hk1 : 1 ≤ k := by exact_mod_cast (lt_of_lt_of_le hs1 hk_lo).le
  have hcp0 : CorePairProp ({0} : Finset G) (fun _ _ => True) :=
    corePairProp_fullSquare (Finset.mem_singleton_self 0)
  have hcore0_eq : coreSumset ({0} : Finset G) (fun _ _ => True) = {0} := by
    ext x; simp [coreSumset]
  -- `d₂ ≤ s ^ 0.99`. Absorb `I₁ ∪ I₂` in one single call to
  -- `absorb_wing_small`.
  by_cases hd₂_sm : (d₂ : ℝ) ≤ s ^ ((99 : ℝ) / 100)
  · have hcov0 : A ⊆ (coreSumset ({0} : Finset G) (fun _ _ => True) ∪ (I₁ ∪ I₂)) +
        cost2Ball E₀ (W₁ ∪ U₂) 2 := by
      refine hcov.trans ?_
      convert split_core_subset_zero_union_wings W₁ U₂ I₁ I₂ E₀ h0E₀
    have hP₀ : ((W₁ ∪ U₂).card : ℝ) ≤ s * Real.exp (-((Real.log s) ^ ((1 :
      ℝ) / 4)) / 2) + 1 := by
      have hnat : (W₁ ∪ U₂).card ≤ d₁ + 1 + d₂ := by
        have := Finset.card_union_le W₁ U₂; omega
      have hcast : ((W₁ ∪ U₂).card : ℝ) ≤ 2 * (d₂ : ℝ) + 1 := by
        have hd12R : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₁₂
        have hcardW₁_le : ((W₁ ∪ U₂).card : ℝ) ≤ (d₁ : ℝ) + 1 +
          (d₂ : ℝ) := by exact_mod_cast hnat
        linarith only [hcardW₁_le, hd12R]
      have hconst_le' : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      have hprod : 2 * s ^ ((99 : ℝ) / 100) ≤ s ^ ((9995 : ℝ) / 10000) := by
        calc 2 * s ^ ((99 : ℝ) / 100) ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((99 : ℝ) / 100) :=
              mul_le_mul_of_nonneg_right hconst_le' (by positivity)
          _ = s ^ ((1 : ℝ) / 1000000 + (99 : ℝ) / 100) := (Real.rpow_add hs0 _ _).symm
          _ ≤ s ^ ((9995 : ℝ) / 10000) := hrpow_mono (by norm_num)
      linarith only [hcast, hd₂_sm, hprod, (u0_bounds eb).2.2.2]
    have hVS_le : (({0} ∪ (I₁ ∪ I₂)).card : ℝ) ≤ s ^ ((102 : ℝ) / 100) := by
      have hnat : ({0} ∪ (I₁ ∪ I₂)).card ≤ 1 + I₁.card + I₂.card := by
        have hcard' := Finset.card_union_le ({0} : Finset G) (I₁ ∪ I₂)
        rw [Finset.card_singleton] at hcard'
        have hcard'' := Finset.card_union_le I₁ I₂; omega
      have hcast : (({0} ∪ (I₁ ∪ I₂)).card : ℝ) ≤ 1 + (I₁.card :
        ℝ) + (I₂.card : ℝ) := by
        exact_mod_cast hnat
      have hconst_le'' : (3 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      calc (({0} ∪ (I₁ ∪ I₂)).card : ℝ) ≤ 3 * s ^ ((101 : ℝ) / 100) := by
            linarith only [hcast, hI₁_rpow, hI₂_rpow,
              h1_le_rpow (by norm_num : (0 : ℝ) ≤ (101 : ℝ) / 100)]
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((101 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right hconst_le'' (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (101 : ℝ) / 100) := (Real.rpow_add hs0 _ _).symm
        _ ≤ s ^ ((102 : ℝ) / 100) := hrpow_mono (by norm_num)
    obtain ⟨P_out, r_out, _, hPout_c, hrout_c, hcov_out⟩ :=
      absorb_wing_small eb hlogP_ge hcp0 hU hF_13 hr_36 hP₀ hVS_le hcov0
    rw [hcore0_eq] at hcov_out
    have hPout_sub : (P_out.card : ℝ) ≤ 2 * s * Real.exp (-((Real.log s) ^ ((1 :
      ℝ) / 4)) / 2) := by
      have hconst_le' : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      have h1_999 : 1 + s ^ ((999 : ℝ) / 1000) ≤ s ^ ((9995 : ℝ) / 10000) := by
        calc 1 + s ^ ((999 : ℝ) / 1000) ≤ 2 * s ^ ((999 : ℝ) / 1000) := by
              linarith only [h1_le_rpow (by norm_num : (0 : ℝ) ≤ (999 : ℝ) / 1000)]
          _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((999 : ℝ) / 1000) :=
              mul_le_mul_of_nonneg_right hconst_le' (by positivity)
          _ = s ^ ((1 : ℝ) / 1000000 + (999 : ℝ) / 1000) := (Real.rpow_add hs0 _ _).symm
          _ ≤ s ^ ((9995 : ℝ) / 10000) := hrpow_mono (by norm_num)
      linarith only [hPout_c, hP₀, h1_999, (u0_bounds eb).2.2.2]
    have hrout_200 : (r_out : ℝ) ≤ s ^ (200 : ℝ) := hrout_c.trans (hrpow_mono (by norm_num))
    have hlog_m : ∀ m : ℕ, m ≤ 3 →
        Real.log (((m * k) • cost2Ball E₀ P_out r_out).card : ℝ) ≤ 0.02 * s := by
      intro m hm3
      have hsplit := log_card_nsmul_cost2Ball_le (P := P_out) h0E₀ (m * k) r_out
      rw [signedBall_nsmul] at hsplit
      have ht0 := log_card_pool0_le eb hm3 hF_13 hr_36 hrout_200
      have ht1 := log_card_subexp_pool_le eb hm3 hPout_sub hrout_200
      dsimp only [k] at hsplit ⊢
      linarith only [hsplit, ht0, ht1]
    exact no_closed_box_of_ball (cost2Ball E₀ P_out r_out) k hk1
      (zero_mem_cost2Ball h0E₀ P_out r_out)
      (by have hcardW₁_le := hlog_m 1 (by decide); rw [one_mul] at hcardW₁_le
          nlinarith only [hcardW₁_le, hk_lo, log_three_halves_gt', hs0])
      (by have hconst_le'' := hlog_m 3 le_rfl; linarith only [hconst_le'', hlogP_ge, hs0])
      (fun _ => A) (fun _ => 0) (fun _ => hAne) (fun _ => hcov_out)
      (closedBox_const_of_uniform hU)
  -- `s ^ 0.99 < d₂ < 10 ^ (-7) * s`.
  push Not at hd₂_sm
  set x₂ : ℝ := (d₂ : ℝ) / s
  have hx₂_lo : s ^ (-(1 : ℝ) / 100) < x₂ := by
    dsimp only [x₂]; rw [lt_div_iff₀ hs0]
    have heq : s ^ (-(1 : ℝ) / 100) * s = s ^ ((99 : ℝ) / 100) := by
      calc s ^ (-(1 : ℝ) / 100) * s = s ^ (-(1 : ℝ) / 100) * s ^ (1 :
        ℝ) := by rw [Real.rpow_one]
        _ = s ^ (-(1 : ℝ) / 100 + 1) := (Real.rpow_add hs0 _ _).symm
        _ = s ^ ((99 : ℝ) / 100) := by norm_num
    rwa [heq]
  have hx₂_hi : x₂ ≤ (10 : ℝ) ^ (-7 : ℤ) := by
    dsimp only [x₂]; rw [div_le_iff₀ hs0]; exact hd₂_small.le
  have hx₂_pos : 0 < x₂ := lt_trans (by positivity) hx₂_lo
  have hwing_card : ∀ (I : Finset G) (d_w : ℕ), s ^ ((99 : ℝ) / 100) < (d_w : ℝ) →
      I.card * (d_w - Δ₂) ≤ 2 * A.card → (I.card : ℝ) ≤ (4 / ((d_w : ℝ) / s)) * s := by
    intro I d_w hdw_gt hdeg
    have hΔ_half : (Δ₂ : ℝ) ≤ (d_w : ℝ) / 2 := by
      have hconst_le' : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      have hprod : 2 * (Δ₂ : ℝ) ≤ s ^ ((99 : ℝ) / 100) := by
        calc 2 * (Δ₂ : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((17 : ℝ) / 1000) :=
              mul_le_mul hconst_le' hΔ₂_hi (Nat.cast_nonneg _) (by positivity)
          _ = s ^ ((1 : ℝ) / 1000000 + (17 : ℝ) / 1000) := (Real.rpow_add hs0 _ _).symm
          _ ≤ s ^ ((99 : ℝ) / 100) := hrpow_mono (by norm_num)
      linarith only [hprod, hdw_gt]
    have hdw_pos : (0 : ℝ) < (d_w : ℝ) := lt_trans (by positivity) hdw_gt
    have hΔ_le_dw : Δ₂ ≤ d_w := by
      exact_mod_cast (by linarith only [hΔ_half, hdw_pos] : (Δ₂ : ℝ) ≤ d_w)
    have hsub_ge : (d_w : ℝ) / 2 ≤ ((d_w - Δ₂ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hΔ_le_dw]; linarith only [hΔ_half]
    have hcast : (I.card : ℝ) * ((d_w - Δ₂ : ℕ) : ℝ) ≤ 2 * s ^ (2 : ℕ) := by
      rw [hs_sq]; exact_mod_cast hdeg
    have hmul : (I.card : ℝ) * ((d_w : ℝ) / 2) ≤ 2 * s ^ (2 : ℕ) :=
      (mul_le_mul_of_nonneg_left hsub_ge (Nat.cast_nonneg _)).trans hcast
    have heq : (4 / ((d_w : ℝ) / s)) * s = 4 * s ^ (2 : ℕ) / (d_w : ℝ) := by
      field_simp [hdw_pos.ne', hs0.ne']
    rw [heq, le_div_iff₀ hdw_pos]; linarith only [hmul]
  have hI₂_card : (I₂.card : ℝ) ≤ (4 / x₂) * s := hwing_card I₂ d₂ hd₂_sm hI₂_deg
  have hr2_le_s2' : ∀ {x : ℝ}, s ^ (-(1 : ℝ) / 100) < x →
      Real.exp 80 * (4 / x) ^ (112 : ℕ) ≤ s ^ (2 : ℝ) := by
    intro x hxl
    have hx0 : 0 < x := lt_trans (by positivity) hxl
    have hinv : 1 / x < s ^ ((1 : ℝ) / 100) := by
      rw [div_lt_iff₀ hx0]
      have hm := mul_lt_mul_of_pos_left hxl (by positivity : 0 < s ^ ((1 : ℝ) / 100))
      rwa [← Real.rpow_add hs0, show (1 : ℝ) / 100 + -(1 : ℝ) / 100 = 0 by ring,
        Real.rpow_zero] at hm
    have h4x : 4 / x ≤ 4 * s ^ ((1 : ℝ) / 100) := by
      rw [show 4 / x = 4 * (1 / x) by ring]; linarith only [hinv]
    have he80 : Real.exp 80 ≤ (3 : ℝ) ^ (80 : ℕ) := by
      have hexp_le : Real.exp 1 ≤ 3 := by
        have := Real.exp_bound' (x := 1) (n := 4) (by norm_num) (by norm_num) (by decide)
        simp [Finset.sum_range_succ, Nat.factorial] at this; norm_num at this; linarith only [this]
      rw [show (80 : ℝ) = ((80 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp_le 80
    have hK : Real.exp 80 * (4 : ℝ) ^ (112 : ℕ) ≤ s ^ ((3 : ℝ) / 1000000) := by
      have hpow_le : ((10 : ℝ) ^ (50 : ℕ)) ^ (3 : ℕ) ≤ (s ^ ((1 :
        ℝ) / 1000000)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by positivity) eb.hconst_le_rpow 3
      rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le,
        show ((1 : ℝ) / 1000000) * (3 : ℕ) = (3 : ℝ) / 1000000 by norm_num] at hpow_le
      have hnum : (3 : ℝ) ^ (80 : ℕ) * (4 : ℝ) ^ (112 : ℕ) ≤
        ((10 : ℝ) ^ (50 : ℕ)) ^ (3 : ℕ) := by
        norm_num
      exact (mul_le_mul_of_nonneg_right he80 (by positivity)).trans (hnum.trans hpow_le)
    calc Real.exp 80 * (4 / x) ^ (112 : ℕ)
        ≤ Real.exp 80 * (4 * s ^ ((1 : ℝ) / 100)) ^ (112 : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4x 112) (Real.exp_pos _).le
      _ = (Real.exp 80 * (4 : ℝ) ^ (112 : ℕ)) * (s ^ ((1 : ℝ) / 100)) ^ (112 : ℕ) := by
          rw [mul_pow]; ring
      _ ≤ s ^ ((3 : ℝ) / 1000000) * s ^ ((112 : ℝ) / 100) := by
          rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le]
          exact mul_le_mul hK (by norm_num) (by positivity) (by positivity)
      _ = s ^ ((3 : ℝ) / 1000000 + (112 : ℝ) / 100) := (Real.rpow_add hs0 _ _).symm
      _ ≤ s ^ (2 : ℝ) := hrpow_mono (by norm_num)
  let V₃ := insert (0 : G) U₂ ∪ insert (0 : G) U₂ ∪ I₂
  let InC3 : G → G → Prop := fun u v =>
    u ∈ insert (0 : G) U₂ ∨ v ∈ insert (0 : G) U₂ ∨
      (u ∈ insert (0 : G) U₂ ∧ v ∈ insert (0 : G) U₂)
  have hcp3 : CorePairProp V₃ InC3 :=
    corePairProp_three_parts (insert 0 U₂) (insert 0 U₂) I₂ (Finset.mem_insert_self 0 U₂)
  have hfirstCover : A ⊆ (coreSumset V₃ InC3 ∪ I₁) + cost2Ball E₀ W₁ 2 := by
    refine hcov.trans ?_
    convert split_core_subset_inner_core_union_wing W₁ U₂ I₁ I₂ E₀ h0E₀
  -- Construct `E₁ := cost2Ball E₀ P₁ r₁` covering `A ⊆ coreSumset V₃ InC3 + E₁`
  -- with volume bound `≤ 0.04 * s` for all `r' ≤ exp 80 * (4 / x₂) ^ 112`.
  have hcover : ∃ (P₁ : Finset G) (r₁ : ℕ),
      A ⊆ coreSumset V₃ InC3 + cost2Ball E₀ P₁ r₁ ∧
      (∀ (m r' : ℕ), m ≤ 3 → (r' : ℝ) ≤ Real.exp 80 * (4 / x₂) ^ (112 : ℕ) →
        Real.log (((m * k * r') • cost2Ball E₀ P₁ r₁).card : ℝ) ≤ 0.04 * s) := by
    by_cases hd₁_sm : (d₁ : ℝ) ≤ s ^ ((99 : ℝ) / 100)
    · have hP₀ : (W₁.card : ℝ) ≤ s * Real.exp (-((Real.log s) ^ ((1 :
        ℝ) / 4)) / 2) + 1 := by
        have hcardW₁_le : (W₁.card : ℝ) ≤ (d₁ : ℝ) + 1 := by exact_mod_cast hW₁_c
        linarith only [hcardW₁_le, hd₁_sm, hrpow_mono (by norm_num : (99 : ℝ) /
          100 ≤ (9995 : ℝ) / 10000),
          (u0_bounds eb).2.2.2]
      have hVS_le : ((V₃ ∪ I₁).card : ℝ) ≤ s ^ ((102 : ℝ) / 100) := by
        have hsub : V₃ ∪ I₁ ⊆ insert 0 U₂ ∪ I₂ ∪ I₁ := by
          intro x hx; simp only [V₃, Finset.mem_union] at hx ⊢; tauto
        have hnat : (V₃ ∪ I₁).card ≤ 1 + U₂.card + I₂.card + I₁.card := by
          have hcard' := Finset.card_le_card hsub
          have hcard'' := Finset.card_union_le (insert 0 U₂ ∪ I₂) I₁
          have hcardBound := Finset.card_union_le (insert 0 U₂) I₂
          have hcard := Finset.card_insert_le (0 : G) U₂; omega
        have hcast : ((V₃ ∪ I₁).card : ℝ) ≤ 1 + (U₂.card :
          ℝ) + (I₂.card : ℝ) + (I₁.card : ℝ) := by
          exact_mod_cast hnat
        have hU_le : (U₂.card : ℝ) ≤ s ^ ((101 : ℝ) / 100) := by
          have hcardU₂_le : (U₂.card : ℝ) ≤ s := by
            have hcardU₂_le' : (U₂.card : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hU₂_c
            have : (10 : ℝ) ^ (-7 : ℤ) ≤ 1 := by norm_num
            nlinarith only [hcardU₂_le', hd₂_small, this, hs0]
          exact hcardU₂_le.trans ((Real.rpow_one s).symm.trans_le (hrpow_mono (by norm_num)))
        have hconst_leBound : (4 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
        calc ((V₃ ∪ I₁).card : ℝ) ≤ 4 * s ^ ((101 : ℝ) / 100) := by
              linarith only [hcast, hU_le, hI₂_rpow, hI₁_rpow,
                h1_le_rpow (by norm_num : (0 : ℝ) ≤ (101 : ℝ) / 100)]
          _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((101 : ℝ) / 100) :=
              mul_le_mul_of_nonneg_right hconst_leBound (by positivity)
          _ = s ^ ((1 : ℝ) / 1000000 + (101 : ℝ) / 100) := (Real.rpow_add hs0 _ _).symm
          _ ≤ s ^ ((102 : ℝ) / 100) := hrpow_mono (by norm_num)
      obtain ⟨P₁, r₁, _, hP₁_c, hr₁_c, hcov1⟩ :=
        absorb_wing_small eb hlogP_ge hcp3 hU hF_13 hr_36 hP₀ hVS_le hfirstCover
      have hP₁_sub : (P₁.card : ℝ) ≤ 2 * s * Real.exp (-((Real.log s) ^ ((1 :
        ℝ) / 4)) / 2) := by
        have hconst_le' : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
        have h1_999 : 1 + s ^ ((999 : ℝ) / 1000) ≤ s ^ ((9995 : ℝ) / 10000) := by
          calc 1 + s ^ ((999 : ℝ) / 1000) ≤ 2 * s ^ ((999 : ℝ) / 1000) := by
                linarith only [h1_le_rpow (by norm_num : (0 : ℝ) ≤ (999 : ℝ) / 1000)]
            _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((999 : ℝ) / 1000) :=
                mul_le_mul_of_nonneg_right hconst_le' (by positivity)
            _ = s ^ ((1 : ℝ) / 1000000 + (999 : ℝ) / 1000) := (Real.rpow_add hs0 _ _).symm
            _ ≤ s ^ ((9995 : ℝ) / 10000) := hrpow_mono (by norm_num)
        linarith only [hP₁_c, hP₀, h1_999, (u0_bounds eb).2.2.2]
      refine ⟨P₁, r₁, hcov1, fun m r' hm3 hr' => ?_⟩
      have hrr1 : ((r' * r₁ : ℕ) : ℝ) ≤ s ^ (200 : ℝ) := by
        push_cast
        calc (r' : ℝ) * (r₁ : ℝ) ≤ s ^ (2 : ℝ) * s ^ (181 : ℝ) :=
              mul_le_mul (hr'.trans (hr2_le_s2' hx₂_lo)) hr₁_c
                (Nat.cast_nonneg _) (by positivity)
          _ = s ^ ((2 : ℝ) + 181) := (Real.rpow_add hs0 _ _).symm
          _ ≤ s ^ (200 : ℝ) := hrpow_mono (by norm_num)
      have hsplit := log_card_nsmul_cost2Ball_le (P := P₁) h0E₀ (m * k * r') r₁
      rw [signedBall_nsmul] at hsplit
      have hassoc : m * k * r' * r₁ = m * k * (r' * r₁) := by ring
      rw [hassoc] at hsplit
      have ht0 := log_card_pool0_le eb hm3 hF_13 hr_36 hrr1
      have ht1 := log_card_subexp_pool_le eb hm3 hP₁_sub hrr1
      dsimp only [k] at hsplit ⊢
      linarith only [hsplit, ht0, ht1, hs0]
    · -- `s ^ 0.99 < d₁ ≤ d₂ < 10 ^ (-7) * s`.
      push Not at hd₁_sm
      set x₁ : ℝ := (d₁ : ℝ) / s
      have hx₁_lo : s ^ (-(1 : ℝ) / 100) < x₁ := by
        dsimp only [x₁]; rw [lt_div_iff₀ hs0]
        have heq : s ^ (-(1 : ℝ) / 100) * s = s ^ ((99 : ℝ) / 100) := by
          calc s ^ (-(1 : ℝ) / 100) * s = s ^ (-(1 : ℝ) / 100) * s ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = s ^ (-(1 : ℝ) / 100 + 1) := (Real.rpow_add hs0 _ _).symm
            _ = s ^ ((99 : ℝ) / 100) := by norm_num
        rwa [heq]
      have hx₁_le_x₂ : x₁ ≤ x₂ :=
        div_le_div_of_nonneg_right (by exact_mod_cast hd₁₂) hs0.le
      have hx₁_hi : x₁ ≤ (10 : ℝ) ^ (-7 : ℤ) := hx₁_le_x₂.trans hx₂_hi
      have hx₁_pos : 0 < x₁ := lt_trans (by positivity) hx₁_lo
      have hI₁_card : (I₁.card : ℝ) ≤ (4 / x₁) * s :=
        hwing_card I₁ d₁ hd₁_sm hI₁_deg
      have hW₁_le : (W₁.card : ℝ) ≤ 2 * x₁ * s := by
        have hcardW₁_le : (W₁.card : ℝ) ≤ (d₁ : ℝ) + 1 := by exact_mod_cast hW₁_c
        have hd1_eq : (d₁ : ℝ) = x₁ * s := by dsimp only [x₁]; field_simp [hs0.ne']
        have h1_le_d1 : (1 : ℝ) ≤ (d₁ : ℝ) :=
          (h1_le_rpow (by norm_num : (0 : ℝ) ≤ (99 : ℝ) / 100)).trans hd₁_sm.le
        linarith only [hcardW₁_le, hd1_eq, h1_le_d1]
      have hVS_le : ((V₃ ∪ I₁).card : ℝ) ≤ (10 / x₁) * s := by
        have hsub : V₃ ∪ I₁ ⊆ insert 0 U₂ ∪ I₂ ∪ I₁ := by
          intro x hx; simp only [V₃, Finset.mem_union] at hx ⊢; tauto
        have hnat : (V₃ ∪ I₁).card ≤ 1 + U₂.card + I₂.card + I₁.card := by
          have hcard' := Finset.card_le_card hsub
          have hcard'' := Finset.card_union_le (insert 0 U₂ ∪ I₂) I₁
          have hcardBound := Finset.card_union_le (insert 0 U₂) I₂
          have hcard := Finset.card_insert_le (0 : G) U₂; omega
        have hcast : ((V₃ ∪ I₁).card : ℝ) ≤ 1 + (U₂.card :
          ℝ) + (I₂.card : ℝ) + (I₁.card : ℝ) := by
          exact_mod_cast hnat
        have h4x2_le : 4 / x₂ ≤ 4 / x₁ :=
          div_le_div_of_nonneg_left (by norm_num) hx₁_pos hx₁_le_x₂
        have hU_le : 1 + (U₂.card : ℝ) ≤ (2 / x₁) * s := by
          have hU_s : (U₂.card : ℝ) ≤ s := by
            have hcardU₂_le : (U₂.card : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hU₂_c
            have : (10 : ℝ) ^ (-7 : ℤ) ≤ 1 := by norm_num
            nlinarith only [hcardU₂_le, hd₂_small, this, hs0]
          have h1_s : (1 : ℝ) ≤ s := hs1.le
          have hinv1 : (1 : ℝ) ≤ 1 / x₁ := by
            rw [one_le_div hx₁_pos]; exact hx₁_hi.trans (by norm_num)
          have h2s : 2 * s ≤ (2 / x₁) * s := by
            rw [show (2 / x₁) * s = 2 * (1 / x₁) * s by ring]; nlinarith only [hinv1, hs0]
          linarith only [hU_s, h1_s, h2s]
        have hI2_x1 : (I₂.card : ℝ) ≤ (4 / x₁) * s :=
          hI₂_card.trans (mul_le_mul_of_nonneg_right h4x2_le hs0.le)
        have hsum : (2 / x₁) * s + (4 / x₁) * s + (4 / x₁) * s = (10 / x₁) * s := by ring
        linarith only [hcast, hU_le, hI2_x1, hI₁_card, hsum]
      have hE₀_vol : ∀ (m r' : ℕ), m ≤ 3 →
        (r' : ℝ) ≤ Real.exp 80 * (4 / x₁) ^ (112 : ℕ) →
          Real.log (((m * k * r') • E₀).card : ℝ) ≤ 0.04 * s := by
        intro m r' hm3 hr'
        rw [signedBall_nsmul]
        have hr'_200 : (r' : ℝ) ≤ s ^ (200 : ℝ) :=
          (hr'.trans (hr2_le_s2' hx₁_lo)).trans (hrpow_mono (by norm_num))
        have hlog := log_card_pool0_le eb hm3 hF_13 hr_36 hr'_200
        linarith only [hlog, hs0]
      obtain ⟨P₁, r₁, _, hP₁_c, hr₁_c, hcov1⟩ :=
        absorb_wing_large eb hlogP_ge hx₁_lo hx₁_hi hcp3 hU h0E₀
          hsymE₀ hE₀_vol hW₁_le hI₁_card
          hVS_le hfirstCover
      refine ⟨P₁, r₁, hcov1, fun m r' hm3 hr' => ?_⟩
      have hr'_x1 : (r' : ℝ) ≤ Real.exp 80 * (4 / x₁) ^ (112 : ℕ) :=
        hr'.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_left (by norm_num) hx₁_pos hx₁_le_x₂) 112)
              (Real.exp_pos _).le)
      have hrr1_exp : ((r' * r₁ : ℕ) : ℝ) ≤ Real.exp 160 * (4 / x₁) ^ (224 : ℕ) := by
        push_cast
        calc (r' : ℝ) * (r₁ : ℝ)
            ≤ (Real.exp 80 * (4 / x₁) ^ (112 : ℕ)) * (Real.exp 80 *
              (4 / x₁) ^ (112 : ℕ)) :=
              mul_le_mul hr'_x1 hr₁_c (Nat.cast_nonneg _) (by positivity)
          _ = (Real.exp 80 * Real.exp 80) * ((4 / x₁) ^ (112 : ℕ) *
            (4 / x₁) ^ (112 : ℕ)) := by ring
          _ = Real.exp 160 * (4 / x₁) ^ (224 : ℕ) := by
              rw [← Real.exp_add, ← pow_add]; norm_num
      have hrr1_200 : ((r' * r₁ : ℕ) : ℝ) ≤ s ^ (200 : ℝ) := by
        push_cast
        calc (r' : ℝ) * (r₁ : ℝ) ≤ s ^ (2 : ℝ) * s ^ (2 : ℝ) :=
              mul_le_mul (hr'_x1.trans (hr2_le_s2' hx₁_lo)) (hr₁_c.trans (hr2_le_s2' hx₁_lo))
                (Nat.cast_nonneg _) (by positivity)
          _ = s ^ ((2 : ℝ) + 2) := (Real.rpow_add hs0 _ _).symm
          _ ≤ s ^ (200 : ℝ) := hrpow_mono (by norm_num)
      have hsplit := log_card_nsmul_cost2Ball_le (P := P₁) h0E₀ (m * k * r') r₁
      rw [signedBall_nsmul] at hsplit
      have hassoc : m * k * r' * r₁ = m * k * (r' * r₁) := by ring
      rw [hassoc] at hsplit
      have ht0 := log_card_pool0_le eb hm3 hF_13 hr_36 hrr1_200
      have ht1 := log_card_small_linear_pool_le eb hm3 hx₁_pos hx₁_hi
        (by norm_num) (by norm_num)
        (by decide) hP₁_c hrr1_exp
      dsimp only [k] at hsplit ⊢
      linarith only [hsplit, ht0, ht1, hs0]
  -- Absorb `I₂` with `x₂`, `V := {0}`, `P₀ := U₂`, `E_base := E₁`, reaching
  -- contradiction.
  obtain ⟨P₁, r₁, hcov1, hE₁_vol⟩ := hcover
  set E₁ : Finset G := cost2Ball E₀ P₁ r₁
  have h0E₁ : (0 : G) ∈ E₁ := zero_mem_cost2Ball h0E₀ P₁ r₁
  have hsymE₁ : ∀ z ∈ E₁, -z ∈ E₁ := fun z hz => Cost2.neg hsymE₀ hz
  have hnextCover : A ⊆ (coreSumset ({0} : Finset G) (fun _ _ => True) ∪ I₂) +
      cost2Ball E₁ U₂ 2 := by
    refine hcov1.trans ?_
    convert inner_core_subset_zero_union_wing U₂ I₂ E₁ h0E₁
  have hU₂_le : (U₂.card : ℝ) ≤ 2 * x₂ * s := by
    have hcardU₂_le : (U₂.card : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hU₂_c
    have hd2_eq : (d₂ : ℝ) = x₂ * s := by dsimp only [x₂]; field_simp [hs0.ne']
    linarith only [hcardU₂_le, hd2_eq, mul_pos hx₂_pos hs0]
  have hVS2_le : (({0} ∪ I₂).card : ℝ) ≤ (10 / x₂) * s := by
    have hnat : ({0} ∪ I₂).card ≤ 1 + I₂.card := by
      have hcard' := Finset.card_union_le ({0} : Finset G) I₂
      rwa [Finset.card_singleton] at hcard'
    have hcast : (({0} ∪ I₂).card : ℝ) ≤ 1 + (I₂.card : ℝ) := by exact_mod_cast hnat
    have h1_le : (1 : ℝ) ≤ (6 / x₂) * s := by
      have hinv : (1 : ℝ) ≤ 1 /
        x₂ := by rw [one_le_div hx₂_pos]; exact hx₂_hi.trans (by norm_num)
      have : (6 / x₂) * s = 6 * (1 / x₂) * s := by ring
      rw [this]; nlinarith only [hinv, hs1]
    have hsum : (6 / x₂) * s + (4 / x₂) * s = (10 / x₂) * s := by ring
    linarith only [hcast, hI₂_card, h1_le, hsum]
  obtain ⟨P₂, r₂, _, hP₂_c, hr₂_c, hcov2⟩ :=
    absorb_wing_large eb hlogP_ge hx₂_lo hx₂_hi hcp0 hU h0E₁ hsymE₁
      hE₁_vol hU₂_le hI₂_card
      hVS2_le hnextCover
  rw [hcore0_eq] at hcov2
  have hlog_m : ∀ m : ℕ, m ≤ 3 →
      Real.log (((m * k) • cost2Ball E₁ P₂ r₂).card : ℝ) ≤ 0.06 * s := by
    intro m hm3
    have hsplit := log_card_nsmul_cost2Ball_le (P := P₂) h0E₁ (m * k) r₂
    have htE := hE₁_vol m r₂ hm3 hr₂_c
    have htP := log_card_small_linear_pool_le eb hm3 hx₂_pos hx₂_hi (by norm_num) (by norm_num)
      (by decide) hP₂_c hr₂_c
    dsimp only [k] at hsplit htE ⊢
    linarith only [hsplit, htE, htP]
  exact no_closed_box_of_ball (cost2Ball E₁ P₂ r₂) k hk1 (zero_mem_cost2Ball h0E₁ P₂ r₂)
    (by have hcardW₁_le := hlog_m 1 (by decide); rw [one_mul] at hcardW₁_le
        nlinarith only [hcardW₁_le, hk_lo, log_three_halves_gt', hs0])
    (by have hconst_le'' := hlog_m 3 le_rfl; linarith only [hconst_le'', hlogP_ge, hs0])
    (fun _ => A) (fun _ => 0) (fun _ => hAne) (fun _ => hcov2)
    (closedBox_const_of_uniform hU)

end TripleSums
