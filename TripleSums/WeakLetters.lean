/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Peeling

/-!
We iterate absorption of the weak letters while controlling the cost of the enlarged error set.
(Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section

/-! ### Two-pool ball algebra and weak-absorption constants -/

/-- Minimum density constant `c_min = (1/4) / densityFactor 3 ^ 9` for `h_max = 3, N = 9`. -/
def cMinAbs : ℝ := (1 / 4 : ℝ) / densityFactor 3 ^ 9

/-- The radius of the new marks in the second error set. -/
def absMarkRad : ℕ := 45

attribute [irreducible] absMarkRad

lemma absMarkRad_eq : absMarkRad = 45 := by unfold absMarkRad; rfl

lemma cMinAbs_pos : 0 < cMinAbs := by
  unfold cMinAbs
  have h := densityFactor_pos 3
  positivity

/-- Irreducible alias for `eqTableConst 3 8 27` so `whnf` never reduces `8192 ^ 64`. -/
def eqTableConst3 : ℕ := eqTableConst 3 8 27

attribute [irreducible] eqTableConst3

lemma eqTableConst_pos {h D_dens H_fib : ℕ} (hh : 0 < h) (hD : 0 < D_dens) (hH : 0 < H_fib) :
    0 < eqTableConst h D_dens H_fib := by
  unfold eqTableConst; positivity

lemma eqTableConst3_eq : eqTableConst3 = eqTableConst 3 8 27 := by
  unfold eqTableConst3; rfl

lemma eqTableConst3_pos : 0 < eqTableConst3 := by
  rw [eqTableConst3_eq]; exact eqTableConst_pos (by decide) (by decide) (by decide)

/-- Universal per-step contraction rate `absContractRate ∈ (0, 1/2]` in `absorb_weak_letters`.
-/
def absContractRate : ℝ :=
  1 / max (max (2 : ℝ) (3 * (eqTableConst3 : ℝ)))
    (max (1 / cMinAbs) (hitLossConst 3 cMinAbs))

lemma absDenom_ge_two :
    (2 : ℝ) ≤ max (max (2 : ℝ) (3 * (eqTableConst3 : ℝ)))
      (max (1 / cMinAbs) (hitLossConst 3 cMinAbs)) :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma absContractRate_pos : 0 < absContractRate := by
  unfold absContractRate
  have hright := absDenom_ge_two
  positivity

lemma absContractRate_le_half : absContractRate ≤ 1 / 2 := by
  unfold absContractRate
  exact one_div_le_one_div_of_le (by norm_num) absDenom_ge_two

/-- Load-capping parameter `η(r) = cMinAbs * r ^ 6 / 288`. -/
def absEta (r : ℝ) : ℝ := cMinAbs * r ^ 6 / 288

lemma absEta_pos {r : ℝ} (hr : 0 < r) : 0 < absEta r := by
  unfold absEta
  have hc := cMinAbs_pos
  positivity

/-- Heavy-set bound `B(r) = max 1 (12 / absEta r)`. -/
def absB (r : ℝ) : ℝ := max 1 (12 / absEta r)

lemma absB_ge_one (r : ℝ) : 1 ≤ absB r := le_max_left _ _

/-- Per-step Pool-1 mark budget of `absorb_weak_letters`. -/
def markBudget (r : ℝ) (vCard uCard : ℕ) : ℝ :=
  max (24 * Real.sqrt (uCard : ℝ))
    (9 * (1 + 2 * absB r) +
      6 * (2 * r * (vCard : ℝ) + 256 * 6 / cMinAbs) +
      (1 + 3 * absB r) * hitMarkBudget 3 cMinAbs r (uCard : ℝ))

lemma hitMarkBudget_mono_M (h_max : ℕ) {c_min r M₁ M₂ : ℝ} (hc : 0 < c_min) (hr : 0 < r)
    (hM : M₁ ≤ M₂) :
    hitMarkBudget h_max c_min r M₁ ≤ hitMarkBudget h_max c_min r M₂ := by
  unfold hitMarkBudget
  have hρ : 0 < c_min / 8 * r ^ (2 * h_max) := by positivity
  have hC₁ : 0 ≤ max (1 : ℝ) (16 / c_min) := le_trans (by norm_num) (le_max_left _ _)
  apply max_le_max
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hC₁) hρ.le)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hM hρ.le)

lemma markBudget_mono {r : ℝ} (hr : 0 < r) {v₁ v₂ u₁ u₂ :
    ℕ} (hv : v₁ ≤ v₂) (hu : u₁ ≤ u₂) :
    markBudget r v₁ u₁ ≤ markBudget r v₂ u₂ := by
  unfold markBudget
  have hv' : (v₁ : ℝ) ≤ (v₂ : ℝ) := by exact_mod_cast hv
  have hu' : (u₁ : ℝ) ≤ (u₂ : ℝ) := by exact_mod_cast hu
  have hB : 0 ≤ 1 + 3 * absB r := by linarith [absB_ge_one r]
  apply max_le_max
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu') (by norm_num)
  · apply add_le_add
    · refine add_le_add le_rfl ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine add_le_add ?_ le_rfl
      exact mul_le_mul_of_nonneg_left hv' (by linarith)
    · exact mul_le_mul_of_nonneg_left (hitMarkBudget_mono_M 3 cMinAbs_pos hr hu') hB

lemma markBudget_nonneg {r : ℝ} (vCard uCard : ℕ) : 0 ≤ markBudget r vCard uCard := by
  unfold markBudget
  exact le_trans (by positivity) (le_max_left _ _)

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma zero_mem_twoPoolBall (D₀ D₁ : Finset G) (R₀ R₁ : ℕ) :
    (0 : G) ∈ signedBall R₀ D₀ + signedBall R₁ D₁ := by
  simpa using add_mem_add (zero_mem_signedBall R₀ D₀) (zero_mem_signedBall R₁ D₁)

lemma neg_mem_twoPoolBall {D₀ D₁ : Finset G} {R₀ R₁ : ℕ} {x : G}
    (hx : x ∈ signedBall R₀ D₀ + signedBall R₁ D₁) :
    -x ∈ signedBall R₀ D₀ + signedBall R₁ D₁ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
  rw [neg_add]
  exact add_mem_add (neg_mem_signedBall ha) (neg_mem_signedBall hb)

lemma nsmul_twoPoolBall (k : ℕ) (D₀ D₁ : Finset G) (R₀ R₁ : ℕ) :
    k • (signedBall R₀ D₀ + signedBall R₁ D₁) =
      signedBall (k * R₀) D₀ + signedBall (k * R₁) D₁ := by
  rw [nsmul_add, signedBall_nsmul, signedBall_nsmul]

lemma twoPoolBall_sub_self (D₀ D₁ : Finset G) (R₀ R₁ : ℕ) :
    (signedBall R₀ D₀ + signedBall R₁ D₁) - (signedBall R₀ D₀ +
      signedBall R₁ D₁) ⊆
      signedBall (2 * R₀) D₀ + signedBall (2 * R₁) D₁ := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
  have hmem : a + (-b) ∈ (2 : ℕ) • (signedBall R₀ D₀ + signedBall R₁ D₁) := by
    rw [two_nsmul]
    exact add_mem_add ha (neg_mem_twoPoolBall hb)
  rw [nsmul_twoPoolBall] at hmem
  simpa [sub_eq_add_neg] using hmem

lemma twoPoolBall_mono {D₀ D₀' D₁ D₁' : Finset G} {R₀ R₀' R₁ R₁' : ℕ}
    (hD₀ : D₀ ⊆ D₀') (hD₁ : D₁ ⊆ D₁') (hR₀ : R₀ ≤
      R₀') (hR₁ : R₁ ≤ R₁') :
    signedBall R₀ D₀ + signedBall R₁ D₁ ⊆ signedBall R₀' D₀' +
      signedBall R₁' D₁' :=
  add_subset_add ((signedBall_mono_radius hR₀ D₀).trans (signedBall_subset_signedBall hD₀))
    ((signedBall_mono_radius hR₁ D₁).trans (signedBall_subset_signedBall hD₁))

lemma sum_fin3_mem_three_nsmul {F : Finset G} {f : Fin 3 → G} (hf : ∀ i, f i ∈ F) :
    (∑ i : Fin 3, f i) ∈ (3 : ℕ) • F := by
  have hF_eq : (3 : ℕ) • F = F + F + F := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, two_nsmul]
  rw [Fin.sum_univ_three, hF_eq]
  exact add_mem_add (add_mem_add (hf 0) (hf 1)) (hf 2)

lemma groupFractions_subset_self [Finite G] (D : Finset G) {k : ℕ} (hk : 1 ≤ k)
    (hP : 1 < (Nat.card G).minFac) : D ⊆ groupFractions D k := by
  intro d hd
  refine mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hk⟩, mem_image.mpr ⟨d, hd, ?_⟩⟩
  simpa using invNat_smul_cancel (G := G) (j := 1) (by decide) hP d

/-- Maximal `B`-separated subset `Z ⊆ S` (`0 ∈ B`, `B` symmetric): every element of `S` lies in
`Z + B`. -/
lemma exists_max_sep_subset (S B : Finset G) (h0B : (0 : G) ∈ B) (hsymB : ∀ x ∈ B, -x ∈ B) :
    ∃ Z ⊆ S, (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → a - b ∉ B) ∧ S ⊆ Z + B := by
  let valid : Finset (Finset G) := S.powerset.filter fun T => ∀ a ∈ T,
    ∀ b ∈ T, a ≠ b → a - b ∉ B
  have hne : valid.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset S, by simp⟩⟩
  obtain ⟨Z, hZmem, hZmax⟩ := exists_max_image valid Finset.card hne
  obtain ⟨hZpow, hZsep⟩ := mem_filter.mp hZmem
  have hZsub : Z ⊆ S := mem_powerset.mp hZpow
  refine ⟨Z, hZsub, hZsep, fun x hxS => ?_⟩
  by_cases hxZ : x ∈ Z
  · exact mem_add.mpr ⟨x, hxZ, 0, h0B, add_zero x⟩
  · have hex : ∃ a ∈ Z, x - a ∈ B := by
      by_contra hno
      push Not at hno
      let T := insert x Z
      have hTsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a - b ∉ B := by
        intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · exact hno b hb'
        · intro hba; exact hno a ha' (by simpa [neg_sub] using hsymB _ hba)
        · exact hZsep a ha' b hb' hab
      have hTmem : T ∈ valid :=
        mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxS hZsub), hTsep⟩
      have hle := hZmax T hTmem
      rw [card_insert_of_notMem hxZ] at hle
      omega
    obtain ⟨a, haZ, hxa⟩ := hex
    exact mem_add.mpr ⟨a, haZ, x - a, hxa, by abel⟩

end

/-! ### Weak absorption branches (`j = 0` and `j ∈ {1, 2, 3}`) and single step -/

section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- Extracted `j = 0` branch of `absorb_weak_letters` using `EqualSizeContract`. -/
private lemma absorb_without_matches
    (U_act D₀ S₁ : Finset G) (R₀ R₁ : ℕ) (hUne : U_act.Nonempty)
    (W₀ : Finset (Fin 3 → ↥U_act)) (g : (Fin 3 → ↥U_act) → (Fin 3 → ↥U_act))
    (hW₀_dense : U_act.card ^ 3 ≤ 4 * W₀.card)
    (hdiff : ∀ w ∈ W₀, tupleBag (fun i => (g w i : G)) ≠ tupleBag (fun i => (w i : G)))
    (herr : ∀ w ∈ W₀,
      (∑ i : Fin 3, (w i : G)) - (∑ i : Fin 3, (g w i : G)) ∈
        (6 : ℕ) • (signedBall R₀ D₀ + signedBall R₁ S₁)) :
    ∃ U' ⊆ U_act, ∃ S_add : Finset G,
      (U'.card : ℝ) ≤ (1 - absContractRate) * (U_act.card : ℝ) ∧
      (S_add.card : ℝ) ≤ 24 * Real.sqrt (U_act.card : ℝ) ∧
      ∀ u ∈ U_act \ U', ∃ u' ∈ U',
        u - u' ∈ (12 : ℕ) • (signedBall R₀ D₀ + signedBall R₁ S₁) +
          signedBall 4 S_add := by
  let marks := signedBall R₀ D₀ + signedBall R₁ S₁
  have h0F : (0 : G) ∈ marks := zero_mem_twoPoolBall D₀ S₁ R₀ R₁
  have hsymF : ∀ x ∈ marks, -x ∈ marks := fun _ hx => neg_mem_twoPoolBall hx
  have h0E6 : (0 : G) ∈ (6 : ℕ) • marks := zero_mem_nsmul_of_zero h0F 6
  let emb (w : Fin 3 → ↥U_act) : Fin 3 → G := fun i => (w i : G)
  have hemb_inj : Function.Injective emb := fun w₁ w₂ h => by
    funext i; exact Subtype.ext (congrFun h i)
  let W_G : Finset (Fin 3 → G) := W₀.image emb
  have hWG_card : W_G.card = W₀.card := card_image_of_injective W₀ hemb_inj
  obtain ⟨u₀, hu₀⟩ := hUne
  have hinv_ex (w : Fin 3 → G) : ∃ w₀ : Fin 3 → ↥U_act, w ∈ W_G →
    w₀ ∈ W₀ ∧ emb w₀ = w := by
    by_cases hw : w ∈ W_G
    · obtain ⟨w₀, hw₀, rfl⟩ := mem_image.mp hw; exact ⟨w₀, fun _ => ⟨hw₀, rfl⟩⟩
    · exact ⟨fun _ => ⟨u₀, hu₀⟩, fun h => (hw h).elim⟩
  choose invW hinvW using hinv_ex
  let g_G (w : Fin 3 → G) : Fin 3 → G := emb (g (invW w))
  obtain ⟨W_G', hWG'_sub, hWG'_half, v_G, hv_range, hv_diff, hv_fib, hv_err⟩ :=
    output_fibre_or_cyclic_repair W_G g_G ((6 : ℕ) • marks) h0E6
      (fun w hw => by
        obtain ⟨hw₀, hwe⟩ := hinvW w hw
        have h := hdiff (invW w) hw₀
        exact fun heq => h (heq.trans (congrArg tupleBag hwe.symm)))
      (fun w hw => by
        obtain ⟨hw₀, hwe⟩ := hinvW w hw
        have h := herr (invW w) hw₀
        have hsum : (∑ i : Fin 3, w i) = ∑ i : Fin 3, (invW w i : G) := by
          conv_lhs => rw [← hwe]
        rw [hsum]; exact h)
  -- Pull `W_G'` and `v_G` back to `Fin 3 → ↥U_act` (every entry of `v_G w` lies in `U_act`).
  have hv_memU (w : Fin 3 → G) (hw : w ∈ W_G') (i : Fin 3) : v_G w i ∈ U_act := by
    rcases hv_range w hw with heq | hmem
    · rw [heq]; exact (g (invW w) i).2
    · obtain ⟨w₀, _, hwe⟩ := mem_image.mp hmem
      rw [← hwe]; exact (w₀ i).2
  let W_sub : Finset (Fin 3 → ↥U_act) := W₀.filter fun w => emb w ∈ W_G'
  have hWsub_card : W_sub.card = W_G'.card := by
    have hmap : W_sub.image emb = W_G' := by
      ext x
      simp only [W_sub, mem_image, mem_filter]
      constructor
      · rintro ⟨w, ⟨_, hwx⟩, rfl⟩; exact hwx
      · intro hx
        obtain ⟨w, hw₀, rfl⟩ := mem_image.mp (hWG'_sub hx)
        exact ⟨w, ⟨hw₀, hx⟩, rfl⟩
    rw [← hmap, card_image_of_injective _ hemb_inj]
  let v_sub (w : Fin 3 → ↥U_act) : Fin 3 → ↥U_act :=
    fun i => if h : emb w ∈ W_G' then ⟨v_G (emb w) i,
      hv_memU (emb w) h i⟩ else ⟨u₀, hu₀⟩
  have hv_emb (w : Fin 3 → ↥U_act) (hw : w ∈ W_sub) : emb (v_sub w) = v_G (emb w) := by
    have hw' : emb w ∈ W_G' := (mem_filter.mp hw).2
    funext i; simp [emb, v_sub, hw']
  have hWsub_dense : Fintype.card ↥U_act ^ 3 ≤ 8 * W_sub.card := by
    rw [Fintype.card_coe, hWsub_card]
    omega
  have hv_sub_fib (y : Fin 3 → ↥U_act) : (W_sub.filter fun w => v_sub w = y).card ≤ 27 := by
    have hsub : (W_sub.filter fun w => v_sub w = y).image emb ⊆
        W_G'.filter fun w => v_G w = emb y := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      obtain ⟨hwS, hvy⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_filter.mp hwS).2, by rw [← hv_emb w hwS, hvy]⟩
    have hle := (card_image_of_injective _ hemb_inj).symm.trans_le (card_le_card hsub)
    exact hle.trans ((hv_fib (emb y)).trans (by decide))
  have hv_sub_diff (w : Fin 3 → ↥U_act) (hw : w ∈ W_sub) :
      (↑(List.ofFn w) : Multiset ↥U_act) ≠ ↑(List.ofFn (v_sub w)) := by
    intro heq
    have hmap := congrArg (Multiset.map Subtype.val) heq
    simp only [Multiset.map_coe, List.map_ofFn] at hmap
    have htupleBag_eq : tupleBag (v_G (emb w)) = tupleBag (emb w) := by
      rw [← hv_emb w hw]
      exact hmap.symm
    exact hv_diff (emb w) (mem_filter.mp hw).2 htupleBag_eq
  obtain ⟨i_hit, j_hit, M_hit, Y, hMcard, hYcard, hYhit⟩ :=
    equal_size_table_contract (α := ↥U_act) (h := 3) (D_dens := 8) (H_fib := 27)
      (by decide) (by decide) (by decide) (by rw [Fintype.card_coe]; exact card_pos.mpr ⟨u₀,
        hu₀⟩)
      W_sub v_sub hWsub_dense hv_sub_fib hv_sub_diff
  -- Build the mate map on `Y_G := Y.image Subtype.val ⊆ U_act`.
  let S_add : Finset G := M_hit.image Subtype.val
  let Y_G : Finset G := Y.image Subtype.val
  have hYG_sub : Y_G ⊆ U_act := fun x hx => by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact u.2
  have hYG_card : Y_G.card = Y.card := card_image_of_injective Y Subtype.val_injective
  have hmate_ex (x : G) : ∃ y : G, x ∈ Y_G →
      y ∈ U_act ∧ y ≠ x ∧ x - y ∈ (12 : ℕ) • marks + signedBall 4 S_add := by
    by_cases hx : x ∈ Y_G
    · obtain ⟨u, huY, rfl⟩ := mem_image.mp hx
      obtain ⟨w, hwS, hwi, hvne, hwM, hvM⟩ := hYhit u huY
      refine ⟨(v_sub w j_hit : G), fun _ => ⟨(v_sub w j_hit).2,
        fun he => hvne (Subtype.ext he), ?_⟩⟩
      have herr12 : (∑ a : Fin 3, (w a : G)) - (∑ b : Fin 3,
        (v_sub w b : G)) ∈ (12 : ℕ) • marks := by
        have hfilter := hv_err (emb w) (mem_filter.mp hwS).2
        rw [← hv_emb w hwS] at hfilter
        obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ := mem_add.mp hfilter
        obtain ⟨e₂', he₂', rfl⟩ := mem_neg.mp he₂
        have hneg2 : -e₂' ∈ (6 : ℕ) • marks := neg_mem_nsmul_of_symm hsymF he₂'
        rw [← hsum, show (12 : ℕ) = 6 + 6 from rfl, add_nsmul]
        exact add_mem_add he₁ hneg2
      have hsum_w : (∑ a : Fin 3, (w a : G)) = (u : G) + ∑ a ∈ univ.erase i_hit,
        (w a : G) := by
        rw [← hwi, ← Finset.add_sum_erase _ _ (mem_univ i_hit)]
      have hsum_v : (∑ b : Fin 3, (v_sub w b : G)) =
          (v_sub w j_hit : G) + ∑ b ∈ univ.erase j_hit, (v_sub w b : G) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ j_hit)]
      have hball_w : (∑ a ∈ univ.erase i_hit, (w a : G)) ∈ signedBall 2 S_add := by
        have hc : (univ.erase i_hit).card = 2 := by simp
        rw [← hc]
        exact sum_mem_signedBall_card _ _ S_add fun a ha =>
          mem_image_of_mem Subtype.val (hwM a (mem_erase.mp ha).1)
      have hball_v : (∑ b ∈ univ.erase j_hit, (v_sub w b : G)) ∈ signedBall 2 S_add := by
        have hc : (univ.erase j_hit).card = 2 := by simp
        rw [← hc]
        exact sum_mem_signedBall_card _ _ S_add fun b hb =>
          mem_image_of_mem Subtype.val (hvM b (mem_erase.mp hb).1)
      have hdiff_id : (u : G) - (v_sub w j_hit : G) =
          ((∑ a : Fin 3, (w a : G)) - (∑ b : Fin 3, (v_sub w b : G))) +
          ((∑ b ∈ univ.erase j_hit, (v_sub w b : G)) -
            (∑ a ∈ univ.erase i_hit, (w a : G))) := by
        rw [hsum_w, hsum_v]; abel
      rw [hdiff_id]
      exact add_mem_add herr12 (signedBall_sub_mem hball_v hball_w)
    · exact ⟨0, fun h => (hx h).elim⟩
  choose mate hmate using hmate_ex
  obtain ⟨U', hU'_sub, hU'_card, hU'_dom⟩ :=
    depth1_star_dominate U_act Y_G hYG_sub mate
      (fun x hx => (hmate x hx).1) (fun x hx => (hmate x hx).2.1)
  refine ⟨U', hU'_sub, S_add, ?_, ?_, fun x hx => ?_⟩
  · -- Contraction rate bound: `U'.card ≤ (1 - absContractRate) * U_act.card`.
    rw [Fintype.card_coe, ← eqTableConst3_eq] at hYcard
    have hY_r : (U_act.card : ℝ) ≤ (eqTableConst3 : ℝ) * (Y_G.card : ℝ) := by
      rw [hYG_card]; exact_mod_cast hYcard
    have hU'_r : 3 * (U'.card : ℝ) + (Y_G.card : ℝ) ≤ 3 * (U_act.card : ℝ) := by
      exact_mod_cast hU'_card
    have hden_ge : 3 * (eqTableConst3 : ℝ) ≤
        max (max (2 : ℝ) (3 * (eqTableConst3 : ℝ)))
          (max (1 / cMinAbs) (hitLossConst 3 cMinAbs)) :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hCpos : (0 : ℝ) < (eqTableConst3 : ℝ) := Nat.cast_pos.mpr eqTableConst3_pos
    have hrate_le : absContractRate ≤ 1 / (3 * (eqTableConst3 : ℝ)) := by
      unfold absContractRate
      exact one_div_le_one_div_of_le (mul_pos (by norm_num) hCpos) hden_ge
    have hcard_le : absContractRate * (U_act.card : ℝ) ≤ (Y_G.card : ℝ) / 3 := by
      have hcancel : ∀ C : ℝ, C ≠ 0 →
        (1 / (3 * C)) * (C * (Y_G.card : ℝ)) = (Y_G.card : ℝ) / 3 :=
        fun C hC => by field_simp [hC]
      calc
        absContractRate * (U_act.card : ℝ)
            ≤ (1 / (3 * (eqTableConst3 : ℝ))) * (U_act.card : ℝ) :=
          mul_le_mul_of_nonneg_right hrate_le (Nat.cast_nonneg _)
        _ ≤ (1 / (3 * (eqTableConst3 : ℝ))) * ((eqTableConst3 : ℝ) * (Y_G.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hY_r (by positivity)
        _ = (Y_G.card : ℝ) / 3 := hcancel _ hCpos.ne'
    linarith only [hU'_r, hcard_le]
  · -- Mark bound: `S_add.card ≤ 24 * √U_act.card`.
    rw [Fintype.card_coe] at hMcard
    have hcardS_le' : S_add.card ≤ 24 * Nat.sqrt U_act.card :=
      card_image_le.trans (hMcard.trans_eq (by ring))
    have hcardsqrt_le : (Nat.sqrt U_act.card : ℝ) ≤ Real.sqrt (U_act.card : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast Nat.sqrt_le' U_act.card
    have hcardS_le : (S_add.card : ℝ) ≤ 24 * (Nat.sqrt U_act.card :
      ℝ) := by exact_mod_cast hcardS_le'
    linarith only [hcardsqrt_le, hcardS_le]
  · obtain ⟨hxY, hmxU'⟩ := hU'_dom x hx
    exact ⟨mate x, hmxU', (hmate x hxY).2.2⟩

/-- Extracted `j ∈ {1, 2, 3}` branch of `absorb_weak_letters` (`recursive_absorb`). -/
private lemma weak_absorb_jpos_branch
    (V U_act D₀ S₁ : Finset G) (R₀ R₁ : ℕ) (h0V : (0 : G) ∈ V) (hUne : U_act.Nonempty)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hfloor : 12 ≤ absEta r * (U_act.card : ℝ))
    (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (W_j : Finset (Fin 3 → ↥U_act))
    (hWj_dense : (1 / 4 : ℝ) * (U_act.card : ℝ) ^ 3 ≤ (W_j.card : ℝ))
    (u : (Fin 3 → ↥U_act) → Fin (3 - j) → ↥U_act)
    (f : (Fin 3 → ↥U_act) → Fin j ⊕ Fin j → G)
    (hfV : ∀ w ∈ W_j, ∀ p : Fin j ⊕ Fin j, f w p ∈ V)
    (herr : ∀ w ∈ W_j,
      (∑ a : Fin 3, (w a : G)) - (∑ q : Fin (3 - j), (u w q : G)) -
        (∑ p : Fin j ⊕ Fin j, f w p) ∈
        (6 : ℕ) • (signedBall R₀ D₀ + signedBall R₁ S₁)) :
    ∃ U' ⊆ U_act, ∃ S_add : Finset G,
      (U'.card : ℝ) ≤ (1 - absContractRate) * (U_act.card : ℝ) ∧
      (S_add.card : ℝ) ≤ markBudget r V.card U_act.card ∧
      ∀ x ∈ U_act \ U', x ∈ (V + V) +
        ((6 : ℕ) • (signedBall R₀ D₀ + signedBall R₁ S₁) +
          signedBall absMarkRad S_add) := by
  let marks := signedBall R₀ D₀ + signedBall R₁ S₁
  have hη0 : 0 < absEta r := absEta_pos hr0
  have hB0 : 1 ≤ absB r := absB_ge_one r
  have hU_ge1 : (1 : ℝ) ≤ (U_act.card : ℝ) := by
    exact_mod_cast card_pos.mpr hUne
  have hpow_ge (k : ℕ) (hk2 : 2 ≤ k) : (U_act.card : ℝ) ≤ (U_act.card : ℝ) ^ (k - 1) := by
    have hk_one : 1 ≤ k - 1 := by omega
    calc
      (U_act.card : ℝ) = (U_act.card : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (U_act.card : ℝ) ^ (k - 1) := pow_le_pow_right₀ hU_ge1 hk_one
  -- Transport `W_j` along `Fin 3 ≃ ↥(univ : Finset (Fin 3))`.
  let A_act : Finset (Fin 3) := univ
  let F_act : Finset (Fin j ⊕ Fin j) := univ
  let toAct (w : Fin 3 → ↥U_act) : A_act → ↥U_act := fun a => w a.1
  let fromAct (w : A_act → ↥U_act) : Fin 3 → ↥U_act := fun a => w ⟨a, mem_univ a⟩
  have hinj_to : Function.Injective toAct := fun w₁ w₂ h => by
    funext a; exact congrFun h ⟨a, mem_univ a⟩
  let T : Finset (A_act → ↥U_act) := W_j.image toAct
  have hT_card : T.card = W_j.card := card_image_of_injective W_j hinj_to
  have hAcard : A_act.card = 3 := by simp [A_act]
  have hFcard : F_act.card = 2 * j := by simp [F_act, two_mul]
  obtain ⟨S_mark, Y, hScard, hYcard, habs⟩ :=
    recursive_absorb (I_in := Fin 3) (I_out := Fin (3 - j)) (I_free := Fin j ⊕ Fin j)
      3 (by decide) V h0V U_act hUne hr0 hr1 hη0 hB0
      (fun dV hdV => by
        have hdV_r : (dV : ℝ) ≤ 6 := by exact_mod_cast hdV
        have hdV_le : 2 * (dV : ℝ) / absEta r ≤ 12 / absEta r :=
          div_le_div_of_nonneg_right (by linarith only [hdV_r]) hη0.le
        exact hdV_le.trans (le_max_right _ _))
      (fun k hk2 _ => by
        have hge : (12 : ℝ) ≤ absEta r * (U_act.card : ℝ) ^ (k - 1) :=
          hfloor.trans (mul_le_mul_of_nonneg_left (hpow_ge k hk2) hη0.le)
        have hc : (12 : ℝ) ≤ (Nat.ceil (absEta r * (U_act.card : ℝ) ^ (k - 1)) : ℝ) :=
          hge.trans (Nat.le_ceil _)
        exact_mod_cast hc)
      9 A_act ∅ F_act ((6 : ℕ) • marks) (1 / 4) T (fun _ _ => ∅)
      (fun w => u (fromAct w)) (fun _ _ => 0) (fun w => f (fromAct w))
      (by rw [hAcard, hFcard]; omega)
      (by rw [hAcard])
      (by rw [hFcard]; omega)
      (empty_subset _)
      (by rw [hAcard, Fintype.card_fin]; omega)
      (by rw [card_empty, hFcard, hAcard, Fintype.card_fin]; omega)
      (by norm_num) (by norm_num)
      (fun k hk2 _ => by
        have hx_ge : (12 : ℝ) ≤ absEta r * (U_act.card : ℝ) ^ (k - 1) :=
          hfloor.trans (mul_le_mul_of_nonneg_left (hpow_ge k hk2) hη0.le)
        have hceil : (Nat.ceil (absEta r * (U_act.card : ℝ) ^ (k - 1)) : ℝ) ≤
            2 * (absEta r * (U_act.card : ℝ) ^ (k - 1)) := by
          have hnn : (0 : ℝ) ≤ absEta r * (U_act.card : ℝ) ^ (k -
            1) := by linarith only [hx_ge]
          have hadd := (Nat.ceil_lt_add_one hnn).le
          linarith only [hadd, hx_ge]
        have hval : 8 * (3 : ℝ) * (2 * (3 : ℝ)) * (2 * (absEta r *
          (U_act.card : ℝ) ^ (k - 1))) =
            ((1 / 4 : ℝ) / densityFactor 3 ^ 9) * r ^ (2 * 3) *
              (U_act.card : ℝ) ^ (k - 1) := by
          unfold absEta cMinAbs; ring
        have hmul := mul_le_mul_of_nonneg_left hceil (by norm_num : (0 : ℝ) ≤ 8 * 3 * (2 * 3))
        exact hmul.trans_eq hval)
      (by rw [hT_card, hAcard]; exact hWj_dense)
      (fun _ ha => (notMem_empty _ ha).elim)
      (fun w hw => by
        obtain ⟨w₀, hw₀, rfl⟩ := mem_image.mp hw
        have hfr : fromAct (toAct w₀) = w₀ := by funext a; rfl
        refine ⟨fun _ ha => (notMem_empty _ ha).elim,
          fun p _ => by rw [hfr]; exact hfV w₀ hw₀ p, ?_⟩
        rw [hfr, sum_empty, sub_zero]
        have hsumA : (∑ a : A_act, (toAct w₀ a : G)) = ∑ a : Fin 3, (w₀ a : G) :=
          Finset.sum_coe_sort (univ : Finset (Fin 3)) (fun a => (w₀ a : G))
        rw [hsumA]
        exact herr w₀ hw₀)
  let Y_G : Finset G := Y.image Subtype.val
  have hYG_sub : Y_G ⊆ U_act := fun x hx => by
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx; exact y.2
  have hYG_card : Y_G.card = Y.card := card_image_of_injective Y Subtype.val_injective
  let U' : Finset G := U_act \ Y_G
  refine ⟨U', sdiff_subset, S_mark, ?_, ?_, fun x hx => ?_⟩
  · -- Contraction rate bound: `U'.card ≤ (1 - absContractRate) * U_act.card`.
    have hsd : (U'.card : ℝ) + (Y_G.card : ℝ) = (U_act.card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hYG_sub
    have hL_pos : 0 < max (1 / cMinAbs) (hitLossConst 3 cMinAbs) :=
      lt_of_lt_of_le (one_div_pos.mpr cMinAbs_pos) (le_max_left _ _)
    have hrate_le : absContractRate ≤ 1 / max (1 / cMinAbs) (hitLossConst 3 cMinAbs) := by
      unfold absContractRate
      exact one_div_le_one_div_of_le hL_pos (le_max_right _ _)
    have hYc' : (U_act.card : ℝ) ≤ max (1 / cMinAbs) (hitLossConst 3 cMinAbs) *
      (Y_G.card : ℝ) := by
      rw [hYG_card]; exact hYcard
    have hY_ge : absContractRate * (U_act.card : ℝ) ≤ (Y_G.card : ℝ) := by
      calc
        absContractRate * (U_act.card : ℝ)
            ≤ (1 / max (1 / cMinAbs) (hitLossConst 3 cMinAbs)) * (U_act.card : ℝ) :=
          mul_le_mul_of_nonneg_right hrate_le (Nat.cast_nonneg _)
        _ ≤ (1 / max (1 / cMinAbs) (hitLossConst 3 cMinAbs)) *
              (max (1 / cMinAbs) (hitLossConst 3 cMinAbs) * (Y_G.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hYc' (by positivity)
        _ = (Y_G.card : ℝ) := by field_simp [hL_pos.ne']
    linarith only [hsd, hY_ge]
  · -- Mark bound: `S_mark.card ≤ markBudget r V.card U_act.card`.
    have hEq : (9 : ℝ) * (1 + 2 * absB r) +
        (2 * (3 : ℝ)) * (2 * r * (V.card : ℝ) + 256 * (2 * (3 : ℝ)) / cMinAbs) +
        (1 + (3 : ℝ) * absB r) * hitMarkBudget 3 cMinAbs r (U_act.card : ℝ) =
        9 * (1 + 2 * absB r) + 6 * (2 * r * (V.card : ℝ) + 256 * 6 / cMinAbs) +
        (1 + 3 * absB r) * hitMarkBudget 3 cMinAbs r (U_act.card : ℝ) := by ring
    refine hScard.trans ?_
    change _ ≤ markBudget r V.card U_act.card
    unfold markBudget
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    unfold cMinAbs at hEq ⊢
    convert hEq using 2
  · -- Absorption membership for every `x ∈ U_act \ U' = Y_G`.
    have hxY : x ∈ Y_G := by
      obtain ⟨hxU, hxNot⟩ := mem_sdiff.mp hx
      by_contra hnot
      exact hxNot (mem_sdiff.mpr ⟨hxU, hnot⟩)
    obtain ⟨y, hyY, rfl⟩ := mem_image.mp hxY
    have hmem := habs y hyY
    rw [two_nsmul] at hmem
    have hrad : 5 * (A_act.card + F_act.card) ≤ absMarkRad := by
      rw [hAcard, hFcard, absMarkRad_eq]; omega
    exact add_subset_add_left (add_subset_add_left (signedBall_mono_radius hrad S_mark)) hmem

/-- Single weak-absorption step (`absorb_weak_letters`): Given `A ⊆ ((V + V) + marks) ∪ (U +
marks)` (`0 ∈ V`, `Uniform A 3 2`) with `U` above the floor `24 ≤ absEta r * |U|`, either there
is a cyclic orbit inside the linear dilate of `marks`, OR `U` contracts to `U' ⊆ U` with `|U'|
≤ (1 - absContractRate) * |U|`, adding at most `markBudget r |V| |U|` Pool-1 marks and updating
radii to `(13 * R₀, 13 * R₁ + absMarkRad)`. -/
theorem absorb_weak_letters
    (A V U D₀ S₁ : Finset G) (R₀ R₁ : ℕ)
    (h0V : (0 : G) ∈ V) (hU32 : Uniform A 3 2)
    (hcov : A ⊆ ((V + V) + (signedBall R₀ D₀ + signedBall R₁ S₁)) ∪
      (U + (signedBall R₀ D₀ + signedBall R₁ S₁)))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hfloor : 24 ≤ absEta r * (U.card : ℝ)) :
    (∃ x ∈ A - A, x ≠ 0 ∧ ∀ m : ℤ,
      m • x ∈ signedBall (6 * R₀ * (D₀.card + S₁.card)) D₀ +
        signedBall (6 * R₁ * (D₀.card + S₁.card)) S₁) ∨
    (∃ U' ⊆ U, ∃ S_add : Finset G,
      (U'.card : ℝ) ≤ (1 - absContractRate) * (U.card : ℝ) ∧
      (S_add.card : ℝ) ≤ markBudget r V.card U.card ∧
      A ⊆ ((V + V) + (signedBall (13 * R₀) D₀ +
          signedBall (13 * R₁ + absMarkRad) (S₁ ∪ S_add))) ∪
        (U' + (signedBall (13 * R₀) D₀ +
          signedBall (13 * R₁ + absMarkRad) (S₁ ∪ S_add)))) := by
  let marks := signedBall R₀ D₀ + signedBall R₁ S₁
  have h0F : (0 : G) ∈ marks := zero_mem_twoPoolBall D₀ S₁ R₀ R₁
  let Fib (u : G) : Finset G := A ∩ (marks.image fun e => u + e)
  let U_act : Finset G := U.filter fun u => (Fib u).Nonempty
  have hUact_sub : U_act ⊆ U := filter_subset _ _
  -- Coverage with `U_act` already holds (any `u ∈ U \ U_act` covers nothing in `A`).
  have hcov_act : A ⊆ ((V + V) + marks) ∪ (U_act + marks) := by
    intro a ha
    rcases mem_union.mp (hcov ha) with hVV | hU
    · exact mem_union_left _ hVV
    · obtain ⟨u, huU, e, heF, rfl⟩ := mem_add.mp hU
      have huAct : u ∈ U_act :=
        mem_filter.mpr ⟨huU, ⟨u + e, mem_inter.mpr ⟨ha, mem_image_of_mem _ heF⟩⟩⟩
      exact mem_union_right _ (add_mem_add huAct heF)
  -- Trivial shrink if at least half of `U` has empty fibre.
  by_cases hhalf : 2 * U_act.card ≤ U.card
  · right
    refine ⟨U_act, hUact_sub, ∅, ?_, by simp [markBudget_nonneg], ?_⟩
    · have hcardU_le : (U_act.card : ℝ) ≤ (1 / 2 : ℝ) * (U.card : ℝ) := by
        have : 2 * (U_act.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hhalf
        linarith only [this]
      have hright := absContractRate_le_half
      have hcardU_nn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
      nlinarith only [hcardU_le, hright, hcardU_nn]
    · have hFsub : marks ⊆
          signedBall (13 * R₀) D₀ + signedBall (13 * R₁ + absMarkRad) (S₁ ∪ ∅) :=
        twoPoolBall_mono Subset.rfl subset_union_left (by omega) (by omega)
      exact hcov_act.trans (union_subset_union (add_subset_add_left hFsub)
        (add_subset_add_left hFsub))
  -- Active case: `U.card < 2 * U_act.card`, so `U_act` is nonempty and above floor `12`.
  have hU_lt : U.card < 2 * U_act.card := by omega
  have hUne : U_act.Nonempty := card_pos.mp (by omega)
  have hfloor_act : 12 ≤ absEta r * (U_act.card : ℝ) := by
    have hcardU_le : (U.card : ℝ) ≤ 2 * (U_act.card : ℝ) := by exact_mod_cast hU_lt.le
    have hη := absEta_pos hr0
    nlinarith only [hfloor, hcardU_le, hη]
  -- Apply `two_pool_rational_score_dichotomy` at `L₀ = 2 * R₀`, `L₁ = 2 * R₁`.
  rcases two_pool_rational_score_dichotomy A D₀ S₁ (2 * R₀) (2 * R₁) with
    ⟨x, hxA, hx0, horb⟩ | ⟨f_sc, hsep, htri⟩
  · left
    refine ⟨x, hxA, hx0, fun m => ?_⟩
    simpa [show 3 * (2 * R₀) * (D₀.card + S₁.card) = 6 * R₀ *
      (D₀.card + S₁.card) by ring,
      show 3 * (2 * R₁) * (D₀.card + S₁.card) = 6 * R₁ * (D₀.card +
        S₁.card) by ring] using horb m
  -- Simultaneous triple exits on `{Fib u : u ∈ U_act}`.
  right
  let F_diam := signedBall (2 * R₀) D₀ + signedBall (2 * R₁) S₁
  have h0Fd : (0 : G) ∈ F_diam := zero_mem_twoPoolBall D₀ S₁ (2 * R₀) (2 * R₁)
  obtain ⟨a_ex, ha_mem, hexit⟩ := simultaneous_exits_of_score (I :=
    ↥U_act) h0Fd hU32 hsep htri
    (fun u => Fib u.1)
    (fun u => inter_subset_left)
    (fun u => (mem_filter.mp u.2).2)
    (fun u => by
      intro d hd
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := mem_sub.mp hd
      obtain ⟨e₁, he₁, rfl⟩ := mem_image.mp (mem_inter.mp hx₁).2
      obtain ⟨e₂, he₂, rfl⟩ := mem_image.mp (mem_inter.mp hx₂).2
      rw [show u.1 + e₁ - (u.1 + e₂) = e₁ - e₂ by abel]
      exact twoPoolBall_sub_self D₀ S₁ R₀ R₁ (sub_mem_sub he₁ he₂))
  -- For each triple `w : Fin 3 → ↥U_act`, pick the exit triple `xs w : Fin 3 → G`.
  have hxs_ex (w : Fin 3 → ↥U_act) :
      ∃ xs : Fin 3 → G, (∀ i, xs i ∈ A) ∧
        (∑ i : Fin 3, xs i) = ∑ i : Fin 3, a_ex (w i) ∧
        ∀ v₀ ∈ Fib (w 0).1, ∀ v₁ ∈ Fib (w 1).1, ∀ v₂ ∈ Fib (w 2).1,
          ({xs 0, xs 1, xs 2} : Multiset G) ≠ {v₀, v₁, v₂} := by
    obtain ⟨x₀, hx₀, x₁, hx₁, x₂, hx₂, hsum, hne⟩ := hexit (w 0) (w 1) (w 2)
    refine ⟨![x₀, x₁, x₂], fun i => by fin_cases i <;> assumption, ?_, ?_⟩
    · simpa [Fin.sum_univ_three, add_assoc] using hsum
    · simpa using hne
  choose xs hxs_A hxs_sum hxs_exit using hxs_ex
  -- Count how many of `xs w 0, xs w 1, xs w 2` land in `(V + V) + marks`.
  let vvSlots (w : Fin 3 → ↥U_act) : Finset (Fin 3) :=
    univ.filter fun i => xs w i ∈ (V + V) + marks
  let bucket (j : Fin 4) : Finset (Fin 3 → ↥U_act) :=
    univ.filter fun w => (vvSlots w).card = j.val
  have hcov_all : (univ : Finset (Fin 3 → ↥U_act)) ⊆ univ.biUnion bucket := fun w _ => by
    have hlt : (vvSlots w).card < 4 :=
      lt_of_le_of_lt (card_le_univ _) (by simp)
    exact mem_biUnion.mpr ⟨⟨(vvSlots w).card, hlt⟩, mem_univ _,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  obtain ⟨j₀, _, hj₀_max⟩ := exists_max_image (univ : Finset (Fin 4))
    (fun j => (bucket j).card) univ_nonempty
  have hbj_dense : U_act.card ^ 3 ≤ 4 * (bucket j₀).card := by
    have hcard := (card_le_card hcov_all).trans (card_biUnion_le.trans (sum_le_sum hj₀_max))
    rw [sum_const, card_univ, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, smul_eq_mul] at hcard
    exact hcard
  -- Decompose every `a ∈ A` either into `V + V + marks` or into `U_act + marks`.
  have hdecVV (x : G) : ∃ p : G × G, x ∈ (V + V) + marks →
      p.1 ∈ V ∧ p.2 ∈ V ∧ x - (p.1 + p.2) ∈ marks := by
    by_cases hx : x ∈ (V + V) + marks
    · obtain ⟨s, hs, e, he, rfl⟩ := mem_add.mp hx
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := mem_add.mp hs
      exact ⟨(v₁, v₂), fun _ => ⟨hv₁, hv₂, by simpa [add_sub_cancel_left] using he⟩⟩
    · exact ⟨(0, 0), fun h => (hx h).elim⟩
  choose decVV hdecVV using hdecVV
  have ⟨u₀, hu₀⟩ := hUne
  have hdecU (x : G) : ∃ u : ↥U_act, x ∈ A → x ∉ (V + V) + marks →
    x - (u : G) ∈ marks := by
    by_cases hx : x ∈ A ∧ x ∉ (V + V) + marks
    · have hxU : x ∈ U_act + marks := (mem_union.mp (hcov_act hx.1)).resolve_left hx.2
      obtain ⟨u, hu, e, he, rfl⟩ := mem_add.mp hxU
      exact ⟨⟨u, hu⟩, fun _ _ => by simpa [add_sub_cancel_left] using he⟩
    · exact ⟨⟨u₀, hu₀⟩, fun hcardU_le hright => (hx ⟨hcardU_le, hright⟩).elim⟩
  choose decU hdecU using hdecU
  -- `∑_{i : Fin 3} (a_ex (w i) - (w i : G)) ∈ 3 • marks`.
  have ha_err_sum (w : Fin 3 → ↥U_act) :
      (∑ i : Fin 3, (a_ex (w i) - (w i : G))) ∈ (3 : ℕ) • marks :=
    sum_fin3_mem_three_nsmul fun i => by
      obtain ⟨e, he, heq⟩ := mem_image.mp (mem_inter.mp (ha_mem (w i))).2
      rw [← heq, add_sub_cancel_left]; exact he
  -- `marks ⊆ F_next` for any `S_add`.
  have hF_next_mono (S_add : Finset G) :
      marks ⊆ signedBall (13 * R₀) D₀ + signedBall (13 * R₁ +
        absMarkRad) (S₁ ∪ S_add) :=
    twoPoolBall_mono Subset.rfl subset_union_left (by omega) (by omega)
  -- Split on `j₀.val = 0` vs `1 ≤ j₀.val ≤ 3`.
  let contraction : Prop :=
    (∃ U' ⊆ U, ∃ S_add : Finset G,
      (U'.card : ℝ) ≤ (1 - absContractRate) * (U.card : ℝ) ∧
      (S_add.card : ℝ) ≤ markBudget r V.card U.card ∧
      A ⊆ ((V + V) + (signedBall (13 * R₀) D₀ +
          signedBall (13 * R₁ + absMarkRad) (S₁ ∪ S_add))) ∪
        (U' + (signedBall (13 * R₀) D₀ +
          signedBall (13 * R₁ + absMarkRad) (S₁ ∪ S_add))))
  have contractSingles (hj0 : j₀.val = 0) : contraction := by
    let g (w : Fin 3 → ↥U_act) : Fin 3 → ↥U_act := fun i => decU (xs w i)
    have hnotVV (w : Fin 3 → ↥U_act) (hw : w ∈ bucket j₀) (i : Fin 3) :
        xs w i ∉ (V + V) + marks := by
      have hcard_eq : (vvSlots w).card = 0 := (mem_filter.mp hw).2.trans hj0
      have hemp : vvSlots w = ∅ := card_eq_zero.mp hcard_eq
      intro hmem
      have hi : i ∈ vvSlots w := mem_filter.mpr ⟨mem_univ i, hmem⟩
      rw [hemp] at hi; exact notMem_empty i hi
    have hg_fib (w : Fin 3 → ↥U_act) (hw : w ∈ bucket j₀) (i : Fin 3) :
        xs w i ∈ Fib (g w i).1 := by
      have he : xs w i - (g w i : G) ∈ marks := hdecU (xs w i) (hxs_A w i) (hnotVV w hw i)
      exact mem_inter.mpr ⟨hxs_A w i, mem_image.mpr ⟨xs w i - (g w i : G), he, by abel⟩⟩
    have hg_diff (w : Fin 3 → ↥U_act) (hw : w ∈ bucket j₀) :
        tupleBag (fun i => (g w i : G)) ≠ tupleBag (fun i => (w i : G)) := by
      intro heq
      -- `tupleBag` equality on `Fin 3` yields a matching of `(xs w 0, xs w 1, xs w 2)` into
      -- `(Fib (w 0), Fib (w 1), Fib (w 2))`.
      have hbag : (g w 0 : G) ::ₘ (g w 1 : G) ::ₘ (g w 2 : G) ::ₘ 0 =
          (w 0 : G) ::ₘ (w 1 : G) ::ₘ (w 2 : G) ::ₘ 0 := by
        simp only [tupleBag, List.ofFn_succ, List.ofFn_zero] at heq
        exact heq
      have hpair2 : ∀ a b c d : G, a ::ₘ b ::ₘ 0 = c ::ₘ d ::ₘ 0 →
          (a = c ∧ b = d) ∨ (a = d ∧ b = c) := fun a b c d h => by
        have hm : a ∈ (c ::ₘ d ::ₘ 0 : Multiset G) := by rw [← h]; simp
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
        rcases hm with rfl | rfl
        · exact .inl ⟨rfl, (Multiset.cons_inj_left _).mp ((Multiset.cons_inj_right _).mp h)⟩
        · rw [Multiset.cons_swap c a] at h
          exact .inr ⟨rfl, (Multiset.cons_inj_left _).mp ((Multiset.cons_inj_right _).mp h)⟩
      have f0 := hg_fib w hw 0; have f1 := hg_fib w hw 1; have f2 := hg_fib w hw 2
      have hm0 : (g w 0 : G) ∈ ((w 0 : G) ::ₘ (w 1 : G) ::ₘ (w 2 :
        G) ::ₘ 0 : Multiset G) := by
        rw [← hbag]; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm0
      rcases hm0 with e0 | e0 | e0
      · rw [e0] at hbag
        rcases hpair2 _ _ _ _ ((Multiset.cons_inj_right _).mp hbag) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact hxs_exit w (xs w 0) (e0 ▸ f0) (xs w 1) (e1 ▸ f1) (xs w 2) (e2 ▸ f2) rfl
        · exact hxs_exit w (xs w 0) (e0 ▸ f0) (xs w 2) (e2 ▸ f2) (xs w 1) (e1 ▸ f1)
            (by change xs w 0 ::ₘ xs w 1 ::ₘ xs w 2 ::ₘ 0 =
              xs w 0 ::ₘ xs w 2 ::ₘ xs w 1 ::ₘ 0
                rw [Multiset.cons_swap (xs w 1) (xs w 2)])
      · rw [e0, Multiset.cons_swap (w 0 : G) (w 1 : G)] at hbag
        rcases hpair2 _ _ _ _ ((Multiset.cons_inj_right _).mp hbag) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact hxs_exit w (xs w 1) (e1 ▸ f1) (xs w 0) (e0 ▸ f0) (xs w 2) (e2 ▸ f2)
            (by change xs w 0 ::ₘ xs w 1 ::ₘ xs w 2 ::ₘ 0 =
              xs w 1 ::ₘ xs w 0 ::ₘ xs w 2 ::ₘ 0
                rw [Multiset.cons_swap (xs w 0) (xs w 1)])
        · exact hxs_exit w (xs w 2) (e2 ▸ f2) (xs w 0) (e0 ▸ f0) (xs w 1) (e1 ▸ f1)
            (by change xs w 0 ::ₘ xs w 1 ::ₘ xs w 2 ::ₘ 0 =
              xs w 2 ::ₘ xs w 0 ::ₘ xs w 1 ::ₘ 0
                rw [Multiset.cons_swap (xs w 1) (xs w 2), Multiset.cons_swap (xs w 0) (xs w 2)])
      · rw [e0, show (w 0 : G) ::ₘ (w 1 : G) ::ₘ (w 2 : G) ::ₘ 0 =
            (w 2 : G) ::ₘ (w 0 : G) ::ₘ (w 1 : G) ::ₘ 0 by
          rw [Multiset.cons_swap (w 1 : G) (w 2 : G),
            Multiset.cons_swap (w 0 : G) (w 2 : G)]] at hbag
        rcases hpair2 _ _ _ _ ((Multiset.cons_inj_right _).mp hbag) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact hxs_exit w (xs w 1) (e1 ▸ f1) (xs w 2) (e2 ▸ f2) (xs w 0) (e0 ▸ f0)
            (by change xs w 0 ::ₘ xs w 1 ::ₘ xs w 2 ::ₘ 0 =
              xs w 1 ::ₘ xs w 2 ::ₘ xs w 0 ::ₘ 0
                rw [Multiset.cons_swap (xs w 0) (xs w 1), Multiset.cons_swap (xs w 0) (xs w 2)])
        · exact hxs_exit w (xs w 2) (e2 ▸ f2) (xs w 1) (e1 ▸ f1) (xs w 0) (e0 ▸ f0)
            (by change xs w 0 ::ₘ xs w 1 ::ₘ xs w 2 ::ₘ 0 =
              xs w 2 ::ₘ xs w 1 ::ₘ xs w 0 ::ₘ 0
                rw [Multiset.cons_swap (xs w 0) (xs w 1), Multiset.cons_swap (xs w 0) (xs w 2),
                  Multiset.cons_swap (xs w 1) (xs w 2)])
    have hg_err (w : Fin 3 → ↥U_act) (hw : w ∈ bucket j₀) :
        (∑ i : Fin 3, (w i : G)) - (∑ i : Fin 3, (g w i : G)) ∈ (6 : ℕ) • marks := by
      have hxs_err : (∑ i : Fin 3, (xs w i - (g w i : G))) ∈ (3 : ℕ) • marks :=
        sum_fin3_mem_three_nsmul fun i => hdecU (xs w i) (hxs_A w i) (hnotVV w hw i)
      have hid : (∑ i : Fin 3, (w i : G)) - (∑ i : Fin 3, (g w i : G)) =
          (∑ i : Fin 3, (xs w i - (g w i : G))) + -(∑ i : Fin 3, (a_ex (w i) - (w i : G))) := by
        rw [sum_sub_distrib, sum_sub_distrib, hxs_sum w]; abel
      rw [hid, show (6 : ℕ) = 3 + 3 from rfl, add_nsmul]
      exact add_mem_add hxs_err (neg_mem_nsmul_of_symm (fun _ hx =>
        neg_mem_twoPoolBall hx) (ha_err_sum w))
    obtain ⟨U', hU'_sub, S_add, hU'_rate, hS_card, hU'_dom⟩ :=
      absorb_without_matches U_act D₀ S₁ R₀ R₁ hUne (bucket j₀) g hbj_dense hg_diff hg_err
    refine ⟨U', hU'_sub.trans hUact_sub, S_add, ?_, ?_, ?_⟩
    · have hcardU_le : (U_act.card : ℝ) ≤ (U.card : ℝ) := by
        exact_mod_cast card_le_card hUact_sub
      have hright : 0 ≤ 1 - absContractRate := by linarith [absContractRate_le_half]
      exact hU'_rate.trans (mul_le_mul_of_nonneg_left hcardU_le hright)
    · have hcardS_le : (S_add.card : ℝ) ≤ markBudget r V.card U_act.card :=
        hS_card.trans (le_max_left _ _)
      exact hcardS_le.trans (markBudget_mono hr0 le_rfl (card_le_card hUact_sub))
    · intro a ha
      rcases mem_union.mp (hcov_act ha) with hVV | hU
      · exact mem_union_left _ (add_subset_add_left (hF_next_mono S_add) hVV)
      · obtain ⟨u, huA, e, heF, rfl⟩ := mem_add.mp hU
        by_cases hu' : u ∈ U'
        · exact mem_union_right _ (add_mem_add hu' (hF_next_mono S_add heF))
        · obtain ⟨u', hu'm, hdiff⟩ := hU'_dom u (mem_sdiff.mpr ⟨huA, hu'⟩)
          obtain ⟨e₁, he₁, s₁, hs₁, heq⟩ := mem_add.mp hdiff
          have hmem13 : e₁ + e ∈ (13 : ℕ) • marks := by
            rw [show (13 : ℕ) = 12 + 1 from rfl, add_nsmul, one_nsmul]
            exact add_mem_add he₁ heF
          rw [nsmul_twoPoolBall] at hmem13
          obtain ⟨b₀, hb₀, b₁, hb₁, h13eq⟩ := mem_add.mp hmem13
          have htot : u + e = u' + (b₀ + (b₁ + s₁)) := by
            calc u + e = u' + ((u - u') + e) := by abel
              _ = u' + ((e₁ + s₁) + e) := by rw [← heq]
              _ = u' + ((e₁ + e) + s₁) := by abel
              _ = u' + ((b₀ + b₁) + s₁) := by rw [← h13eq]
              _ = u' + (b₀ + (b₁ + s₁)) := by abel
          refine mem_union_right _ ?_
          rw [htot]
          refine add_mem_add hu'm (add_mem_add hb₀ ?_)
          have hb₁' : b₁ ∈ signedBall (13 * R₁) (S₁ ∪ S_add) :=
            signedBall_subset_signedBall subset_union_left hb₁
          have hs₁' : s₁ ∈ signedBall absMarkRad (S₁ ∪ S_add) :=
            signedBall_subset_signedBall subset_union_right
              (signedBall_mono_radius (by rw [absMarkRad_eq]; decide) S_add hs₁)
          exact signedBall_add_mem hb₁' hs₁'
  have contractPairs (hj0 : ¬ (j₀.val = 0)) : contraction := by
    let j := j₀.val
    have hj1 : 1 ≤ j := by omega
    have hj3 : j ≤ 3 := by have := j₀.isLt; omega
    -- For each `w ∈ bucket j₀`, order the `j` VV-slots (`Fin j`) and `3 - j` U-slots (`Fin
    -- (3 - j)`).
    have heq_vv (w : Fin 3 → ↥U_act) (hw : w ∈ bucket j₀) :
        Fintype.card ↥(vvSlots w) = j := by
      rw [Fintype.card_coe]; exact (mem_filter.mp hw).2
    have heq_u (w : Fin 3 → ↥U_act) (hw : w ∈ bucket j₀) :
        Fintype.card ↥(vvSlots w)ᶜ = 3 - j := by
      rw [Fintype.card_coe, card_compl, Fintype.card_fin, (mem_filter.mp hw).2]
    let u_map (w : Fin 3 → ↥U_act) : Fin (3 - j) → ↥U_act :=
      if hw : w ∈ bucket j₀ then
        let eU : ↥(vvSlots w)ᶜ ≃ Fin (3 - j) := Fintype.equivFinOfCardEq (heq_u w hw)
        fun q => decU (xs w (eU.symm q).1)
      else fun _ => ⟨u₀, hu₀⟩
    let f_map (w : Fin 3 → ↥U_act) : Fin j ⊕ Fin j → G :=
      if hw : w ∈ bucket j₀ then
        let eV : ↥(vvSlots w) ≃ Fin j := Fintype.equivFinOfCardEq (heq_vv w hw)
        Sum.elim (fun q => (decVV (xs w (eV.symm q).1)).1)
          (fun q => (decVV (xs w (eV.symm q).1)).2)
      else fun _ => 0
    have hfV : ∀ w ∈ bucket j₀, ∀ p : Fin j ⊕ Fin j, f_map w p ∈ V := by
      intro w hw p
      simp only [f_map, hw, ↓reduceDIte]
      let eV : ↥(vvSlots w) ≃ Fin j := Fintype.equivFinOfCardEq (heq_vv w hw)
      cases p with
      | inl q => exact (hdecVV _ (mem_filter.mp (eV.symm q).2).2).1
      | inr q => exact (hdecVV _ (mem_filter.mp (eV.symm q).2).2).2.1
    have herr_j : ∀ w ∈ bucket j₀,
        (∑ a : Fin 3, (w a : G)) - (∑ q : Fin (3 - j), (u_map w q : G)) -
          (∑ p : Fin j ⊕ Fin j, f_map w p) ∈ (6 : ℕ) • marks := by
      intro w hw
      let eV : ↥(vvSlots w) ≃ Fin j := Fintype.equivFinOfCardEq (heq_vv w hw)
      let eU : ↥(vvSlots w)ᶜ ≃ Fin (3 - j) := Fintype.equivFinOfCardEq (heq_u w hw)
      have hsum_u : (∑ q : Fin (3 - j), (u_map w q : G)) =
          ∑ i ∈ (vvSlots w)ᶜ, (decU (xs w i) : G) := by
        simp only [u_map, hw, ↓reduceDIte]
        exact (Equiv.sum_comp eU.symm (fun i => (decU (xs w i.1) : G))).trans
          (Finset.sum_coe_sort (vvSlots w)ᶜ (fun i => (decU (xs w i) : G)))
      have hsum_f : (∑ p : Fin j ⊕ Fin j, f_map w p) =
          ∑ i ∈ vvSlots w, ((decVV (xs w i)).1 + (decVV (xs w i)).2) := by
        simp only [f_map, hw, ↓reduceDIte, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        rw [← sum_add_distrib]
        exact (Equiv.sum_comp eV.symm
          (fun i => (decVV (xs w i.1)).1 + (decVV (xs w i.1)).2)).trans
          (Finset.sum_coe_sort (vvSlots w)
            (fun i => (decVV (xs w i)).1 + (decVV (xs w i)).2))
      -- Pointwise error on each slot `i : Fin 3` lies in `marks`.
      let slotVal (i : Fin 3) : G :=
        if i ∈ vvSlots w then (decVV (xs w i)).1 + (decVV (xs w i)).2 else (decU (xs w i) : G)
      have hslot_err (i : Fin 3) : xs w i - slotVal i ∈ marks := by
        dsimp [slotVal]
        by_cases hi : i ∈ vvSlots w
        · simp only [hi, ↓reduceIte]
          exact (hdecVV _ (mem_filter.mp hi).2).2.2
        · simp only [hi, ↓reduceIte]
          have hnot : xs w i ∉ (V + V) + marks := fun hm =>
            hi (mem_filter.mpr ⟨mem_univ i, hm⟩)
          exact hdecU (xs w i) (hxs_A w i) hnot
      have hslot_sum : (∑ i : Fin 3, slotVal i) =
          (∑ q : Fin (3 - j), (u_map w q : G)) + (∑ p : Fin j ⊕ Fin j, f_map w p) := by
        rw [hsum_u, hsum_f, ← Finset.sum_compl_add_sum (vvSlots w) slotVal]
        congr 1
        · exact sum_congr rfl fun i hi => by
            have hnot : i ∉ vvSlots w := mem_compl.mp hi
            simp [slotVal, hnot]
        · exact sum_congr rfl fun i hi => by simp [slotVal, hi]
      have hxs_err : (∑ i : Fin 3, (xs w i - slotVal i)) ∈ (3 : ℕ) • marks :=
        sum_fin3_mem_three_nsmul hslot_err
      have hid : (∑ a : Fin 3, (w a : G)) - (∑ q : Fin (3 - j), (u_map w q : G)) -
          (∑ p : Fin j ⊕ Fin j, f_map w p) =
          (∑ i : Fin 3, (xs w i - slotVal i)) + -(∑ i : Fin 3, (a_ex (w i) - (w i : G))) := by
        rw [sum_sub_distrib, sum_sub_distrib, hxs_sum w, hslot_sum]; abel
      rw [hid, show (6 : ℕ) = 3 + 3 from rfl, add_nsmul]
      exact add_mem_add hxs_err (neg_mem_nsmul_of_symm (fun _ hx =>
        neg_mem_twoPoolBall hx) (ha_err_sum w))
    have hbj_dense_r : (1 / 4 : ℝ) * (U_act.card : ℝ) ^ 3 ≤ ((bucket j₀).card : ℝ) := by
      have hcardU_le : (U_act.card : ℝ) ^ 3 ≤ 4 * ((bucket j₀).card :
        ℝ) := by exact_mod_cast hbj_dense
      linarith only [hcardU_le]
    obtain ⟨U', hU'_sub, S_add, hU'_rate, hS_card, hU'_abs⟩ :=
      weak_absorb_jpos_branch V U_act D₀ S₁ R₀ R₁ h0V hUne hr0 hr1 hfloor_act
        j hj1 hj3 (bucket j₀) hbj_dense_r u_map f_map hfV herr_j
    refine ⟨U', hU'_sub.trans hUact_sub, S_add, ?_, ?_, ?_⟩
    · have hcardU_le : (U_act.card : ℝ) ≤ (U.card : ℝ) := by
        exact_mod_cast card_le_card hUact_sub
      have hright : 0 ≤ 1 - absContractRate := by linarith [absContractRate_le_half]
      exact hU'_rate.trans (mul_le_mul_of_nonneg_left hcardU_le hright)
    · exact hS_card.trans (markBudget_mono hr0 le_rfl (card_le_card hUact_sub))
    · intro a ha
      rcases mem_union.mp (hcov_act ha) with hVV | hU
      · exact mem_union_left _ (add_subset_add_left (hF_next_mono S_add) hVV)
      · obtain ⟨u, huA, e, heF, rfl⟩ := mem_add.mp hU
        by_cases hu' : u ∈ U'
        · exact mem_union_right _ (add_mem_add hu' (hF_next_mono S_add heF))
        · have hu_abs := hU'_abs u (mem_sdiff.mpr ⟨huA, hu'⟩)
          obtain ⟨vv, hvv, err, herr, hu_eq⟩ := mem_add.mp hu_abs
          obtain ⟨e6, he6, s45, hs45, rfl⟩ := mem_add.mp herr
          have hmem7 : e6 + e ∈ (7 : ℕ) • marks := by
            rw [show (7 : ℕ) = 6 + 1 from rfl, add_nsmul, one_nsmul]
            exact add_mem_add he6 heF
          rw [nsmul_twoPoolBall] at hmem7
          obtain ⟨b₀, hb₀, b₁, hb₁, h7eq⟩ := mem_add.mp hmem7
          have htot : u + e = vv + (b₀ + (b₁ + s45)) := by
            rw [← hu_eq]
            calc vv + (e6 + s45) + e = vv + ((e6 + e) + s45) := by abel
              _ = vv + ((b₀ + b₁) + s45) := by rw [← h7eq]
              _ = vv + (b₀ + (b₁ + s45)) := by abel
          refine mem_union_left _ ?_
          rw [htot]
          refine add_mem_add hvv (add_mem_add (signedBall_mono_radius (by omega) D₀ hb₀) ?_)
          have hb₁' : b₁ ∈ signedBall (13 * R₁) (S₁ ∪ S_add) :=
            signedBall_subset_signedBall subset_union_left (signedBall_mono_radius (by
              omega) S₁ hb₁)
          have hs45' : s45 ∈ signedBall absMarkRad (S₁ ∪ S_add) :=
            signedBall_subset_signedBall subset_union_right hs45
          exact signedBall_add_mem hb₁' hs45'
  exact Classical.byCases contractSingles contractPairs

/-! ### Multi-round weak-absorption loop (`weak_absorption_loop`) -/

/-- Cyclic orbit witness inside a two-pool linear dilate. -/
def HasCyclicOrbit (A D₀ S₁ : Finset G) (R₀ R₁ : ℕ) : Prop :=
  ∃ x ∈ A - A, x ≠ 0 ∧ ∀ m : ℤ,
    m • x ∈ signedBall (6 * R₀ * (D₀.card + S₁.card)) D₀ +
      signedBall (6 * R₁ * (D₀.card + S₁.card)) S₁

/-- Multi-round weak-absorption loop (`weak_absorption_loop`): Iterates `absorb_weak_letters`
at most `T` times until `|U| ≤ U_stop`, then marks the remaining `≤ U_stop` elements directly
in Pool 1 (`+1` to `R₁`), returning either a cyclic orbit at an intermediate stage or a full
cover `A ⊆ (V + V) + (signedBall R₀' D₀ + signedBall R₁' S₁')`. -/
theorem weak_absorption_loop
    (A V D₀ : Finset G) (h0V : (0 : G) ∈ V) (hU32 : Uniform A 3 2)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {U_stop : ℕ} (hfloor_stop : 24 ≤ absEta r * (U_stop : ℝ))
    (U_cap : ℕ) :
    ∀ (T : ℕ) (U S₁ : Finset G) (R₀ R₁ : ℕ),
      U.card ≤ U_cap →
      (1 - absContractRate) ^ T * (U.card : ℝ) ≤ (U_stop : ℝ) →
      A ⊆ ((V + V) + (signedBall R₀ D₀ + signedBall R₁ S₁)) ∪
        (U + (signedBall R₀ D₀ + signedBall R₁ S₁)) →
      (∃ S₁' R₀' R₁', S₁ ⊆ S₁' ∧
        R₀' ≤ 13 ^ T * R₀ ∧ R₁' ≤ 13 ^ T * (R₁ + 4) ∧
        (S₁'.card : ℝ) ≤ (S₁.card : ℝ) + (T : ℝ) * markBudget r V.card U_cap ∧
        HasCyclicOrbit A D₀ S₁' R₀' R₁') ∨
      (∃ S₁' R₀' R₁', S₁ ⊆ S₁' ∧
        R₀' ≤ 13 ^ T * R₀ ∧ R₁' ≤ 13 ^ T * (R₁ + 4) + 1 ∧
        (S₁'.card : ℝ) ≤ (S₁.card : ℝ) + (T : ℝ) *
          markBudget r V.card U_cap + (U_stop : ℝ) ∧
        A ⊆ (V + V) + (signedBall R₀' D₀ + signedBall R₁' S₁')) := by
  intro T
  induction T with
  | zero =>
    intro U S₁ R₀ R₁ _ hUle hcov
    right
    have hUle_nat : U.card ≤ U_stop := by
      simp only [pow_zero, one_mul] at hUle
      exact_mod_cast hUle
    refine ⟨S₁ ∪ U, R₀, R₁ + 1, subset_union_left, by simp, by omega, ?_, ?_⟩
    · have hcardS₁_le : (S₁ ∪ U).card ≤ S₁.card + U.card := card_union_le S₁ U
      have hcardS₁_le' : ((S₁ ∪ U).card : ℝ) ≤ (S₁.card : ℝ) + (U_stop : ℝ) := by
        exact_mod_cast hcardS₁_le.trans (Nat.add_le_add_left hUle_nat S₁.card)
      simpa using hcardS₁_le'
    · intro a ha
      rcases mem_union.mp (hcov ha) with hVV | hU
      · exact add_subset_add_left
          (twoPoolBall_mono Subset.rfl subset_union_left le_rfl (by omega)) hVV
      · obtain ⟨u, huU, e, heF, rfl⟩ := mem_add.mp hU
        obtain ⟨b₀, hb₀, b₁, hb₁, rfl⟩ := mem_add.mp heF
        have h0VV : (0 : G) ∈ V + V := by simpa using add_mem_add h0V h0V
        have hu1 : u ∈ signedBall 1 (S₁ ∪ U) := mem_signedBall_one (mem_union_right _ huU)
        have hb₁' : b₁ ∈ signedBall R₁ (S₁ ∪ U) :=
          signedBall_subset_signedBall subset_union_left hb₁
        have hmem : b₁ + u ∈ signedBall (R₁ + 1) (S₁ ∪ U) := signedBall_add_mem hb₁' hu1
        rw [show u + (b₀ + b₁) = 0 + (b₀ + (b₁ + u)) by abel]
        exact add_mem_add h0VV (add_mem_add hb₀ hmem)
  | succ T ih =>
    intro U S₁ R₀ R₁ hUcap hUdec hcov
    by_cases hdone : U.card ≤ U_stop
    · -- Already below `U_stop`: mark all of `U` directly into Pool 1.
      right
      refine ⟨S₁ ∪ U, R₀, R₁ + 1, subset_union_left,
        Nat.le_mul_of_pos_left R₀ (pow_pos (by decide) _), ?_, ?_, ?_⟩
      · have hpow1 : 1 ≤ 13 ^ (T + 1) := Nat.one_le_pow _ _ (by decide)
        nlinarith only [hpow1]
      · have hcardS₁_le : ((S₁ ∪ U).card : ℝ) ≤ (S₁.card : ℝ) + (U_stop : ℝ) := by
          exact_mod_cast (card_union_le S₁ U).trans (Nat.add_le_add_left hdone S₁.card)
        have hcardT_nn : 0 ≤ ((T + 1 : ℕ) : ℝ) * markBudget r V.card U_cap :=
          mul_nonneg (Nat.cast_nonneg _) (markBudget_nonneg _ _)
        linarith only [hcardS₁_le, hcardT_nn]
      · intro a ha
        rcases mem_union.mp (hcov ha) with hVV | hU
        · exact add_subset_add_left
            (twoPoolBall_mono Subset.rfl subset_union_left le_rfl (by omega)) hVV
        · obtain ⟨u, huU, e, heF, rfl⟩ := mem_add.mp hU
          obtain ⟨b₀, hb₀, b₁, hb₁, rfl⟩ := mem_add.mp heF
          have h0VV : (0 : G) ∈ V + V := by simpa using add_mem_add h0V h0V
          have hu1 : u ∈ signedBall 1 (S₁ ∪ U) := mem_signedBall_one (mem_union_right _ huU)
          have hb₁' : b₁ ∈ signedBall R₁ (S₁ ∪ U) :=
            signedBall_subset_signedBall subset_union_left hb₁
          rw [show u + (b₀ + b₁) = 0 + (b₀ + (b₁ + u)) by abel]
          exact add_mem_add h0VV (add_mem_add hb₀ (signedBall_add_mem hb₁' hu1))
    · -- Active step: `U_stop < U.card`, so `24 ≤ absEta r * U.card`.
      have hfloor_U : 24 ≤ absEta r * (U.card : ℝ) := by
        have hlt : (U_stop : ℝ) ≤ (U.card : ℝ) := by
          exact_mod_cast (by omega : U_stop ≤ U.card)
        exact hfloor_stop.trans (mul_le_mul_of_nonneg_left hlt (absEta_pos hr0).le)
      rcases absorb_weak_letters A V U D₀ S₁ R₀ R₁ h0V hU32 hcov hr0 hr1 hfloor_U with
        horb | ⟨U', hU'_sub, S_add, hU'_rate, hSadd_card, hcov'⟩
      · left
        refine ⟨S₁, R₀, R₁, Subset.rfl,
          Nat.le_mul_of_pos_left R₀ (pow_pos (by decide) _), ?_, ?_, horb⟩
        · have hpow1 : 1 ≤ 13 ^ (T + 1) := Nat.one_le_pow _ _ (by decide)
          nlinarith only [hpow1]
        · have hcardT_nn : 0 ≤ ((T + 1 : ℕ) : ℝ) * markBudget r V.card U_cap :=
            mul_nonneg (Nat.cast_nonneg _) (markBudget_nonneg _ _)
          linarith only [hcardT_nn]
      · have hU'cap : U'.card ≤ U_cap := (card_le_card hU'_sub).trans hUcap
        have hU'dec : (1 - absContractRate) ^ T * (U'.card : ℝ) ≤ (U_stop : ℝ) := by
          have hnn : 0 ≤ 1 - absContractRate := by linarith [absContractRate_le_half]
          calc
            (1 - absContractRate) ^ T * (U'.card : ℝ)
                ≤ (1 - absContractRate) ^ T * ((1 - absContractRate) * (U.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hU'_rate (pow_nonneg hnn T)
            _ = (1 - absContractRate) ^ (T + 1) * (U.card : ℝ) := by rw [pow_succ]; ring
            _ ≤ (U_stop : ℝ) := hUdec
        have hS1_card :
            ((S₁ ∪ S_add).card : ℝ) ≤ (S₁.card : ℝ) +
              markBudget r V.card U_cap := by
          have hcardS₁_le : ((S₁ ∪ S_add).card : ℝ) ≤ (S₁.card : ℝ) +
            (S_add.card : ℝ) := by
            exact_mod_cast card_union_le S₁ S_add
          have hcard := hSadd_card.trans (markBudget_mono hr0 le_rfl hUcap)
          linarith only [hcardS₁_le, hcard]
        have hR0_eq : 13 ^ T * (13 * R₀) = 13 ^ (T + 1) * R₀ := by rw [pow_succ]; ring
        have hR1_le : 13 ^ T * (13 * R₁ + absMarkRad + 4) ≤ 13 ^ (T + 1) * (R₁ + 4) := by
          have : 13 * R₁ + absMarkRad + 4 ≤ 13 * (R₁ + 4) := by rw [absMarkRad_eq]; omega
          calc 13 ^ T * (13 * R₁ + absMarkRad + 4) ≤ 13 ^ T * (13 * (R₁ + 4)) :=
                Nat.mul_le_mul_left (13 ^ T) this
            _ = 13 ^ (T + 1) * (R₁ + 4) := by rw [pow_succ]; ring
        rcases ih U' (S₁ ∪ S_add) (13 * R₀) (13 * R₁ + absMarkRad) hU'cap hU'dec hcov' with
          ⟨S₁', R₀', R₁', hsub', hR₀', hR₁', hSc', horb'⟩ |
          ⟨S₁', R₀', R₁', hsub', hR₀', hR₁', hSc', hcov_end⟩
        · left
          refine ⟨S₁', R₀', R₁', subset_union_left.trans hsub',
            hR₀'.trans_eq hR0_eq, hR₁'.trans hR1_le, ?_, horb'⟩
          have hTcast : ((T + 1 : ℕ) : ℝ) * markBudget r V.card U_cap =
              (T : ℝ) * markBudget r V.card U_cap + markBudget r V.card U_cap := by
            push_cast; ring
          linarith only [hSc', hS1_card, hTcast]
        · right
          refine ⟨S₁', R₀', R₁', subset_union_left.trans hsub',
            hR₀'.trans_eq hR0_eq, hR₁'.trans (Nat.add_le_add_right hR1_le 1), ?_, hcov_end⟩
          have hTcast : ((T + 1 : ℕ) : ℝ) * markBudget r V.card U_cap =
              (T : ℝ) * markBudget r V.card U_cap + markBudget r V.card U_cap := by
            push_cast; ring
          linarith only [hSc', hS1_card, hTcast]

end

end

end TripleSums
