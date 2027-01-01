/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.SignedSums
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
In Section 3 a rational score allows three fibres to be left simultaneously. We derive the exit
criterion and construct a chain of stabilized clusters.
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section

/-! ### Rational scores and simultaneous triple exits -/

section RationalScore

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Evaluation of a two-pool integer coordinate vector `w : ↥D₀ ⊕ ↥D₁ → ℤ` in `G`. -/
private def twoPoolVal (D₀ D₁ : Finset G) (w : ↥D₀ ⊕ ↥D₁ → ℤ) : G :=
  (∑ d : ↥D₀, w (.inl d) • d.1) + (∑ d : ↥D₁, w (.inr d) • d.1)

omit [DecidableEq G] in
private lemma twoPoolVal_add (D₀ D₁ : Finset G) (w₁ w₂ : ↥D₀ ⊕ ↥D₁ → ℤ) :
    twoPoolVal D₀ D₁ (w₁ + w₂) = twoPoolVal D₀ D₁ w₁ + twoPoolVal D₀ D₁ w₂ := by
  simp only [twoPoolVal, Pi.add_apply, add_zsmul, sum_add_distrib]
  abel

omit [DecidableEq G] in
private lemma twoPoolVal_zsmul (D₀ D₁ : Finset G) (z : ℤ) (w : ↥D₀ ⊕ ↥D₁ → ℤ) :
    twoPoolVal D₀ D₁ (z • w) = z • twoPoolVal D₀ D₁ w := by
  simp only [twoPoolVal, Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, mul_zsmul]

private def twoPoolShort (D₀ D₁ : Finset G) (L₀ L₁ : ℕ) (w : ↥D₀ ⊕ ↥D₁ →
    ℤ) : Prop :=
  (∑ d : ↥D₀, (w (.inl d)).natAbs) ≤ L₀ ∧ (∑ d : ↥D₁,
    (w (.inr d)).natAbs) ≤ L₁

private lemma exists_twoPool_coords {D₀ D₁ : Finset G} {L₀ L₁ : ℕ} {x : G}
    (hx : x ∈ signedBall L₀ D₀ + signedBall L₁ D₁) :
    ∃ w : ↥D₀ ⊕ ↥D₁ → ℤ, twoPoolShort D₀ D₁ L₀ L₁ w ∧
      twoPoolVal D₀ D₁ w = x := by
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := mem_add.mp hx
  obtain ⟨c₀, hc₀, rfl⟩ := exists_int_coords_of_mem_signedBall hx₀
  obtain ⟨c₁, hc₁, rfl⟩ := exists_int_coords_of_mem_signedBall hx₁
  exact ⟨Sum.elim c₀ c₁, ⟨hc₀, hc₁⟩, rfl⟩

private lemma twoPoolVal_mem_ball {D₀ D₁ : Finset G} {L₀ L₁ :
    ℕ} {w : ↥D₀ ⊕ ↥D₁ → ℤ}
    (hw : twoPoolShort D₀ D₁ L₀ L₁ w) :
    twoPoolVal D₀ D₁ w ∈ signedBall L₀ D₀ + signedBall L₁ D₁ :=
  add_mem_add (sum_zsmul_mem_signedBall (fun d => w (.inl d)) hw.1)
    (sum_zsmul_mem_signedBall (fun d => w (.inr d)) hw.2)

/-- Avoiding a finite set of vectors outside a `ℚ`-subspace with a single linear functional. -/
private lemma exists_linear_sep_finset {ι : Type*}
    (V : Submodule ℚ (ι → ℚ)) (B : Finset (ι → ℚ)) (hB : ∀ v ∈ B, v ∉ V) :
    ∃ φ : (ι → ℚ) →ₗ[ℚ] ℚ, (∀ x ∈ V, φ x = 0) ∧ ∀ v ∈ B, φ v ≠ 0 := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert v S hvS ih =>
    obtain ⟨φ, hφV, hφS⟩ := ih fun u hu => hB u (mem_insert_of_mem hu)
    have hv_notV : v ∉ V := hB v (mem_insert_self v S)
    -- Construct `ψ` vanishing on `V` with `ψ v ≠ 0` via a basis of `(ι → ℚ) ⧸ V`.
    let qv : (ι → ℚ) ⧸ V := Submodule.Quotient.mk v
    have hqv_ne : qv ≠ 0 := by
      intro hzero
      exact hv_notV ((Submodule.Quotient.mk_eq_zero V).mp hzero)
    let b := Module.Basis.ofVectorSpace ℚ ((ι → ℚ) ⧸ V)
    have hex_i : ∃ i, b.repr qv i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hqv_ne
      apply b.repr.injective
      ext i
      simpa using hall i
    obtain ⟨i₀, hi₀⟩ := hex_i
    let ψq : ((ι → ℚ) ⧸ V) →ₗ[ℚ] ℚ := b.coord i₀
    let ψ : (ι → ℚ) →ₗ[ℚ] ℚ := ψq.comp V.mkQ
    have hψV : ∀ x ∈ V, ψ x = 0 := fun x hx => by
      simp [ψ, (Submodule.Quotient.mk_eq_zero V).mpr hx]
    have hψv : ψ v ≠ 0 := hi₀
    -- Pick a rational `t : ℚ` avoiding the at most `S.card + 1` roots of `φ u + t * ψ u = 0`.
    let bad : Finset ℚ := (insert v S).image fun u => -(φ u) / ψ u
    have hbad_le : bad.card ≤ S.card + 1 :=
      card_image_le.trans (card_insert_le v S)
    let cand : Finset ℚ := (Finset.range (S.card + 2)).image fun k : ℕ => (k : ℚ)
    have hcand_card : cand.card = S.card + 2 := by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
    have hne : (cand \ bad).Nonempty := by
      apply card_pos.mp
      have hsum := card_sdiff_add_card_inter cand bad
      have hinter : (cand ∩ bad).card ≤ bad.card := card_le_card inter_subset_right
      omega
    obtain ⟨t, ht⟩ := hne
    have ht_not_bad : t ∉ bad := (mem_sdiff.mp ht).2
    refine ⟨φ + t • ψ, fun x hx => by simp [hφV x hx, hψV x hx], fun u hu => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hψu : ψ u = 0
    · rw [hψu, mul_zero, add_zero]
      rcases mem_insert.mp hu with rfl | huS
      · exact (hψv hψu).elim
      · exact hφS u huS
    · intro hzero
      apply ht_not_bad
      refine mem_image.mpr ⟨u, hu, ?_⟩
      field_simp [hψu]
      linarith

/-- Minimal spanning finite subset of a set `R` inside `ι → ℚ` has size at most `Fintype.card
ι`. -/
private lemma exists_small_span_finset {ι : Type*} [Fintype ι]
    (R : Set (ι → ℚ)) {x : ι → ℚ} (hx : x ∈ Submodule.span ℚ R) :
    ∃ S : Finset (ι → ℚ), (↑S : Set (ι → ℚ)) ⊆ R ∧
      S.card ≤ Fintype.card ι ∧ x ∈ Submodule.span ℚ (↑S : Set (ι → ℚ)) := by
  classical
  rw [Submodule.mem_span_iff_exists_finset_subset] at hx
  obtain ⟨f, S₀, hS₀R, hf⟩ := hx
  let P (n : ℕ) : Prop := ∃ S : Finset (ι → ℚ), S.card = n ∧
    (↑S : Set (ι → ℚ)) ⊆ R ∧ x ∈ Submodule.span ℚ (↑S : Set (ι → ℚ))
  have hex : ∃ n, P n := ⟨S₀.card, S₀, rfl, hS₀R, by
    rw [← hf.2]
    exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (Submodule.subset_span hu)⟩
  obtain ⟨S, hScard, hSR, hxS⟩ := Nat.find_spec hex
  have hli : LinearIndependent ℚ (fun u : ↥S => (u : ι → ℚ)) := by
    rw [linearIndependent_iff']
    intro t g hsum u hu
    by_contra hgu
    -- Express `u` in terms of `S.erase u`, contradicting minimality of `S.card`.
    have hu_in_er : (u : ι → ℚ) ∈ Submodule.span ℚ (↑(S.erase u.1) : Set (ι →
      ℚ)) := by
      have ht_mem : g u • (u : ι → ℚ) = -(∑ v ∈ t.erase u, g v • (v : ι →
        ℚ)) := by
        have := Finset.add_sum_erase t (fun v : ↥S => g v • (v : ι → ℚ)) hu
        rw [hsum] at this
        exact eq_neg_of_add_eq_zero_left this
      have ht_mem' : (u : ι → ℚ) = (g u)⁻¹ • (-(∑ v ∈ t.erase u,
        g v • (v : ι → ℚ))) := by
        rw [← ht_mem, inv_smul_smul₀ hgu]
      have hmem_sum : -(∑ v ∈ t.erase u, g v • (v : ι → ℚ)) ∈
          Submodule.span ℚ (↑(S.erase u.1) : Set (ι → ℚ)) := by
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun v hv => ?_)
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        have hv_ne : v.1 ≠ u.1 := fun h => (mem_erase.mp hv).1 (Subtype.ext h)
        exact mem_coe.mpr (mem_erase.mpr ⟨hv_ne, v.2⟩)
      have hu_mem : (g u)⁻¹ • (-(∑ v ∈ t.erase u, g v • (v : ι → ℚ))) ∈
          Submodule.span ℚ (↑(S.erase u.1) : Set (ι → ℚ)) :=
            Submodule.smul_mem _ _ hmem_sum
      exact Eq.mp (congrArg (fun x => x ∈ Submodule.span ℚ (↑(S.erase u.1) : Set (ι →
        ℚ))) ht_mem'.symm)
        hu_mem
    have hspan_le : Submodule.span ℚ (↑S : Set (ι → ℚ)) ≤
        Submodule.span ℚ (↑(S.erase u.1) : Set (ι → ℚ)) := by
      rw [Submodule.span_le]
      intro y hy
      by_cases hyu : y = u.1
      · exact hyu ▸ hu_in_er
      · exact Submodule.subset_span (mem_coe.mpr (mem_erase.mpr ⟨hyu, mem_coe.mp hy⟩))
    have hlt : (S.erase u.1).card < Nat.find hex := by
      rw [card_erase_of_mem u.2, hScard]
      have : 0 < S.card := card_pos.mpr ⟨u.1, u.2⟩
      omega
    exact Nat.find_min hex hlt ⟨S.erase u.1, rfl,
      (coe_subset.mpr (erase_subset _ _)).trans hSR, hspan_le hxS⟩
  have hle_finrank : S.card ≤ Fintype.card ι := by
    have hcard := LinearIndependent.fintype_card_le_finrank hli
    rw [Fintype.card_coe, Module.finrank_pi] at hcard
    exact hcard
  exact ⟨S, hSR, hle_finrank, hxS⟩

/-- Two-pool rational-score dichotomy. For any finite subsets `A, D₀, D₁ ⊆ G` (`A.Nonempty`)
and radii `L₀, L₁ : ℕ`, letting `F = signedBall L₀ D₀ + signedBall L₁ D₁` and `q =
  |D₀| +
|D₁|`: either some nonzero `g₀ ∈ A - A` has its entire cyclic subgroup `ℤ • g₀` inside
`signedBall (3 * L₀ * q) D₀ + signedBall (3 * L₁ * q) D₁`,
  or there exists a rational score `f
: G → ℚ` distinguishing nonzero differences of `A` in `F` and preserving every 3-term zero sum
`x + y + z = 0` in `F`. -/
theorem two_pool_rational_score_dichotomy {G : Type} [AddCommGroup G] [DecidableEq G]
    (A D₀ D₁ : Finset G) (L₀ L₁ : ℕ) :
    let F := signedBall L₀ D₀ + signedBall L₁ D₁
    let q := D₀.card + D₁.card
    (∃ g₀ ∈ A - A, g₀ ≠ 0 ∧
      ∀ z : ℤ, z • g₀ ∈ signedBall (3 * L₀ * q) D₀ +
        signedBall (3 * L₁ * q) D₁) ∨
    (∃ f : G → ℚ,
      (∀ x ∈ F, x ∈ A - A → (f x = 0 ↔ x = 0)) ∧
      (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y + z = 0 → f x + f y + f z = 0)) := by
  classical
  intro F q
  let Idx := ↥D₀ ⊕ ↥D₁
  have hcardIdx : Fintype.card Idx = q := by simp [Idx, q]
  let castQ (w : Idx → ℤ) : Idx → ℚ := fun i => (w i : ℚ)
  let Rel : Set (Idx → ℤ) := {w | twoPoolShort D₀ D₁ (3 * L₀) (3 * L₁) w ∧
    twoPoolVal D₀ D₁ w = 0}
  let V_R : Submodule ℚ (Idx → ℚ) := Submodule.span ℚ (castQ '' Rel)
  by_cases horbit : ∃ w : Idx → ℤ, twoPoolShort D₀ D₁ (3 * L₀) (3 * L₁) w ∧
      twoPoolVal D₀ D₁ w ∈ A - A ∧ twoPoolVal D₀ D₁ w ≠ 0 ∧ castQ w ∈ V_R
  · left
    obtain ⟨w, _, hwA, hw0, hwV⟩ := horbit
    obtain ⟨S_q, hS_sub, hS_card, hw_span⟩ := exists_small_span_finset (castQ '' Rel) hwV
    have hpick (r : ↥S_q) : ∃ u ∈ Rel, castQ u = r.1 := hS_sub r.2
    choose u huRel huEq using hpick
    rw [Submodule.mem_span_finset] at hw_span
    obtain ⟨α, hα_eq⟩ := hw_span
    refine ⟨twoPoolVal D₀ D₁ w, hwA, hw0, fun z => ?_⟩
    -- Define `c_z = z • w - ∑ r : S_q, ⌊z * α r⌋ • u r`.
    let c_z : Idx → ℤ := fun i => z * w i - ∑ r : ↥S_q, ⌊(z : ℚ) * α r.1⌋ * u r i
    have hval_cz : twoPoolVal D₀ D₁ c_z = z • twoPoolVal D₀ D₁ w := by
      have hc_eq : c_z = z • w - ∑ r : ↥S_q, ⌊(z : ℚ) * α r.1⌋ • u r := by
        funext i; simp [c_z]
      have hsum0 : twoPoolVal D₀ D₁ (∑ r : ↥S_q, ⌊(z : ℚ) * α r.1⌋ • u r) = 0 := by
        have hadd : ∀ T : Finset ↥S_q,
            twoPoolVal D₀ D₁ (∑ r ∈ T, ⌊(z : ℚ) * α r.1⌋ • u r) =
              ∑ r ∈ T, ⌊(z : ℚ) * α r.1⌋ • twoPoolVal D₀ D₁ (u r) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp [twoPoolVal]
          | @insert r T hr ih =>
            rw [sum_insert hr, sum_insert hr, twoPoolVal_add, twoPoolVal_zsmul, ih]
        rw [hadd]
        exact sum_eq_zero fun r _ => by rw [(huRel r).2, smul_zero]
      have hsub : twoPoolVal D₀ D₁ (z • w - ∑ r : ↥S_q,
        ⌊(z : ℚ) * α r.1⌋ • u r) =
          twoPoolVal D₀ D₁ (z • w) - twoPoolVal D₀ D₁ (∑ r : ↥S_q,
            ⌊(z : ℚ) * α r.1⌋ • u r) := by
        have := twoPoolVal_add D₀ D₁ (z • w - ∑ r : ↥S_q,
          ⌊(z : ℚ) * α r.1⌋ • u r)
          (∑ r : ↥S_q, ⌊(z : ℚ) * α r.1⌋ • u r)
        rw [sub_add_cancel] at this
        exact eq_sub_of_add_eq this.symm
      rw [hc_eq, hsub, twoPoolVal_zsmul, hsum0, sub_zero]
    -- Bound each coordinate `|c_z i| ≤ ∑ r : S_q, |u r i|` using `0 ≤ Int.fract (z * α
    -- r) < 1`.
    have hcoord_le (i : Idx) : (c_z i).natAbs ≤ ∑ r : ↥S_q, (u r i).natAbs := by
      have hq_eq : (c_z i : ℚ) = ∑ r : ↥S_q,
        Int.fract ((z : ℚ) * α r.1) * (u r i : ℚ) := by
        have hwi : (w i : ℚ) = ∑ r : ↥S_q, α r.1 * (u r i : ℚ) := by
          have := congrFun hα_eq.2.symm i
          simp only [castQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
          rw [this, ← Finset.sum_attach S_q (fun r => α r * r i)]
          exact sum_congr rfl fun r _ => by rw [← huEq r]
        simp only [c_z, Int.cast_sub, Int.cast_mul, Int.cast_sum, hwi, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun r _ => ?_
        rw [Int.fract, sub_mul]
        ring
      have habs_q : |(c_z i : ℚ)| ≤ ∑ r : ↥S_q, |(u r i : ℚ)| := by
        rw [hq_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
        rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
      have hnat_abs (a : ℤ) : ((a.natAbs : ℕ) : ℚ) = |(a : ℚ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have habs_nat : ((c_z i).natAbs : ℚ) ≤ ((∑ r : ↥S_q,
        (u r i).natAbs : ℕ) : ℚ) := by
        rw [hnat_abs, Nat.cast_sum]
        exact habs_q.trans_eq (sum_congr rfl fun r _ => (hnat_abs (u r i)).symm)
      exact_mod_cast habs_nat
    have hshort : twoPoolShort D₀ D₁ (3 * L₀ * q) (3 * L₁ * q) c_z := by
      rw [hcardIdx] at hS_card
      constructor
      · calc
          ∑ d : ↥D₀, (c_z (.inl d)).natAbs
              ≤ ∑ d : ↥D₀, ∑ r : ↥S_q, (u r (.inl d)).natAbs :=
            sum_le_sum fun d _ => hcoord_le (.inl d)
          _ = ∑ r : ↥S_q, ∑ d : ↥D₀, (u r (.inl d)).natAbs := Finset.sum_comm
          _ ≤ ∑ _r : ↥S_q, 3 * L₀ := sum_le_sum fun r _ => (huRel r).1.1
          _ = S_q.card * (3 * L₀) := by simp
          _ ≤ q * (3 * L₀) := Nat.mul_le_mul_right _ hS_card
          _ = 3 * L₀ * q := by ring
      · calc
          ∑ d : ↥D₁, (c_z (.inr d)).natAbs
              ≤ ∑ d : ↥D₁, ∑ r : ↥S_q, (u r (.inr d)).natAbs :=
            sum_le_sum fun d _ => hcoord_le (.inr d)
          _ = ∑ r : ↥S_q, ∑ d : ↥D₁, (u r (.inr d)).natAbs := Finset.sum_comm
          _ ≤ ∑ _r : ↥S_q, 3 * L₁ := sum_le_sum fun r _ => (huRel r).1.2
          _ = S_q.card * (3 * L₁) := by simp
          _ ≤ q * (3 * L₁) := Nat.mul_le_mul_right _ hS_card
          _ = 3 * L₁ * q := by ring
    rw [← hval_cz]
    exact twoPoolVal_mem_ball hshort
  · right
    push Not at horbit
    -- Finite box of all short vectors of radius `(3 * L₀, 3 * L₁)`.
    let M : ℕ := 3 * L₀ + 3 * L₁
    let box : Finset (Idx → ℤ) := Fintype.piFinset fun _ : Idx =>
      Finset.Icc (-(M : ℤ)) (M : ℤ)
    have hmem_box {w : Idx → ℤ} (hw : twoPoolShort D₀ D₁ (3 *
      L₀) (3 * L₁) w) : w ∈ box := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      cases i with
      | inl d =>
        have hw_le : (w (.inl d)).natAbs ≤ 3 * L₀ :=
          (single_le_sum (f := fun d' : ↥D₀ => (w (.inl d')).natAbs)
            (fun _ _ => Nat.zero_le _) (mem_univ d)).trans hw.1
        omega
      | inr d =>
        have hw_le : (w (.inr d)).natAbs ≤ 3 * L₁ :=
          (single_le_sum (f := fun d' : ↥D₁ => (w (.inr d')).natAbs)
            (fun _ _ => Nat.zero_le _) (mem_univ d)).trans hw.2
        omega
    let Bad : Finset (Idx → ℚ) :=
      (box.filter fun w => twoPoolShort D₀ D₁ (3 * L₀) (3 * L₁) w ∧
        twoPoolVal D₀ D₁ w ∈ A - A ∧ twoPoolVal D₀ D₁ w ≠ 0).image castQ
    obtain ⟨φ, hφV, hφBad⟩ := exists_linear_sep_finset V_R Bad (fun v hv => by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      obtain ⟨_, hs, hA', hsubset_span_zero⟩ := mem_filter.mp hw
      exact horbit w hs hA' hsubset_span_zero)
    -- Choose a short representative `w_of x` for each `x ∈ F`.
    have hrep (x : G) : ∃ w : Idx → ℤ, twoPoolShort D₀ D₁ L₀ L₁ w ∧
        (x ∈ F → twoPoolVal D₀ D₁ w = x) := by
      by_cases hx : x ∈ F
      · obtain ⟨w, hs, he⟩ := exists_twoPool_coords hx
        exact ⟨w, hs, fun _ => he⟩
      · exact ⟨0, ⟨by simp, by simp⟩, fun h => (hx h).elim⟩
    choose w_of hw_short hw_val using hrep
    refine ⟨fun x => φ (castQ (w_of x)), ?_, ?_⟩
    · intro x hxF hxA
      have hsh3 : twoPoolShort D₀ D₁ (3 * L₀) (3 * L₁) (w_of x) :=
        ⟨(hw_short x).1.trans (by omega), (hw_short x).2.trans (by omega)⟩
      constructor
      · intro hφ0
        by_contra hx0
        have hmemBad : castQ (w_of x) ∈ Bad := by
          refine mem_image.mpr ⟨w_of x, mem_filter.mpr ⟨hmem_box hsh3, hsh3, ?_, ?_⟩, rfl⟩
          · rwa [hw_val x hxF]
          · rwa [hw_val x hxF]
        exact hφBad _ hmemBad hφ0
      · rintro rfl
        have hrel : w_of 0 ∈ Rel := ⟨hsh3, hw_val 0 hxF⟩
        exact hφV _ (Submodule.subset_span ⟨w_of 0, hrel, rfl⟩)
    · intro x hx y hy z hz hxyz
      have hsum_short : twoPoolShort D₀ D₁ (3 * L₀) (3 * L₁) (w_of x +
        w_of y + w_of z) := by
        have htri (a b c : ℤ) : (a + b + c).natAbs ≤ a.natAbs + b.natAbs + c.natAbs := by omega
        constructor
        · calc
            ∑ d : ↥D₀, (w_of x (.inl d) + w_of y (.inl d) + w_of z (.inl d)).natAbs
                ≤ ∑ d : ↥D₀, ((w_of x (.inl d)).natAbs + (w_of y (.inl d)).natAbs +
                    (w_of z (.inl d)).natAbs) := sum_le_sum fun d _ => htri _ _ _
            _ = (∑ d : ↥D₀, (w_of x (.inl d)).natAbs) + (∑ d : ↥D₀,
              (w_of y (.inl d)).natAbs) +
                  (∑ d : ↥D₀, (w_of z (.inl d)).natAbs) := by simp [sum_add_distrib]
            _ ≤ L₀ + L₀ + L₀ :=
              Nat.add_le_add (Nat.add_le_add (hw_short x).1 (hw_short y).1) (hw_short z).1
            _ = 3 * L₀ := by ring
        · calc
            ∑ d : ↥D₁, (w_of x (.inr d) + w_of y (.inr d) + w_of z (.inr d)).natAbs
                ≤ ∑ d : ↥D₁, ((w_of x (.inr d)).natAbs + (w_of y (.inr d)).natAbs +
                    (w_of z (.inr d)).natAbs) := sum_le_sum fun d _ => htri _ _ _
            _ = (∑ d : ↥D₁, (w_of x (.inr d)).natAbs) + (∑ d : ↥D₁,
              (w_of y (.inr d)).natAbs) +
                  (∑ d : ↥D₁, (w_of z (.inr d)).natAbs) := by simp [sum_add_distrib]
            _ ≤ L₁ + L₁ + L₁ :=
              Nat.add_le_add (Nat.add_le_add (hw_short x).2 (hw_short y).2) (hw_short z).2
            _ = 3 * L₁ := by ring
      have hsum_val : twoPoolVal D₀ D₁ (w_of x + w_of y + w_of z) = 0 := by
        rw [twoPoolVal_add, twoPoolVal_add, hw_val x hx, hw_val y hy, hw_val z hz, hxyz]
      have hrel : w_of x + w_of y + w_of z ∈ Rel := ⟨hsum_short, hsum_val⟩
      have hcast_add : castQ (w_of x + w_of y + w_of z) =
          castQ (w_of x) + castQ (w_of y) + castQ (w_of z) := by
        funext i; simp [castQ]
      have hφVSpec := hφV _ (Submodule.subset_span ⟨w_of x + w_of y + w_of z, hrel, rfl⟩)
      rw [hcast_add, map_add, map_add] at hφVSpec
      exact hφVSpec

/-- Part 2: Simultaneous triple exits from a rational score. Given a rational score `f : G → ℚ`
on `F`, any family of nonempty fibres `U : I → Finset G` inside `A` with `U i - U i ⊆ F` admits
a simultaneous selection `a i ∈ U i` such that for every `(i, j, k)`, every second
representation of `a i + a j + a k` in `A` leaves `(U i, U j, U k)`. -/
theorem simultaneous_exits_of_score {I : Type*} {A F : Finset G} (h0F : (0 : G) ∈ F)
    (hU32 : Uniform A 3 2) {f : G → ℚ}
    (hsep : ∀ x ∈ F, x ∈ A - A → (f x = 0 ↔ x = 0))
    (htri : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y + z = 0 → f x + f y + f z = 0)
    (U : I → Finset G) (hsub : ∀ i, U i ⊆ A) (hne : ∀ i, (U i).Nonempty)
    (hdiam : ∀ i, U i - U i ⊆ F) :
    ∃ a : I → G, (∀ i, a i ∈ U i) ∧
      ∀ i j k : I, ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A,
        x₁ + x₂ + x₃ = a i + a j + a k ∧
        ∀ u₁ ∈ U i, ∀ u₂ ∈ U j, ∀ u₃ ∈ U k, ({x₁, x₂,
          x₃} : Multiset G) ≠ {u₁, u₂, u₃} := by
  have hmax (i : I) : ∃ x ∈ U i, ∀ u ∈ U i, 0 ≤ f (x - u) := by
    obtain ⟨b, hb⟩ := hne i
    obtain ⟨x, hx, hbest⟩ := (U i).exists_max_image (fun u => f (u - b)) ⟨b, hb⟩
    refine ⟨x, hx, fun u hu => ?_⟩
    have hf_eq : f 0 = 0 :=
      (hsep 0 h0F (mem_sub.mpr ⟨b, hsub i hb, b, hsub i hb, sub_self b⟩)).mpr rfl
    have hopp := htri _ (hdiam i (sub_mem_sub hx hb)) _ (hdiam i
      (sub_mem_sub hb hx)) _ h0F (by abel)
    have hcyc := htri _ (hdiam i (sub_mem_sub hx hu)) _ (hdiam i (sub_mem_sub hu hb)) _
      (hdiam i (sub_mem_sub hb hx)) (by abel)
    have hle : f (u - b) ≤ f (x - b) := hbest u hu
    linarith
  choose a haU hatop using hmax
  refine ⟨a, haU, fun i j k => ?_⟩
  have huniq : ∀ u₁ ∈ U i, ∀ u₂ ∈ U j, ∀ u₃ ∈ U k,
      u₁ + u₂ + u₃ = a i + a j + a k → u₁ = a i ∧ u₂ = a j ∧ u₃ = a k := by
    intro u₁ hu₁ u₂ hu₂ u₃ hu₃ hsum
    have hsum0 := htri _ (hdiam i (sub_mem_sub (haU i) hu₁)) _
      (hdiam j (sub_mem_sub (haU j) hu₂)) _ (hdiam k (sub_mem_sub (haU k) hu₃)) (by
        rw [show a i - u₁ + (a j - u₂) + (a k - u₃) = (a i + a j +
          a k) - (u₁ + u₂ + u₃) by abel,
          hsum, sub_self])
    have hatopSpec := hatop i u₁ hu₁
    have hatopSpec' := hatop j u₂ hu₂
    have hatopSpec'' := hatop k u₃ hu₃
    have hrig (l : I) (u : G) (hu : u ∈ U l) (hf0 : f (a l - u) = 0) : u = a l :=
      (sub_eq_zero.mp ((hsep _ (hdiam l (sub_mem_sub (haU l) hu))
        (sub_mem_sub (hsub l (haU l)) (hsub l hu))).mp hf0)).symm
    exact ⟨hrig i u₁ hu₁ (by linarith), hrig j u₂ hu₂ (by linarith),
      hrig k u₃ hu₃ (by linarith)⟩
  let m3 : Multiset G := a i ::ₘ a j ::ₘ (a k ::ₘ 0)
  have hmem3 : ∀ x ∈ m3, x ∈ A := by
    intro x hx
    simp only [m3, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hsub i (haU i)
    · exact hsub j (haU j)
    · exact hsub k (haU k)
  obtain ⟨w, hne_w, hwc, hwm, hws⟩ := hU32.exists_ne_multiset (v := m3) (by simp [m3]) hmem3
  obtain ⟨x₁, hx₁w⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < w.card)
  let t₁ := w.erase x₁
  have ht₁c : t₁.card = 2 := by rw [Multiset.card_erase_of_mem hx₁w, hwc]; rfl
  obtain ⟨x₂, hx₂t₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < t₁.card)
  let t₂ := t₁.erase x₂
  have ht₂c : t₂.card = 1 := by rw [Multiset.card_erase_of_mem hx₂t₁, ht₁c]; rfl
  obtain ⟨x₃, ht₂_eq⟩ := Multiset.card_eq_one.mp ht₂c
  have hw_eq : w = x₁ ::ₘ x₂ ::ₘ (x₃ ::ₘ 0) := by
    have hatopSpec := Multiset.cons_erase hx₁w
    have hatopSpec' := Multiset.cons_erase hx₂t₁
    change x₂ ::ₘ t₂ = t₁ at hatopSpec'
    rw [ht₂_eq] at hatopSpec'
    change x₁ ::ₘ t₁ = w at hatopSpec
    rw [← hatopSpec'] at hatopSpec
    exact hatopSpec.symm
  rw [hw_eq] at hne_w hwm hws
  refine ⟨x₁, hwm x₁ (by simp), x₂, hwm x₂ (by simp), x₃, hwm x₃ (by simp), ?_, ?_⟩
  · simpa [m3, add_assoc] using hws
  · intro u₁ hu₁ u₂ hu₂ u₃ hu₃ heq
    have hsum : u₁ + u₂ + u₃ = a i + a j + a k := by
      have := congrArg Multiset.sum heq.symm
      simpa [m3, add_assoc] using this.trans hws
    obtain ⟨rfl, rfl, rfl⟩ := huniq u₁ hu₁ u₂ hu₂ u₃ hu₃ hsum
    exact hne_w (by simpa [m3] using heq)

end RationalScore

/-! ### Stabilized cluster chain -/

/-- Stabilized cluster chain. For `V =
  Y ⊔ pairSet` where `Y` is isolated at `D_star ⊇ j • F₁`
(`j ≤ |pairSet| + 1`) and `F₁` is symmetric containing `0`, every `b ∈ Y ∪
  pairSet` stabilizes
at some `j ≤ |pairSet|`. -/
theorem stabilized_cluster_chain {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Y pairSet F₁ D_star : Finset G)
    (hF₁_mem : (0 : G) ∈ F₁) (hsym : ∀ x ∈ F₁, -x ∈ F₁)
    (hD : ∀ j ≤ pairSet.card + 1, j • F₁ ⊆ D_star)
    (hiso : ∀ y ∈ Y, ∀ v ∈ Y ∪ pairSet, y ≠ v → y - v ∉ D_star)
    (b : G) (hb : b ∈ Y ∪ pairSet) :
    ∃ j ≤ pairSet.card,
      (Y ∪ pairSet).filter (fun v => v - b ∈ (j + 1) • F₁) =
        (Y ∪ pairSet).filter (fun v => v - b ∈ j • F₁) := by
  let S (j : ℕ) : Finset G := (Y ∪ pairSet).filter fun v => v - b ∈ j • F₁
  have hmono : ∀ j, S j ⊆ S (j + 1) := by
    intro j v hv
    obtain ⟨hvV, hvj⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hvV, ?_⟩
    rw [succ_nsmul]
    simpa using add_mem_add hvj hF₁_mem
  by_cases hbY : b ∈ Y
  · refine ⟨0, Nat.zero_le _, ?_⟩
    apply Finset.Subset.antisymm _ (hmono 0)
    intro v hv
    obtain ⟨hvV, hv1⟩ := mem_filter.mp hv
    have hvb : v = b := by
      by_contra hne
      have hbv : b - v ∈ (1 : ℕ) • F₁ := by
        rw [one_nsmul] at hv1 ⊢
        simpa using hsym (v - b) hv1
      exact hiso b hbY v hvV (Ne.symm hne) (hD 1 (by omega) hbv)
    subst hvb
    exact mem_filter.mpr ⟨hvV, by simp⟩
  · -- `b ∈ pairSet`: every `S j` (`j ≤ |pairSet| + 1`) is contained in `pairSet` and contains
    -- `b`.
    have hbB : b ∈ pairSet := (mem_union.mp hb).resolve_left hbY
    have hsubB (j : ℕ) (hj : j ≤ pairSet.card + 1) : S j ⊆ pairSet := by
      intro v hv
      obtain ⟨hvV, hvj⟩ := mem_filter.mp hv
      rcases mem_union.mp hvV with hvY | hvB
      · exfalso
        have hne : v ≠ b := fun h => hbY (h ▸ hvY)
        exact hiso v hvY b hb hne (hD j hj hvj)
      · exact hvB
    have h0_card : 1 ≤ (S 0).card :=
      card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, by simp⟩⟩
    by_contra hno
    push Not at hno
    have hstrict : ∀ j ≤ pairSet.card + 1, j + 1 ≤ (S j).card := by
      intro j
      induction j with
      | zero => intro _; exact h0_card
      | succ j ih =>
        intro hj
        have hne : S (j + 1) ≠ S j := hno j (by omega)
        have hlt : (S j).card < (S (j + 1)).card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono j, hne.symm⟩)
        have := ih (by omega)
        omega
    have hbig := hstrict (pairSet.card + 1) le_rfl
    have hle := card_le_card (hsubB (pairSet.card + 1) le_rfl)
    omega

/-! ### Split Caro-Wei inequality and radix bound -/

/-- Elementary proof of `2 * (log 3)^2 ≤ (log 5)^2` via `3^10 = 59049 < 78125 = 5^7` and `2 *
7^2 = 98 < 100 = 10^2`. -/
lemma two_mul_log_three_sq_le_log_five_sq :
    2 * (Real.log 3) ^ 2 ≤ (Real.log 5) ^ 2 := by
  have hpow : (3 : ℝ) ^ 10 ≤ (5 : ℝ) ^ 7 := by norm_num
  have hlog : Real.log ((3 : ℝ) ^ 10) ≤ Real.log ((5 : ℝ) ^ 7) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlog_nn' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  nlinarith

/-- Split Caro-Wei radix inequality. For every `θ ∈ [0, 1]`, `θ * (log 5)^2 + 2 * (1 - θ) *
(log 3)^2 ≤ (log 5)^2`. -/
theorem split_caro_wei_radix_bound (θ : ℝ) (hθ_le : θ ≤ 1) :
    θ * (Real.log 5) ^ 2 + 2 * (1 - θ) * (Real.log 3) ^ 2 ≤ (Real.log 5) ^ 2 := by
  have h := two_mul_log_three_sq_le_log_five_sq
  nlinarith

/-! ### Proposition 4.2 isolated bad-triple bound -/

end

end TripleSums
