/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.CoreSeparation
public import TripleSums.Diagonal
import all TripleSums.Collisions

/-!
We keep witnesses for the occupied pairs and bound the missing edges in the decomposition given
by two pivots. (Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

section Pairs

open Real

private lemma exists_witnessed_graph
    {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    (A V F : Finset G) (r c q q_id r_fine r_cls Δ_Γ Δ₂ : ℕ)
    (hU32 : Uniform A 3 2)
    (hcov : A ⊆ V + V + signedBall r F)
    (hr_cls : r_cls = 2 * r_fine + 2)
    (hΔ₂ : Δ₂ = 1 + Δ_Γ + Δ_Γ ^ 2)
    (hno_orb :
      let P_cap := 11 * 12 * (q * (2 * c)) + V.card / (q_id + 1)
      let M_tot := F.card + P_cap
      (F.card : ℝ) * Real.log (2 * ((3 * (r_cls * r) * M_tot : ℕ) : ℝ) + 1) +
        (P_cap : ℝ) * Real.log (2 * ((3 * r_cls * M_tot : ℕ) : ℝ) + 1) <
        Real.log ((Nat.card G).minFac : ℝ))
    (S_spl S_id SetAside NonEdgeCenters : Finset G)
    (𝔉_all Pieces : Finset (SignedBag G)) (Live : Finset (Finset G))
    (rep : Finset G → G) (ΓAdj : Finset G → Finset G → Prop) [DecidableRel ΓAdj]
    (hSspl_c : S_spl.card ≤ 11 * 12 * (q * (2 * c)))
    (hSid_c : S_id.card * (q_id + 1) ≤ V.card)
    (h𝔉_mem : ∀ m : SignedBag G, m.card ≤ 12 → supp m ⊆ V →
      Cost2 (signedBall r F) ∅ 6 (signedSum m) → m ∈ 𝔉_all)
    (h𝔉_dec : ∀ m ∈ 𝔉_all, ∃ (P_canc P_pieces : Multiset (SignedBag G)),
      (∀ p ∈ P_canc, ∃ x : G, p = cancelPair x) ∧ (∀ p ∈ P_pieces, p ∈ Pieces) ∧
      P_canc.join + P_pieces.join = m)
    (hLive_spec : ∀ K ∈ Live, K ⊆ V \ SetAside ∧ K.Nonempty ∧
      K.card ≤ q_id ∧ rep K ∈ K)
    (hLive_part : ∀ x ∈ V \ SetAside, ∃! K ∈ Live, x ∈ K)
    (hLive_diff : ∀ K ∈ Live, ∀ u ∈ K, ∀ v ∈ K,
      Cost2 (signedBall r F) (S_spl ∪ S_id) r_fine (u - v))
    (hΓ_sym : ∀ K₁ K₂, ΓAdj K₁ K₂ → K₁ ∈ Live ∧
      K₂ ∈ Live ∧ K₁ ≠ K₂ ∧ ΓAdj K₂ K₁)
    (hΓ_deg : ∀ K ∈ Live, (Live.filter (ΓAdj K)).card ≤ Δ_Γ)
    (hP1 : ∀ p ∈ Pieces, ∀ K₁ ∈ Live, ∀ K₂ ∈ Live, ∀ u ∈ K₁, ∀ v ∈ K₂,
      u ∈ supp p → v ∈ supp p → K₁ = K₂ ∨ ΓAdj K₁ K₂)
    (hP2 : ∀ p ∈ Pieces, ∀ K ∈ Live, ∀ x ∈ K,
      p.filter (fun t => t.2 = true) = (x, true) ::ₘ 0 →
      (∃ y : G, (y, false) ∈ p) ∧ (∀ y : G, p = (x, true) ::ₘ (y,
        false) ::ₘ 0 → y ∈ K))
    (hNEC_cov : ∀ c₁ ∈ V, ∀ c₂ ∈ V,
      (∃ K₁ ∈ Live, ∃ K₂ ∈ Live, c₁ ∈ K₁ ∧ c₂ ∈ K₂ ∧
        K₁ ≠ K₂ ∧ ¬ ΓAdj K₁ K₂ ∧ ¬ ∃ K₃ ∈ Live,
          ΓAdj K₁ K₃ ∧ ΓAdj K₃ K₂) ∨
      (∃ ctr ∈ NonEdgeCenters,
        Cost2 (signedBall r F) (S_spl ∪ S_id) (2 * r_fine) (c₁ + c₂ - ctr))) :
    ∃ (E_live C_live : Finset G → Finset G → Prop),
      let _ : DecidableRel E_live := Classical.decRel E_live
      let _ : DecidableRel C_live := Classical.decRel C_live
      Live.card ≤ V.card ∧
      (∀ K ∈ Live, rep K ∈ V) ∧
      (∀ u ∈ Live, ∀ v ∈ Live, E_live u v → E_live v u) ∧
      (∀ u ∈ Live, ∀ v ∈ Live, C_live u v → C_live v u) ∧
      (∀ u ∈ Live, C_live u u) ∧
      (∀ u ∈ Live, (nbhdIn Live C_live u).card ≤ Δ₂) ∧
      (∑ u ∈ Live, (nbhdIn Live E_live u).card ≤ 2 * A.card) ∧
      (∀ a ∈ Live, ∀ b ∈ Live, ∀ c' ∈ Live, ∀ y₁ ∈ Live,
        ∀ y₂ ∈ Live, ∀ y₃ ∈ Live,
        E_live a y₁ → E_live b y₂ → E_live c' y₃ →
        ¬ C_live a b → ¬ C_live a c' → ¬ C_live a y₁ →
          ¬ C_live a y₂ → ¬ C_live a y₃ →
        ¬ C_live b c' → ¬ C_live b y₁ → ¬ C_live b y₂ → ¬ C_live b y₃ →
        ¬ C_live c' y₁ → ¬ C_live c' y₂ → ¬ C_live c' y₃ →
        ¬ C_live y₁ y₂ → ¬ C_live y₁ y₃ → ¬ C_live y₂ y₃ →
        HasAlternativeMatching (fun u v => E_live u v ∨ C_live u v) a b c' y₁ y₂ y₃) ∧
      (∀ a ∈ A,
        (∃ ctr ∈ NonEdgeCenters,
          a - ctr ∈ signedBall (r_cls * r) F +
            signedBall r_cls (S_spl ∪ S_id)) ∨
        (∃ K₁ ∈ Live, ∃ K₂ ∈ Live, E_live K₁ K₂ ∧
          a - (rep K₁ + rep K₂) ∈ signedBall (r_cls * r) F +
            signedBall r_cls (S_spl ∪ S_id))) ∧
      Set.InjOn rep ↑Live ∧
      (∀ K₁ ∈ Live, ∀ K₂ ∈ Live, E_live K₁ K₂ →
        ∃ a ∈ A, a - (rep K₁ + rep K₂) ∈ signedBall (r_cls * r) F +
          signedBall r_cls (S_spl ∪ S_id)) := by
  classical
  let E₀ : Finset G := signedBall r F
  have h0E₀ : (0 : G) ∈ E₀ := zero_mem_radius_ball r F
  have hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀ := fun _ hx => neg_mem_radius_ball hx
  let P_fine : Finset G := S_spl ∪ S_id
  have hLive_disj : ∀ K₁ ∈ Live, ∀ K₂ ∈ Live, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
    intro K₁ hK₁ K₂ hK₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, huniq⟩ := hLive_part x ((hLive_spec K₁ hK₁).1 hx1)
    exact hne ((huniq K₁ ⟨hK₁, hx1⟩).trans (huniq K₂ ⟨hK₂, hx2⟩).symm)
  have hrep_mem_V : ∀ K ∈ Live, rep K ∈ V := fun K hK =>
    (Finset.mem_sdiff.mp ((hLive_spec K hK).1 (hLive_spec K hK).2.2.2)).1
  have hinj : Set.InjOn rep ↑Live := by
      intro K₁ hK₁ K₂ hK₂ heq
      by_contra hne
      exact Finset.disjoint_left.mp (hLive_disj K₁ hK₁ K₂ hK₂ hne)
        (hLive_spec K₁ hK₁).2.2.2 (heq ▸ (hLive_spec K₂ hK₂).2.2.2)
  have hLive_card : Live.card ≤ V.card := by
    calc Live.card = (Live.image rep).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ V.card := Finset.card_le_card (Finset.image_subset_iff.mpr hrep_mem_V)
  let C_live : Finset G → Finset G → Prop := fun K₁ K₂ =>
    K₁ = K₂ ∨ ΓAdj K₁ K₂ ∨ ∃ K₃ ∈ Live, ΓAdj K₁ K₃ ∧ ΓAdj K₃ K₂
  let FibCls : Finset G → Finset G → Finset G := fun K₁ K₂ => A ∩ (K₁ + K₂ + E₀)
  let E_live : Finset G → Finset G → Prop := fun K₁ K₂ =>
    K₁ ∈ Live ∧ K₂ ∈ Live ∧ ¬ C_live K₁ K₂ ∧ (FibCls K₁ K₂).Nonempty
  have hC_sym : ∀ u ∈ Live, ∀ v ∈ Live, C_live u v → C_live v u := by
    intro u _ v _ h
    rcases h with rfl | hleft | ⟨w, hw, hleft, hright⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hΓ_sym u v hleft).2.2.2)
    · exact Or.inr (Or.inr ⟨w, hw, (hΓ_sym w v hright).2.2.2, (hΓ_sym u w hleft).2.2.2⟩)
  have hC_refl : ∀ u ∈ Live, C_live u u := fun _ _ => Or.inl rfl
  have hE_sym : ∀ u ∈ Live, ∀ v ∈ Live, E_live u v → E_live v u := by
    intro u hu v hv ⟨_, _, hnc, hne⟩
    refine ⟨hv, hu, fun hc => hnc (hC_sym v hv u hu hc), ?_⟩
    simpa only [FibCls, add_comm u v] using hne
  have hC_deg : ∀ u ∈ Live, (nbhdIn Live C_live u).card ≤ Δ₂ := by
    intro u hu
    let N1 := Live.filter (ΓAdj u)
    let N2 := N1.biUnion fun w => Live.filter (ΓAdj w)
    have hsub : nbhdIn Live C_live u ⊆ ({u} ∪ N1) ∪ N2 := by
      intro v hv
      obtain ⟨hvL, hcv⟩ := Finset.mem_filter.mp hv
      rcases hcv with rfl | hleft | ⟨w, hw, hleft, hright⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hvL, hleft⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_filter.mpr ⟨hw, hleft⟩, Finset.mem_filter.mpr ⟨hvL, hright⟩⟩)
    have hN1 : N1.card ≤ Δ_Γ := hΓ_deg u hu
    have hN2 : N2.card ≤ Δ_Γ ^ 2 := by
      calc N2.card ≤ ∑ w ∈ N1, (Live.filter (ΓAdj w)).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ N1, Δ_Γ := Finset.sum_le_sum fun w hw =>
          hΓ_deg w (Finset.mem_filter.mp hw).1
        _ = N1.card * Δ_Γ := by simp
        _ ≤ Δ_Γ * Δ_Γ := Nat.mul_le_mul_right Δ_Γ hN1
        _ = Δ_Γ ^ 2 := (sq _).symm
    calc (nbhdIn Live C_live u).card
        ≤ (({u} ∪ N1) ∪ N2).card := Finset.card_le_card hsub
      _ ≤ ({u} ∪ N1).card + N2.card := Finset.card_union_le _ _
      _ ≤ 1 + N1.card + N2.card :=
          Nat.add_le_add_right ((Finset.card_union_le _ _).trans (by simp)) _
      _ ≤ Δ₂ := by rw [hΔ₂]; exact Nat.add_le_add (Nat.add_le_add_left hN1 1) hN2
  have hE_sum : ∑ u ∈ Live, (nbhdIn Live E_live u).card ≤ 2 * A.card :=
    pair_collision_degree_sum h0E₀ hsymE₀ h𝔉_mem h𝔉_dec
      (fun K hK => ⟨(hLive_spec K hK).1, (hLive_spec K hK).2.1⟩)
      hLive_disj hΓ_sym hP1 hP2 C_live E_live rfl rfl
  have hP_fine_le : P_fine.card ≤ 11 * 12 * (q * (2 * c)) + V.card / (q_id + 1) := by
    have hSid_div : S_id.card ≤ V.card / (q_id + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos q_id)).mpr hSid_c
    exact (Finset.card_union_le S_spl S_id).trans (Nat.add_le_add hSspl_c hSid_div)
  obtain ⟨f, hf_sep, hf_tri⟩ := two_pool_score_of_no_orb A F P_fine r r_cls
    (11 * 12 * (q * (2 * c)) + V.card / (q_id + 1)) hP_fine_le hno_orb
  let F_cls := signedBall (r_cls * r) F + signedBall r_cls P_fine
  have h0Fcls : (0 : G) ∈ F_cls := by
    simpa [F_cls] using Finset.add_mem_add (zero_mem_radius_ball (r_cls * r) F)
      (zero_mem_radius_ball r_cls P_fine)
  let IdxE := {p : Finset G × Finset G // E_live p.1 p.2}
  have hdiam : ∀ i : IdxE, FibCls i.1.1 i.1.2 - FibCls i.1.1 i.1.2 ⊆ F_cls := by
    intro i x hx
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨u₁v₁, hu₁v₁, e₁, he₁, ha₁eq⟩ :=
      Finset.mem_add.mp (Finset.mem_inter.mp ha₁).2
    obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := Finset.mem_add.mp hu₁v₁
    obtain ⟨u₂v₂, hu₂v₂, e₂, he₂, ha₂eq⟩ :=
      Finset.mem_add.mp (Finset.mem_inter.mp ha₂).2
    obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := Finset.mem_add.mp hu₂v₂
    have hdu : Cost2 E₀ P_fine r_fine (u₁ - u₂) :=
      hLive_diff i.1.1 i.2.1 u₁ hu₁ u₂ hu₂
    have hdv : Cost2 E₀ P_fine r_fine (v₁ - v₂) :=
      hLive_diff i.1.2 i.2.2.1 v₁ hv₁ v₂ hv₂
    have hde : Cost2 E₀ P_fine 2 (e₁ - e₂) :=
      cost2_cast (by decide) ((cost2_one_of_mem_E0 he₁).minus hsymE₀
        (cost2_one_of_mem_E0 he₂))
    have htot := cost2_cast (show r_fine + r_fine + 2 = r_cls by omega) ((hdu.plus hdv).plus hde)
    have heq : (u₁ - u₂) + (v₁ - v₂) + (e₁ - e₂) = a₁ - a₂ := by
      rw [← ha₁eq, ← ha₂eq]
      abel
    rw [heq] at htot
    exact cost2_signedBall_mem htot
  obtain ⟨sel, hsel_mem, hsel_exit⟩ := simultaneous_exits_of_score h0Fcls hU32 hf_sep hf_tri
    (fun i : IdxE => FibCls i.1.1 i.1.2)
    (fun _ => Finset.inter_subset_left) (fun i => i.2.2.2.2) hdiam
  have hmatch := triple_exit_hasAlternativeMatching hsymE₀ hcov h𝔉_mem h𝔉_dec
    (fun K hK x hx => (Finset.mem_sdiff.mp ((hLive_spec K hK).1 hx)).1)
    hLive_disj hΓ_sym hP1 hP2 C_live E_live rfl rfl sel hsel_mem hsel_exit
  have hcov_bridge : ∀ a ∈ A,
      (∃ ctr ∈ NonEdgeCenters, a - ctr ∈ F_cls) ∨
      (∃ K₁ ∈ Live, ∃ K₂ ∈ Live, E_live K₁ K₂ ∧
        a - (rep K₁ + rep K₂) ∈ F_cls) := by
    intro a ha
    obtain ⟨cc, hcc, e, he, haeq⟩ := Finset.mem_add.mp (hcov ha)
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.mp hcc
    have he1 : Cost2 E₀ P_fine 1 e := cost2_one_of_mem_E0 he
    rcases hNEC_cov c₁ hc₁ c₂ hc₂ with
      ⟨K₁, hK₁, K₂, hK₂, hc₁K, hc₂K, hne, hng, hng2⟩ | ⟨ctr, hctr, hcost⟩
    · right
      have hnc : ¬ C_live K₁ K₂ := by
        rintro (h | h | ⟨K₃, hK₃, hleft, hright⟩)
        · exact hne h
        · exact hng h
        · exact hng2 ⟨K₃, hK₃, hleft, hright⟩
      have ha_fib : a ∈ FibCls K₁ K₂ := Finset.mem_inter.mpr ⟨ha,
        Finset.mem_add.mpr ⟨c₁ + c₂, Finset.add_mem_add hc₁K hc₂K, e, he, haeq⟩⟩
      refine ⟨K₁, hK₁, K₂, hK₂, ⟨hK₁, hK₂, hnc, ⟨a, ha_fib⟩⟩, ?_⟩
      have hd1 := hLive_diff K₁ hK₁ c₁ hc₁K (rep K₁) (hLive_spec K₁ hK₁).2.2.2
      have hd2 := hLive_diff K₂ hK₂ c₂ hc₂K (rep K₂) (hLive_spec K₂ hK₂).2.2.2
      have htot := ((hd1.plus hd2).plus he1).up (s := r_cls) h0E₀ Subset.rfl (by omega)
      have heq : (c₁ - rep K₁) + (c₂ - rep K₂) + e = a - (rep K₁ + rep K₂) := by
        rw [← haeq]; abel
      rw [heq] at htot
      exact cost2_signedBall_mem htot
    · left
      refine ⟨ctr, hctr, ?_⟩
      have htot := (hcost.plus he1).up (s := r_cls) h0E₀ Subset.rfl (by omega)
      have heq : (c₁ + c₂ - ctr) + e = a - ctr := by rw [← haeq]; abel
      rw [heq] at htot
      exact cost2_signedBall_mem htot
  refine ⟨E_live, C_live, hLive_card, hrep_mem_V, hE_sym, hC_sym, hC_refl,
    by convert hC_deg, by convert hE_sum, hmatch, hcov_bridge, hinj, ?_⟩
  intro K₁ hK₁ K₂ hK₂ hE
  obtain ⟨a, ha⟩ := hE.2.2.2
  obtain ⟨haA, hsum⟩ := mem_inter.mp ha
  obtain ⟨c, hc, e, he, haeq⟩ := mem_add.mp hsum
  obtain ⟨c₁, hc₁K, c₂, hc₂K, rfl⟩ := mem_add.mp hc
  have he1 : Cost2 E₀ P_fine 1 e := cost2_one_of_mem_E0 he
  have hd1 := hLive_diff K₁ hK₁ c₁ hc₁K (rep K₁) (hLive_spec K₁ hK₁).2.2.2
  have hd2 := hLive_diff K₂ hK₂ c₂ hc₂K (rep K₂) (hLive_spec K₂ hK₂).2.2.2
  have htot := ((hd1.plus hd2).plus he1).up (s := r_cls) h0E₀ Subset.rfl (by omega)
  have heq : (c₁ - rep K₁) + (c₂ - rep K₂) + e = a - (rep K₁ + rep K₂) := by
    rw [← haeq]
    abel
  rw [heq] at htot
  exact ⟨a, haA, cost2_signedBall_mem htot⟩

/-- Every edge has a point near the sum of the chosen representatives. -/
theorem witnessed_graph
    {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    (A V F : Finset G) (r c d q q_id : ℕ)
    (hU32 : Uniform A 3 2)
    (hcov : A ⊆ V + V + signedBall r F)
    (hc : V.card ≤ c * d) (pc : 0 < c) (pd : 0 < d)
    (hq : (2 * V.card + 1) ^ 12 * d ^ 12 < 4 ^ q)
    (hno_orb :
      let r_spl := splitRad 12 6 11
      let r_fine := (2 * q_id + 1) * r_spl + 1
      let r_cls := 2 * r_fine + 2
      let P_cap := 11 * 12 * (q * (2 * c)) + V.card / (q_id + 1)
      let M_tot := F.card + P_cap
      (F.card : ℝ) * Real.log (2 * ((3 * (r_cls * r) * M_tot : ℕ) : ℝ) + 1) +
        (P_cap : ℝ) * Real.log (2 * ((3 * r_cls * M_tot : ℕ) : ℝ) + 1) <
        Real.log ((Nat.card G).minFac : ℝ)) :
    let r_spl := splitRad 12 6 11
    let r_fine := (2 * q_id + 1) * r_spl + 1
    let r_cls := 2 * r_fine + 2
    let Δ_piece := 1 + 11 * (24 * (24 * d ^ 12 + 1) ^ 11)
    let Δ_Γ := q_id * Δ_piece
    let Δ₂ := 1 + Δ_Γ + Δ_Γ ^ 2
    ∃ (S_spl S_id NonEdgeCenters : Finset G)
      (Live : Finset (Finset G)) (rep : Finset G → G)
      (E_live C_live : Finset G → Finset G → Prop),
      let _ : DecidableRel E_live := Classical.decRel E_live
      let _ : DecidableRel C_live := Classical.decRel C_live
      S_spl.card ≤ 11 * 12 * (q * (2 * c)) ∧
      S_id.card * (q_id + 1) ≤ V.card ∧
      Live.card ≤ V.card ∧
      NonEdgeCenters.card ≤ 1 + Live.card + Live.card * Δ₂ ∧
      (∀ K ∈ Live, rep K ∈ V) ∧
      (∀ u ∈ Live, ∀ v ∈ Live, E_live u v → E_live v u) ∧
      (∀ u ∈ Live, ∀ v ∈ Live, C_live u v → C_live v u) ∧
      (∀ u ∈ Live, C_live u u) ∧
      (∀ u ∈ Live, (nbhdIn Live C_live u).card ≤ Δ₂) ∧
      (∑ u ∈ Live, (nbhdIn Live E_live u).card ≤ 2 * A.card) ∧
      (∀ a ∈ Live, ∀ b ∈ Live, ∀ c' ∈ Live, ∀ y₁ ∈ Live,
        ∀ y₂ ∈ Live, ∀ y₃ ∈ Live,
        E_live a y₁ → E_live b y₂ → E_live c' y₃ →
        ¬ C_live a b → ¬ C_live a c' → ¬ C_live a y₁ →
          ¬ C_live a y₂ → ¬ C_live a y₃ →
        ¬ C_live b c' → ¬ C_live b y₁ → ¬ C_live b y₂ → ¬ C_live b y₃ →
        ¬ C_live c' y₁ → ¬ C_live c' y₂ → ¬ C_live c' y₃ →
        ¬ C_live y₁ y₂ → ¬ C_live y₁ y₃ → ¬ C_live y₂ y₃ →
        HasAlternativeMatching (fun u v => E_live u v ∨ C_live u v) a b c' y₁ y₂ y₃) ∧
      (∀ a ∈ A,
        (∃ ctr ∈ NonEdgeCenters,
          a - ctr ∈ signedBall (r_cls * r) F +
            signedBall r_cls (S_spl ∪ S_id)) ∨
        (∃ K₁ ∈ Live, ∃ K₂ ∈ Live, E_live K₁ K₂ ∧
          a - (rep K₁ + rep K₂) ∈ signedBall (r_cls * r) F +
            signedBall r_cls (S_spl ∪ S_id))) ∧
      Set.InjOn rep ↑Live ∧
      (∀ K₁ ∈ Live, ∀ K₂ ∈ Live, E_live K₁ K₂ →
        ∃ a ∈ A, a - (rep K₁ + rep K₂) ∈ signedBall (r_cls * r) F +
          signedBall r_cls (S_spl ∪ S_id)) := by
  classical
  let E₀ : Finset G := signedBall r F
  let 𝔉_all : Finset (SignedBag G) :=
    (bagsLe V 12).filter fun m => Cost2 E₀ ∅ 6 (signedSum m)
  obtain ⟨S_spl, S_id, SetAside, Pieces, Live, rep, ΓAdj,
      hSspl_c, hSid_c, _, _, h𝔉_dec, _, hLive_spec, hLive_part, hLive_diff,
      hΓ_sym, hΓ_deg, hP1, hP2, NonEdgeCenters, hNEC_card, hNEC_cov⟩ :=
    split_short_relations (C := V) (E₀ := E₀) (P := ∅) (L := 12) (r₀ := 6) (q_id := q_id)
      (zero_mem_radius_ball r F) (fun _ hx => neg_mem_radius_ball hx) (by decide) 𝔉_all
      (fun m hm => (mem_bagsLe.mp (Finset.mem_filter.mp hm).1).1)
      (fun m hm => (mem_bagsLe.mp (Finset.mem_filter.mp hm).1).2)
      (fun m hm => (Finset.mem_filter.mp hm).2)
      hc pc pd hq
  have hP_eq : (∅ : Finset G) ∪ S_spl ∪ S_id = S_spl ∪ S_id := by simp
  rw [hP_eq] at hLive_diff hNEC_cov
  have h𝔉_mem : ∀ m : SignedBag G, m.card ≤ 12 → supp m ⊆ V →
      Cost2 E₀ ∅ 6 (signedSum m) → m ∈ 𝔉_all := fun m hc' hs' hco' =>
    Finset.mem_filter.mpr ⟨mem_bagsLe.mpr ⟨hc', hs'⟩, hco'⟩
  obtain ⟨E_live, C_live, hLive_card, hrep_V, hEsym, hCsym, hCrefl, hCdeg, hEsum,
      hmatch, hcov_bridge, inj, hit⟩ :=
    exists_witnessed_graph A V F r c q q_id
      ((2 * q_id + 1) * splitRad 12 6 11 + 1)
      (2 * ((2 * q_id + 1) * splitRad 12 6 11 + 1) + 2)
      (q_id * (1 + 11 * (24 * (24 * d ^ 12 + 1) ^ 11)))
      (1 + q_id * (1 + 11 * (24 * (24 * d ^ 12 + 1) ^ 11)) +
        (q_id * (1 + 11 * (24 * (24 * d ^ 12 + 1) ^ 11))) ^ 2)
      hU32 hcov rfl rfl hno_orb S_spl S_id SetAside NonEdgeCenters
        𝔉_all Pieces Live rep ΓAdj
      hSspl_c hSid_c h𝔉_mem h𝔉_dec hLive_spec hLive_part hLive_diff hΓ_sym hΓ_deg hP1 hP2
      hNEC_cov
  exact ⟨S_spl, S_id, NonEdgeCenters, Live, rep, E_live, C_live,
    hSspl_c, hSid_c, hLive_card, hNEC_card, hrep_V, hEsym, hCsym, hCrefl, hCdeg,
    hEsum, hmatch, hcov_bridge, inj, hit⟩

end Pairs

/-- Joint degree budget and lower bounds within the retained sets. -/
theorem joint_decomposition {α : Type*} [DecidableEq α]
    (K : Finset α) (E C : α → α → Prop) [DecidableRel E] [DecidableRel C]
    (hEsym : ∀ u ∈ K, ∀ v ∈ K, E u v → E v u)
    (hCsym : ∀ u ∈ K, ∀ v ∈ K, C u v → C v u)
    (hCrefl : ∀ u ∈ K, C u u)
    (Δ₂ M_A η : ℕ)
    (hCdeg : ∀ u ∈ K, (nbhdIn K C u).card ≤ Δ₂)
    (hEmin : ∀ u ∈ K, 10 * Δ₂ < (nbhdIn K E u).card)
    (hEsum : ∑ u ∈ K, (nbhdIn K E u).card ≤ 2 * M_A)
    (hmatch : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, ∀ y₁ ∈ K, ∀ y₂ ∈ K, ∀ y₃ ∈ K,
      E a y₁ → E b y₂ → E c y₃ →
      ¬ C a b → ¬ C a c → ¬ C a y₁ → ¬ C a y₂ → ¬ C a y₃ →
      ¬ C b c → ¬ C b y₁ → ¬ C b y₂ → ¬ C b y₃ →
      ¬ C c y₁ → ¬ C c y₂ → ¬ C c y₃ →
      ¬ C y₁ y₂ → ¬ C y₁ y₃ → ¬ C y₂ y₃ →
      HasAlternativeMatching (fun u v => E u v ∨ C u v) a b c y₁ y₂ y₃) :
    ∃ (W₁ U₂ I₁ I₂ B_tot : Finset α) (MissEdges : Finset (α × α)) (d₁ d₂ : ℕ),
      W₁ ⊆ K ∧ U₂ ⊆ K ∧ I₁ ⊆ K ∧ I₂ ⊆ K ∧ B_tot ⊆ K ∧
      Disjoint W₁ U₂ ∧
      d₁ ≤ d₂ ∧ W₁.card = d₁ ∧ U₂.card ≤ d₂ ∧
      (d₁ = 0 → I₁ = ∅) ∧ (d₂ = 0 → I₂ = ∅) ∧
      (W₁ ∪ U₂).card ^ 2 ≤ 4 * M_A + 2 * Δ₂ * K.card ∧
      (∃ B' : Finset α, B'.card * η ≤ K.card * (24 * Δ₂) ∧
        B_tot.card ≤ B'.card + η) ∧
      I₁.card * (d₁ - Δ₂) ≤ 2 * M_A ∧
      I₂.card * (d₂ - Δ₂) ≤ 2 * M_A ∧
      Disjoint U₂ I₂ ∧
      (U₂ ∪ I₂).card * (d₂ - Δ₂) ≤ 2 * M_A ∧
      (let loss := d₁ + (B_tot.card + η + 25 * Δ₂)
       d₂ ≤ U₂.card + loss ∧
       (∀ v ∈ U₂ ∪ I₂, d₂ ≤ (nbhdIn (U₂ ∪ I₂) E v).card + loss) ∧
       (∀ v ∈ I₂, d₂ ≤ (nbhdIn U₂ E v).card + loss)) ∧
      MissEdges.card ≤ 24 * Δ₂ * K.card ∧
      (∀ x ∈ K, x ∈ W₁ ∨ x ∈ U₂ ∨ x ∈ I₁ ∨ x ∈ I₂ ∨ x ∈ B_tot) ∧
      (∀ u ∈ K, ∀ v ∈ K, E u v →
        IsSplitCorePair W₁ U₂ I₂ u v ∨ u ∈ B_tot ∨ v ∈ B_tot ∨
          (u, v) ∈ MissEdges ∨ (v, u) ∈ MissEdges) := by
  let adj : α → α → Prop := fun u v => E u v ∨ C u v
  let _ : DecidableRel adj := fun u v => inferInstanceAs (Decidable (E u v ∨ C u v))
  have hadj_sym : ∀ u ∈ K, ∀ v ∈ K, adj u v → adj v u := fun u hu v hv h =>
    h.elim (fun he => Or.inl (hEsym u hu v hv he)) (fun hc => Or.inr (hCsym u hu v hv hc))
  have hdeg_adj_le : ∀ u ∈ K,
      (nbhdIn K adj u).card ≤ (nbhdIn K E u).card + Δ₂ := by
    intro u hu
    have hsub : nbhdIn K adj u ⊆ nbhdIn K E u ∪ nbhdIn K C u := by
      intro w hw
      obtain ⟨hwK, hadj⟩ := Finset.mem_filter.mp hw
      rcases hadj with he | hc
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwK, he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwK, hc⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (hCdeg u hu) _))
  have hsum_adj : ∑ u ∈ K, (nbhdIn K adj u).card ≤ 2 * M_A + Δ₂ * K.card := by
    calc ∑ u ∈ K, (nbhdIn K adj u).card
        ≤ ∑ u ∈ K, ((nbhdIn K E u).card + Δ₂) :=
          Finset.sum_le_sum fun u hu => hdeg_adj_le u hu
      _ = (∑ u ∈ K, (nbhdIn K E u).card) + K.card * Δ₂ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * M_A + Δ₂ * K.card := by rw [mul_comm K.card Δ₂]; omega
  -- Apply Proposition 2.4 (`det_three_way_rigidity`) directly on `K`.
  have hKfilt : K.filter (fun v => 10 * Δ₂ < (nbhdIn K E v).card) = K :=
    Finset.filter_true_of_mem hEmin
  have h3_raw := det_three_way_rigidity K E C hEsym hCsym hCrefl Δ₂ hCdeg hmatch
  dsimp only at h3_raw
  rw [hKfilt] at h3_raw
  let δ : ℕ := 24 * Δ₂
  by_cases hKne : K.Nonempty
  case neg =>
    have hKe : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hKne
    subst hKe
    exact ⟨∅, ∅, ∅, ∅, ∅, ∅, 0, 0, Subset.rfl, Subset.rfl,
      Subset.rfl, Subset.rfl, Subset.rfl,
      Finset.disjoint_empty_left _, le_rfl, rfl, le_rfl, fun _ => rfl, fun _ => rfl,
      by simp, ⟨∅, by simp, by simp⟩, by simp, by simp, by simp, by simp, by simp, by simp,
      fun u hu => (Finset.notMem_empty u hu).elim,
      fun u hu => (Finset.notMem_empty u hu).elim⟩
  -- Pick minimum-degree vertex `v₁ ∈ K` and form `W₁, R₁, I₁, B', R₁''`.
  obtain ⟨v₁, hv₁K, hv₁_min⟩ :=
    K.exists_min_image (fun v => (nbhdIn K adj v).card) hKne
  let W₁ : Finset α := nbhdIn K adj v₁
  let d₁ : ℕ := W₁.card
  have hW₁_sub : W₁ ⊆ K := Finset.filter_subset _ _
  have hd₁_pos : 0 < d₁ := Finset.card_pos.mpr
    ⟨v₁, Finset.mem_filter.mpr ⟨hv₁K, Or.inr (hCrefl v₁ hv₁K)⟩⟩
  let R₁ : Finset α := K \ W₁
  let I₁ : Finset α := R₁.filter fun u => (symmDiff (nbhdIn K adj u) W₁).card ≤ δ
  let B' : Finset α := (R₁ \ I₁).filter fun u => η < (nbhdIn K adj u ∩ I₁).card
  let R₁'' : Finset α := (R₁ \ I₁) \ B'
  have hI₁_subK : I₁ ⊆ K := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hB'_subR₁ : B' ⊆ R₁ := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hB'_subK : B' ⊆ K := hB'_subR₁.trans Finset.sdiff_subset
  have hR₁''_subK : R₁'' ⊆ K :=
    Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  -- Double-counting bound `B'.card * η ≤ K.card * δ`.
  have hB'_bound : B'.card * η ≤ K.card * δ := by
    have hcardB_mem : B'.card * η ≤ ∑ b ∈ B', (nbhdIn K adj b ∩ I₁).card := by
      calc B'.card * η = ∑ _b ∈ B', η := by simp
        _ ≤ ∑ b ∈ B', (nbhdIn K adj b ∩ I₁).card :=
            Finset.sum_le_sum fun b hb => le_of_lt (Finset.mem_filter.mp hb).2
    have hcardB_mem' : ∑ b ∈ B', (nbhdIn K adj b ∩ I₁).card =
        ∑ u ∈ I₁, (nbhdIn K adj u ∩ B').card := by
      have hlhs : ∑ b ∈ B', (nbhdIn K adj b ∩ I₁).card =
          ∑ b ∈ B', ∑ u ∈ I₁, if adj b u then 1 else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.card_filter]; congr 1; ext u
        simp only [Finset.mem_inter, nbhdIn, Finset.mem_filter]
        exact ⟨fun ⟨⟨_, hbu⟩, huI⟩ => ⟨huI, hbu⟩,
          fun ⟨huI, hbu⟩ => ⟨⟨hI₁_subK huI, hbu⟩, huI⟩⟩
      have hrhs : ∑ u ∈ I₁, (nbhdIn K adj u ∩ B').card =
          ∑ u ∈ I₁, ∑ b ∈ B', if adj u b then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.card_filter]; congr 1; ext b
        simp only [Finset.mem_inter, nbhdIn, Finset.mem_filter]
        exact ⟨fun ⟨⟨_, hub⟩, hbB⟩ => ⟨hbB, hub⟩,
          fun ⟨hbB, hub⟩ => ⟨⟨hB'_subK hbB, hub⟩, hbB⟩⟩
      rw [hlhs, hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun b hb => ?_
      have hsym_bu : adj b u ↔ adj u b :=
        ⟨hadj_sym b (hB'_subK hb) u (hI₁_subK hu), hadj_sym u (hI₁_subK hu) b (hB'_subK hb)⟩
      simp [hsym_bu]
    have hcardI₁_mem : ∑ u ∈ I₁, (nbhdIn K adj u ∩ B').card ≤ I₁.card * δ := by
      calc ∑ u ∈ I₁, (nbhdIn K adj u ∩ B').card
          ≤ ∑ u ∈ I₁, (nbhdIn K adj u \ W₁).card := by
            refine Finset.sum_le_sum fun u _ => Finset.card_le_card fun b hb => ?_
            obtain ⟨hbu, hbB⟩ := Finset.mem_inter.mp hb
            exact Finset.mem_sdiff.mpr ⟨hbu, (Finset.mem_sdiff.mp (hB'_subR₁ hbB)).2⟩
        _ ≤ ∑ u ∈ I₁, (symmDiff (nbhdIn K adj u) W₁).card :=
            Finset.sum_le_sum fun u _ => Finset.card_le_card le_sup_left
        _ ≤ ∑ _u ∈ I₁, δ := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
        _ = I₁.card * δ := by simp
    exact hcardB_mem.trans (hcardB_mem'.le.trans (hcardI₁_mem.trans (Nat.mul_le_mul_right δ
      (Finset.card_le_card hI₁_subK))))
  have hI₁_deg : ∀ u ∈ I₁, (nbhdIn K adj u \ W₁).card ≤ δ := fun u hu =>
    (Finset.card_le_card le_sup_left).trans (Finset.mem_filter.mp hu).2
  -- Any subset `S ⊆ K` with `deg_adj ≥ d_min` obeys `S.card * (d_min - Δ₂) ≤ 2 * M_A`.
  have hcard_mul_deg : ∀ (S : Finset α) (d_min : ℕ), S ⊆ K →
      (∀ u ∈ S, d_min ≤ (nbhdIn K adj u).card) →
        S.card * (d_min - Δ₂) ≤ 2 * M_A := by
    intro S d_min hSK hmin
    calc S.card * (d_min - Δ₂) = ∑ _u ∈ S, (d_min - Δ₂) := by simp
      _ ≤ ∑ u ∈ S, (nbhdIn K E u).card :=
          Finset.sum_le_sum fun u hu => by
            have hsize := hmin u hu; have hcardB_mem' := hdeg_adj_le u (hSK hu); omega
      _ ≤ ∑ u ∈ K, (nbhdIn K E u).card := Finset.sum_le_sum_of_subset hSK
      _ ≤ 2 * M_A := hEsum
  let decomposition : Prop :=
    ∃ (W₁ U₂ I₁ I₂ B_tot : Finset α) (MissEdges : Finset (α × α)) (d₁ d₂ : ℕ),
      W₁ ⊆ K ∧ U₂ ⊆ K ∧ I₁ ⊆ K ∧ I₂ ⊆ K ∧ B_tot ⊆ K ∧
      Disjoint W₁ U₂ ∧
      d₁ ≤ d₂ ∧ W₁.card = d₁ ∧ U₂.card ≤ d₂ ∧
      (d₁ = 0 → I₁ = ∅) ∧ (d₂ = 0 → I₂ = ∅) ∧
      (W₁ ∪ U₂).card ^ 2 ≤ 4 * M_A + 2 * Δ₂ * K.card ∧
      (∃ B' : Finset α, B'.card * η ≤ K.card * (24 * Δ₂) ∧
        B_tot.card ≤ B'.card + η) ∧
      I₁.card * (d₁ - Δ₂) ≤ 2 * M_A ∧
      I₂.card * (d₂ - Δ₂) ≤ 2 * M_A ∧
      Disjoint U₂ I₂ ∧
      (U₂ ∪ I₂).card * (d₂ - Δ₂) ≤ 2 * M_A ∧
      (let loss := d₁ + (B_tot.card + η + 25 * Δ₂)
       d₂ ≤ U₂.card + loss ∧
       (∀ v ∈ U₂ ∪ I₂, d₂ ≤ (nbhdIn (U₂ ∪ I₂) E v).card + loss) ∧
       (∀ v ∈ I₂, d₂ ≤ (nbhdIn U₂ E v).card + loss)) ∧
      MissEdges.card ≤ 24 * Δ₂ * K.card ∧
      (∀ x ∈ K, x ∈ W₁ ∨ x ∈ U₂ ∨ x ∈ I₁ ∨ x ∈ I₂ ∨ x ∈ B_tot) ∧
      (∀ u ∈ K, ∀ v ∈ K, E u v →
        IsSplitCorePair W₁ U₂ I₂ u v ∨ u ∈ B_tot ∨ v ∈ B_tot ∨
          (u, v) ∈ MissEdges ∨ (v, u) ∈ MissEdges)
  have singlePivot (hR₁'' : ¬ R₁''.Nonempty) : decomposition := by
    have hR₁''_e : R₁'' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR₁''
    let MissEdges : Finset (α × α) :=
      I₁.biUnion fun u => (nbhdIn K adj u \ W₁).image fun v => (u, v)
    have hMiss_card : MissEdges.card ≤ 24 * Δ₂ * K.card := by
      calc MissEdges.card
          ≤ ∑ u ∈ I₁, ((nbhdIn K adj u \ W₁).image fun v => (u, v)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ u ∈ I₁, (nbhdIn K adj u \ W₁).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _u ∈ I₁, δ := Finset.sum_le_sum fun u hu => hI₁_deg u hu
        _ = I₁.card * δ := by simp
        _ ≤ K.card * δ := Nat.mul_le_mul_right δ (Finset.card_le_card hI₁_subK)
        _ = 24 * Δ₂ * K.card := by dsimp only [δ]; ring
    have hW₁_sq : (W₁ ∪ ∅).card ^ 2 ≤ 4 * M_A + 2 * Δ₂ * K.card := by
      rw [Finset.union_empty]
      have hsq : W₁.card ^ 2 ≤ ∑ u ∈ K, (nbhdIn K adj u).card := by
        calc W₁.card ^ 2 = ∑ _u ∈ W₁, W₁.card := by simp [sq]
          _ ≤ ∑ u ∈ W₁, (nbhdIn K adj u).card :=
              Finset.sum_le_sum fun u hu => hv₁_min u (hW₁_sub hu)
          _ ≤ ∑ u ∈ K, (nbhdIn K adj u).card := Finset.sum_le_sum_of_subset hW₁_sub
      nlinarith only [hsq, hsum_adj]
    refine ⟨W₁, ∅, I₁, ∅, B', MissEdges, d₁, d₁,
      hW₁_sub, Finset.empty_subset _, hI₁_subK, Finset.empty_subset _, hB'_subK,
      Finset.disjoint_empty_right _, le_rfl, rfl, Nat.zero_le _,
      fun h => by omega, fun _ => rfl, hW₁_sq, ⟨B', hB'_bound, Nat.le_add_right _ _⟩,
      hcard_mul_deg I₁ d₁ hI₁_subK (fun u hu => hv₁_min u (hI₁_subK hu)),
      by simp, by simp, by simp, by simp, hMiss_card, ?_, ?_⟩
    · intro x hxK
      by_cases hxW : x ∈ W₁
      · exact Or.inl hxW
      by_cases hxB : x ∈ B'
      · exact Or.inr (Or.inr (Or.inr (Or.inr hxB)))
      by_cases hxI : x ∈ I₁
      · exact Or.inr (Or.inr (Or.inl hxI))
      exfalso
      have hmem : x ∈ R₁'' :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxK,
          hxW⟩, hxI⟩, hxB⟩
      rw [hR₁''_e] at hmem; exact Finset.notMem_empty x hmem
    · intro u huK v hvK huv
      by_cases huW : u ∈ W₁
      · exact Or.inl (Or.inl huW)
      by_cases hvW : v ∈ W₁
      · exact Or.inl (Or.inr (Or.inl hvW))
      by_cases huB : u ∈ B'
      · exact Or.inr (Or.inl huB)
      have huI : u ∈ I₁ := by
        by_contra hnot
        have hmem : u ∈ R₁'' :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huK,
            huW⟩, hnot⟩, huB⟩
        rw [hR₁''_e] at hmem; exact Finset.notMem_empty u hmem
      refine Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_biUnion.mpr ⟨u, huI, ?_⟩))))
      exact Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hvK, Or.inl huv⟩, hvW⟩, rfl⟩
  have twoPivots (hR₁'' : R₁''.Nonempty) : decomposition := by
    obtain ⟨v₂, hv₂_mem, hv₂_min⟩ :=
      R₁''.exists_min_image (fun v => (nbhdIn K adj v).card) hR₁''
    have hv₂_R₁s : v₂ ∈ R₁ \ I₁ := (Finset.mem_sdiff.mp hv₂_mem).1
    have hv₂_not_B : v₂ ∉ B' := (Finset.mem_sdiff.mp hv₂_mem).2
    have hv₂_R₁ : v₂ ∈ R₁ := (Finset.mem_sdiff.mp hv₂_R₁s).1
    have hv₂_not_I₁ : v₂ ∉ I₁ := (Finset.mem_sdiff.mp hv₂_R₁s).2
    have hv₂_K : v₂ ∈ K := (Finset.mem_sdiff.mp hv₂_R₁).1
    have hv₂_not_W₁ : v₂ ∉ W₁ := (Finset.mem_sdiff.mp hv₂_R₁).2
    have hv₁_not_R₁'' : v₁ ∉ R₁'' := by
      intro hmem
      have hdiff := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1)
      exact hdiff.2 (Finset.mem_filter.mpr ⟨hdiff.1, by simp [W₁]⟩)
    have hsym_gt : δ < (symmDiff (nbhdIn K adj v₁)
      (nbhdIn K adj v₂)).card := by
      have hnot := Finset.mem_filter.not.mp hv₂_not_I₁
      push Not at hnot
      rw [symmDiff_comm]; exact hnot hv₂_R₁
    let d₂ : ℕ := (nbhdIn K adj v₂).card
    have hd₁_le_d₂ : d₁ ≤ d₂ := hv₁_min v₂ hv₂_K
    let U₂_raw : Finset α := nbhdIn K adj v₂ \ W₁
    let W_K : Finset α := W₁ ∪ nbhdIn K adj v₂
    let B_tot : Finset α := B' ∪ (U₂_raw ∩ I₁)
    let U₂ : Finset α := U₂_raw \ B_tot
    let I₁' : Finset α := I₁ \ B_tot
    let I₂ : Finset α := R₁'' \ U₂
    have hBtot_subK : B_tot ⊆ K :=
      Finset.union_subset hB'_subK (Finset.inter_subset_right.trans hI₁_subK)
    have hU₂_subR₁'' : U₂ ⊆ R₁'' := by
      intro x hx
      obtain ⟨hxU, hxnotB⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxN, hxnotW⟩ := Finset.mem_sdiff.mp hxU
      have hxR₁ : x ∈ R₁ := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hxN).1, hxnotW⟩
      have hxnotI : x ∉ I₁ := fun h =>
        hxnotB (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxU, h⟩))
      have hxnotB' : x ∉ B' := fun h => hxnotB (Finset.mem_union_left _ h)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxR₁, hxnotI⟩, hxnotB'⟩
    have hU₂_subK : U₂ ⊆ K := hU₂_subR₁''.trans hR₁''_subK
    have hI₁'_subK : I₁' ⊆ K := Finset.sdiff_subset.trans hI₁_subK
    have hI₂_subK : I₂ ⊆ K := Finset.sdiff_subset.trans hR₁''_subK
    have hdisj_W₁U₂ : Disjoint W₁ U₂ :=
      disjoint_sdiff_self_right.mono_right Finset.sdiff_subset
    have hU₂_card_le : U₂.card ≤ d₂ :=
      (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_le_card Finset.sdiff_subset)
    -- Sharp quadratic bound `(W₁ ∪ U₂).card ^ 2 ≤ 4 * M_A + 2 * Δ₂ * K.card`.
    have hWU_sq : (W₁ ∪ U₂).card ^ 2 ≤ 4 * M_A + 2 * Δ₂ * K.card := by
      have hcard_u : (W₁ ∪ U₂).card = W₁.card + U₂.card :=
        Finset.card_union_of_disjoint hdisj_W₁U₂
      have hsq_sum : W₁.card ^ 2 + U₂.card ^ 2 ≤ ∑ u ∈ K,
        (nbhdIn K adj u).card := by
        calc W₁.card ^ 2 + U₂.card ^ 2
            = (∑ _w ∈ W₁, W₁.card) + (∑ _w ∈ U₂, U₂.card) := by simp [sq]
          _ ≤ (∑ w ∈ W₁, (nbhdIn K adj w).card) +
              (∑ w ∈ U₂, (nbhdIn K adj w).card) :=
              Nat.add_le_add
                (Finset.sum_le_sum fun w hw => hv₁_min w (hW₁_sub hw))
                (Finset.sum_le_sum fun w hw =>
                  hU₂_card_le.trans (hv₂_min w (hU₂_subR₁'' hw)))
          _ = ∑ w ∈ W₁ ∪ U₂, (nbhdIn K adj w).card :=
              (Finset.sum_union hdisj_W₁U₂).symm
          _ ≤ ∑ u ∈ K, (nbhdIn K adj u).card :=
              Finset.sum_le_sum_of_subset (Finset.union_subset hW₁_sub hU₂_subK)
      have hcs : (W₁.card + U₂.card) ^ 2 ≤ 2 * (W₁.card ^ 2 + U₂.card ^ 2) := by
        nlinarith [sq_nonneg ((W₁.card : ℤ) - (U₂.card : ℤ))]
      rw [hcard_u]; nlinarith only [hcs, hsq_sum, hsum_adj]
    -- Bound `B_tot.card ≤ B'.card + η`.
    have hBtot_card : B_tot.card ≤ B'.card + η := by
      have hUI_le : (U₂_raw ∩ I₁).card ≤ η := by
        have hnot := Finset.mem_filter.not.mp hv₂_not_B
        push Not at hnot
        have hle := hnot hv₂_R₁s
        exact (Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Subset.rfl)).trans
          hle
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hUI_le _)
    -- Every `u ∈ I₂` has `(nbhdIn K adj u \ W_K).card ≤ δ`.
    have hI₂_deg : ∀ u ∈ I₂, (nbhdIn K adj u \ W_K).card ≤ δ := by
      intro u hu
      have huR'' : u ∈ R₁'' := (Finset.mem_sdiff.mp hu).1
      have hu_notU₂ : u ∉ U₂ := (Finset.mem_sdiff.mp hu).2
      have huK : u ∈ K := hR₁''_subK huR''
      have hu_notB' : u ∉ B' := (Finset.mem_sdiff.mp huR'').2
      have hu_notI₁ : u ∉ I₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huR'').1).2
      have hu_notW₁ : u ∉ W₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
        (Finset.mem_sdiff.mp huR'').1).1).2
      have hu_notBtot : u ∉ B_tot := by
        intro h
        rcases Finset.mem_union.mp h with hB | hUI
        · exact hu_notB' hB
        · exact hu_notI₁ (Finset.mem_inter.mp hUI).2
      have hu_notv₂ : u ∉ nbhdIn K adj v₂ := fun h =>
        hu_notU₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h, hu_notW₁⟩, hu_notBtot⟩)
      have hv₁_ne_v₂ : v₁ ≠ v₂ := fun h => hv₁_not_R₁'' (h ▸ hv₂_mem)
      have hv₁_ne_u : v₁ ≠ u := fun h => hv₁_not_R₁'' (h ▸ huR'')
      have hv₂_ne_u : v₂ ≠ u := fun h => hu_notv₂ (h ▸ Finset.mem_filter.mpr
        ⟨hv₂_K, Or.inr (hCrefl v₂ hv₂_K)⟩)
      have hna12 : ¬ adj v₁ v₂ := fun h =>
        hv₂_not_W₁ (Finset.mem_filter.mpr ⟨hv₂_K, h⟩)
      have hna13 : ¬ adj v₁ u := fun h => hu_notW₁ (Finset.mem_filter.mpr ⟨huK, h⟩)
      have hna23 : ¬ adj v₂ u := fun h => hu_notv₂ (Finset.mem_filter.mpr ⟨huK, h⟩)
      exact h3_raw v₁ hv₁K v₂ hv₂_K u huK hv₁_ne_v₂ hv₁_ne_u
        hv₂_ne_u hna12 hna13 hna23 hsym_gt
    -- Collect `MissEdges` from `I₁'` outside `W₁` and from `I₂` outside `W_K`.
    let Miss₁ : Finset (α × α) :=
      I₁'.biUnion fun u => (nbhdIn K adj u \ W₁).image fun v => (u, v)
    let Miss₂ : Finset (α × α) :=
      I₂.biUnion fun u => (nbhdIn K adj u \ W_K).image fun v => (u, v)
    let MissEdges : Finset (α × α) := Miss₁ ∪ Miss₂
    have hdisj_I₁'I₂ : Disjoint I₁' I₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).1).2
        (Finset.mem_sdiff.mp hx1).1
    have hMiss_card : MissEdges.card ≤ 24 * Δ₂ * K.card := by
      have hm1 : Miss₁.card ≤ I₁'.card * δ := by
        calc Miss₁.card ≤ ∑ u ∈ I₁', ((nbhdIn K adj u \ W₁).image fun v =>
          (u, v)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ u ∈ I₁', (nbhdIn K adj u \ W₁).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _u ∈ I₁', δ := Finset.sum_le_sum fun u hu =>
            hI₁_deg u (Finset.mem_sdiff.mp hu).1
          _ = I₁'.card * δ := by simp
      have hm2 : Miss₂.card ≤ I₂.card * δ := by
        calc Miss₂.card ≤ ∑ u ∈ I₂, ((nbhdIn K adj u \ W_K).image fun v =>
          (u, v)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ u ∈ I₂, (nbhdIn K adj u \ W_K).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _u ∈ I₂, δ := Finset.sum_le_sum fun u hu => hI₂_deg u hu
          _ = I₂.card * δ := by simp
      have hcard_sum : I₁'.card + I₂.card ≤ K.card := by
        rw [← Finset.card_union_of_disjoint hdisj_I₁'I₂]
        exact Finset.card_le_card (Finset.union_subset hI₁'_subK hI₂_subK)
      calc MissEdges.card ≤ Miss₁.card + Miss₂.card := Finset.card_union_le _ _
        _ ≤ I₁'.card * δ + I₂.card * δ := Nat.add_le_add hm1 hm2
        _ = (I₁'.card + I₂.card) * δ := (add_mul _ _ _).symm
        _ ≤ K.card * δ := Nat.mul_le_mul_right δ hcard_sum
        _ = 24 * Δ₂ * K.card := by dsimp only [δ]; ring
    refine ⟨W₁, U₂, I₁', I₂, B_tot, MissEdges, d₁, d₂,
      hW₁_sub, hU₂_subK, hI₁'_subK, hI₂_subK, hBtot_subK, hdisj_W₁U₂,
      hd₁_le_d₂, rfl, hU₂_card_le, fun h => by omega, fun h => by omega,
      hWU_sq, ⟨B', hB'_bound, hBtot_card⟩,
      hcard_mul_deg I₁' d₁ hI₁'_subK (fun u hu => hv₁_min u (hI₁'_subK hu)),
      hcard_mul_deg I₂ d₂ hI₂_subK (fun u hu => hv₂_min u (Finset.mem_sdiff.mp hu).1),
      disjoint_sdiff_self_right, ?_, ?_, hMiss_card, ?_, ?_⟩
    · have heq : U₂ ∪ I₂ = R₁'' := union_sdiff_of_subset hU₂_subR₁''
      rw [heq]
      exact hcard_mul_deg _ d₂ hR₁''_subK hv₂_min
    · have heq : U₂ ∪ I₂ = R₁'' := union_sdiff_of_subset hU₂_subR₁''
      have hsub : nbhdIn K adj v₂ ⊆ U₂ ∪ W₁ ∪ B_tot := by
        intro x hx
        by_cases hB : x ∈ B_tot
        · exact mem_union_right _ hB
        refine mem_union_left _ ?_
        by_cases hW : x ∈ W₁
        · exact mem_union_right _ hW
        exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, hW⟩, hB⟩)
      have hb := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      change d₂ ≤ U₂.card + d₁ + B_tot.card at hb
      refine ⟨by omega, ?_, ?_⟩
      · rw [heq]
        intro u hu
        have hc : (nbhdIn K adj u ∩ I₁).card ≤ η := by
          exact le_of_not_gt fun e => (mem_sdiff.mp hu).2
            (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,e⟩)
        have sub : nbhdIn K E u ⊆
            nbhdIn R₁'' E u ∪ W₁ ∪ B_tot ∪
              (nbhdIn K adj u ∩ I₁) := by
          intro x hx
          obtain ⟨hx, he⟩ := mem_filter.mp hx
          by_cases hw : x ∈ W₁
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hw))
          by_cases hi : x ∈ I₁
          · exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hx,.inl he⟩,hi⟩)
          by_cases ht : x ∈ B'
          · exact mem_union_left _ (mem_union_right _ (mem_union_left _ ht))
          have hr : x ∈ R₁'' := mem_sdiff.mpr
            ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,hw⟩,hi⟩,ht⟩
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr,he⟩)))
        have hl := (card_le_card sub).trans ((card_union_le _ _).trans
          (Nat.add_le_add ((card_union_le _ _).trans
            (Nat.add_le_add_right (card_union_le _ _) _)) hc))
        have hmin : d₂ ≤ (nbhdIn K E u).card + Δ₂ :=
          (hv₂_min u hu).trans (hdeg_adj_le u (hR₁''_subK hu))
        change _ ≤ _ + d₁ + _ + _ at hl
        omega
      · intro u hu
        have sub : nbhdIn K E u ⊆
            nbhdIn U₂ E u ∪ W₁ ∪ B_tot ∪ (nbhdIn K adj u \ W_K) := by
          intro x hx
          obtain ⟨hx,he⟩ := mem_filter.mp hx
          by_cases hw : x ∈ W_K
          · rcases mem_union.mp hw with hw | hv
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hw))
            rcases mem_union.mp (hsub hv) with h | h
            · rcases mem_union.mp h with h | h
              · exact mem_union_left _ (mem_union_left _
                  (mem_union_left _ (mem_filter.mpr ⟨h, he⟩)))
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
            · exact mem_union_left _ (mem_union_right _ h)
          exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx,.inl he⟩,hw⟩)
        have hl := (card_le_card sub).trans ((card_union_le _ _).trans
          (Nat.add_le_add ((card_union_le _ _).trans
            (Nat.add_le_add_right (card_union_le _ _) _)) (hI₂_deg u hu)))
        have hmin : d₂ ≤ (nbhdIn K E u).card + Δ₂ :=
          (hv₂_min u (mem_sdiff.mp hu).1).trans (hdeg_adj_le u (hI₂_subK hu))
        change _ ≤ _ + d₁ + _ + 24 * Δ₂ at hl
        omega
    · intro x hxK
      by_cases hxW : x ∈ W₁
      · exact Or.inl hxW
      by_cases hxB : x ∈ B_tot
      · exact Or.inr (Or.inr (Or.inr (Or.inr hxB)))
      by_cases hxI : x ∈ I₁
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxI, hxB⟩)))
      have hxR'' : x ∈ R₁'' := Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxK, hxW⟩, hxI⟩,
         fun h => hxB (Finset.mem_union_left _ h)⟩
      by_cases hxU : x ∈ U₂
      · exact Or.inr (Or.inl hxU)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxR'', hxU⟩))))
    · intro u huK v hvK huv
      by_cases huW : u ∈ W₁
      · exact Or.inl (Or.inl huW)
      by_cases hvW : v ∈ W₁
      · exact Or.inl (Or.inr (Or.inl hvW))
      by_cases huB : u ∈ B_tot
      · exact Or.inr (Or.inl huB)
      by_cases hvB : v ∈ B_tot
      · exact Or.inr (Or.inr (Or.inl hvB))
      -- Neither `u` nor `v` lies in `W₁ ∪ B_tot`, so each lies in `I₁' ∪ U₂ ∪ I₂`.
      have hmem_part : ∀ x ∈ K, x ∉ W₁ → x ∉ B_tot →
        x ∈ I₁' ∨ x ∈ U₂ ∨ x ∈ I₂ := by
        intro x hxK hxW hxB
        by_cases hxI : x ∈ I₁
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hxI, hxB⟩)
        · have hxR'' : x ∈ R₁'' := Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxK, hxW⟩, hxI⟩,
             fun h => hxB (Finset.mem_union_left _ h)⟩
          by_cases hxU : x ∈ U₂
          · exact Or.inr (Or.inl hxU)
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hxR'', hxU⟩))
      rcases hmem_part u huK huW huB with huI₁ | huU₂ | huI₂
      · refine Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨u, huI₁, Finset.mem_image.mpr
            ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvK,
              Or.inl huv⟩, hvW⟩, rfl⟩⟩)))))
      · rcases hmem_part v hvK hvW hvB with hvI₁ | hvU₂ | hvI₂
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨v, hvI₁, Finset.mem_image.mpr
              ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
                ⟨huK, Or.inl (hEsym u huK v hvK huv)⟩, huW⟩, rfl⟩⟩)))))
        · exact Or.inl (Or.inr (Or.inr ⟨Or.inl huU₂, Or.inl huU₂, Or.inl hvU₂⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨Or.inl huU₂, Or.inl huU₂, Or.inr hvI₂⟩))
      · rcases hmem_part v hvK hvW hvB with hvI₁ | hvU₂ | hvI₂
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨v, hvI₁, Finset.mem_image.mpr
              ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
                ⟨huK, Or.inl (hEsym u huK v hvK huv)⟩, huW⟩, rfl⟩⟩)))))
        · exact Or.inl (Or.inr (Or.inr ⟨Or.inr hvU₂, Or.inr huI₂, Or.inl hvU₂⟩))
        · have hv_notWK : v ∉ W_K := by
            intro h
            rcases Finset.mem_union.mp h with hcardB_mem | hcardB_mem'
            · exact hvW hcardB_mem
            · exact (Finset.mem_sdiff.mp hvI₂).2
                (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hcardB_mem', hvW⟩, hvB⟩)
          exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨u, huI₂, Finset.mem_image.mpr
              ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvK,
                Or.inl huv⟩, hv_notWK⟩,
                rfl⟩⟩)))))
  exact Classical.byCases twoPivots singlePivot

end TripleSums
