/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Paths
import all TripleSums.Collisions

/-!
We remove low-degree vertices from the marked graph and derive degree inequalities for the
parts determined by two pivots. (Section 8 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

section Pairs

open Real

/-- Distinguish the nonzero differences of A and preserve all short zero sums. -/
def HasScore {G : Type} [AddCommGroup G] [DecidableEq G] (A F : Finset G) : Prop :=
  ∃ f : G → ℚ, (∀ x ∈ F, x ∈ A - A → (f x = 0 ↔ x = 0)) ∧
    ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y + z = 0 → f x + f y + f z = 0

private lemma exists_marked_graph
    {G : Type} [AddCommGroup G] [DecidableEq G]
    (A V E₀ : Finset G) (c q q_id r_fine r_cls Δ_Γ Δ₂ : ℕ)
    (h0E₀ : 0 ∈ E₀) (hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀) (hU32 : Uniform A 3 2)
    (hcov : A ⊆ V + V + E₀)
    (hr_cls : r_cls = 2 * r_fine + 2)
    (hΔ₂ : Δ₂ = 1 + Δ_Γ + Δ_Γ ^ 2)
    (hscore :
      let P_cap := 11 * 12 * (q * (2 * c)) + V.card / (q_id + 1)
      ∀ P : Finset G, P.card ≤ P_cap → HasScore A (cost2Ball E₀ P r_cls))
    (S_spl S_id SetAside NonEdgeCenters : Finset G)
    (𝔉_all Pieces : Finset (SignedBag G)) (Live : Finset (Finset G))
    (rep : Finset G → G) (ΓAdj : Finset G → Finset G → Prop) [DecidableRel ΓAdj]
    (hSspl_c : S_spl.card ≤ 11 * 12 * (q * (2 * c)))
    (hSid_c : S_id.card * (q_id + 1) ≤ V.card)
    (h𝔉_mem : ∀ m : SignedBag G, m.card ≤ 12 → supp m ⊆ V →
      Cost2 E₀ ∅ 6 (signedSum m) → m ∈ 𝔉_all)
    (h𝔉_dec : ∀ m ∈ 𝔉_all, ∃ (P_canc P_pieces : Multiset (SignedBag G)),
      (∀ p ∈ P_canc, ∃ x : G, p = cancelPair x) ∧ (∀ p ∈ P_pieces, p ∈ Pieces) ∧
      P_canc.join + P_pieces.join = m)
    (hLive_spec : ∀ K ∈ Live, K ⊆ V \ SetAside ∧ K.Nonempty ∧
      K.card ≤ q_id ∧ rep K ∈ K)
    (hLive_part : ∀ x ∈ V \ SetAside, ∃! K ∈ Live, x ∈ K)
    (hLive_diff : ∀ K ∈ Live, ∀ u ∈ K, ∀ v ∈ K,
      Cost2 E₀ (S_spl ∪ S_id) r_fine (u - v))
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
        Cost2 E₀ (S_spl ∪ S_id) (2 * r_fine) (c₁ + c₂ - ctr))) :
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
          a - ctr ∈ cost2Ball E₀ (S_spl ∪ S_id) r_cls) ∨
        (∃ K₁ ∈ Live, ∃ K₂ ∈ Live, E_live K₁ K₂ ∧
          a - (rep K₁ + rep K₂) ∈ cost2Ball E₀ (S_spl ∪ S_id) r_cls)) ∧
      Set.InjOn rep ↑Live ∧
      (∀ K₁ ∈ Live, ∀ K₂ ∈ Live, E_live K₁ K₂ →
        ∃ a ∈ A, a - (rep K₁ + rep K₂) ∈ cost2Ball E₀ (S_spl ∪ S_id) r_cls) := by
  classical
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
  obtain ⟨f, hf_sep, hf_tri⟩ := hscore P_fine hP_fine_le
  let F_cls := cost2Ball E₀ P_fine r_cls
  have h0Fcls : (0 : G) ∈ F_cls := zero_mem_cost2Ball h0E₀ _ _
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
    exact mem_cost2Ball_iff.mpr htot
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
      exact mem_cost2Ball_iff.mpr htot
    · left
      refine ⟨ctr, hctr, ?_⟩
      have htot := (hcost.plus he1).up (s := r_cls) h0E₀ Subset.rfl (by omega)
      have heq : (c₁ + c₂ - ctr) + e = a - ctr := by rw [← haeq]; abel
      rw [heq] at htot
      exact mem_cost2Ball_iff.mpr htot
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
  exact ⟨a, haA, mem_cost2Ball_iff.mpr htot⟩

/-- The retained class graph, its exceptional centres, and the witnesses in the respective
enlarged fibres. The relation C records conflicts. -/
def MarkedGraph {G : Type} [AddCommGroup G] [DecidableEq G]
    (A V E₀ : Finset G) (c d q q_id : ℕ) : Prop :=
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
          a - ctr ∈ cost2Ball E₀ (S_spl ∪ S_id) r_cls) ∨
        (∃ K₁ ∈ Live, ∃ K₂ ∈ Live, E_live K₁ K₂ ∧
          a - (rep K₁ + rep K₂) ∈ cost2Ball E₀ (S_spl ∪ S_id) r_cls)) ∧
      Set.InjOn rep ↑Live ∧
      (∀ K₁ ∈ Live, ∀ K₂ ∈ Live, E_live K₁ K₂ →
        ∃ a ∈ A, a - (rep K₁ + rep K₂) ∈ cost2Ball E₀ (S_spl ∪ S_id) r_cls)

/-- Every edge has a point near the sum of the chosen representatives. -/
theorem marked_graph
    {G : Type} [AddCommGroup G] [DecidableEq G]
    (A V E₀ : Finset G) (c d q q_id : ℕ)
    (h0E₀ : 0 ∈ E₀) (hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀) (hU32 : Uniform A 3 2)
    (hcov : A ⊆ V + V + E₀)
    (hc : V.card ≤ c * d) (pc : 0 < c) (pd : 0 < d)
    (hq : (2 * V.card + 1) ^ 12 * d ^ 12 < 4 ^ q)
    (hscore :
      let r_spl := splitRad 12 6 11
      let r_fine := (2 * q_id + 1) * r_spl + 1
      let r_cls := 2 * r_fine + 2
      let P_cap := 11 * 12 * (q * (2 * c)) + V.card / (q_id + 1)
      ∀ P : Finset G, P.card ≤ P_cap → HasScore A (cost2Ball E₀ P r_cls)) :
    MarkedGraph A V E₀ c d q q_id := by
  classical
  let 𝔉_all : Finset (SignedBag G) :=
    (bagsLe V 12).filter fun m => Cost2 E₀ ∅ 6 (signedSum m)
  obtain ⟨S_spl, S_id, SetAside, Pieces, Live, rep, ΓAdj,
      hSspl_c, hSid_c, _, _, h𝔉_dec, _, hLive_spec, hLive_part, hLive_diff,
      hΓ_sym, hΓ_deg, hP1, hP2, NonEdgeCenters, hNEC_card, hNEC_cov⟩ :=
    split_short_relations (C := V) (E₀ := E₀) (P := ∅) (L := 12) (r₀ := 6) (q_id := q_id)
      h0E₀ hsymE₀ (by decide) 𝔉_all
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
    exists_marked_graph A V E₀ c q q_id
      ((2 * q_id + 1) * splitRad 12 6 11 + 1)
      (2 * ((2 * q_id + 1) * splitRad 12 6 11 + 1) + 2)
      (q_id * (1 + 11 * (24 * (24 * d ^ 12 + 1) ^ 11)))
      (1 + q_id * (1 + 11 * (24 * (24 * d ^ 12 + 1) ^ 11)) +
        (q_id * (1 + 11 * (24 * (24 * d ^ 12 + 1) ^ 11))) ^ 2)
      h0E₀ hsymE₀ hU32 hcov rfl rfl hscore S_spl S_id SetAside NonEdgeCenters 𝔉_all
      Pieces Live rep ΓAdj
      hSspl_c hSid_c h𝔉_mem h𝔉_dec hLive_spec hLive_part hLive_diff hΓ_sym hΓ_deg hP1 hP2
      hNEC_cov
  exact ⟨S_spl, S_id, NonEdgeCenters, Live, rep, E_live, C_live,
    hSspl_c, hSid_c, hLive_card, hNEC_card, hrep_V, hEsym, hCsym, hCrefl, hCdeg,
    hEsum, hmatch, hcov_bridge, inj, hit⟩

end Pairs

attribute [local irreducible] cost2Ball Cost2

lemma score_of_marks {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A E P X Y : Finset G} {a b : ℕ} {s δ : ℝ}
    (hE_mem : 0 ∈ E) (hs : 0 ≤ s)
    (hP : δ * s < Real.log ((Nat.card G).minFac : ℝ))
    (he : cost2Ball E P 500 ⊆ signedBall a X + signedBall b Y)
    (hd : (X.card : ℝ) + Y.card ≤ 4 * s)
    (hc : ∀ l : ℕ, (l : ℝ) ≤ s ^ 2 →
      (X.card : ℝ) * Real.log (2 * ((l * a : ℕ) : ℝ) + 1) +
        (Y.card : ℝ) * Real.log (2 * ((l * b : ℕ) : ℝ) + 1) ≤ δ * s)
    (r : ℕ) (hr : 12 * (r : ℝ) ≤ s) :
    HasScore A (cost2Ball E P r) := by
  let n := X.card + Y.card
  rcases two_pool_rational_score_dichotomy A X Y (r * a) (r * b) with
    ⟨x, _, hne, horb⟩ | ⟨f, hsep, htri⟩
  · exfalso
    have hl : ((3 * r * n : ℕ) : ℝ) ≤ s ^ 2 := by
      unfold n
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hr hs,
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) r)]
    have h := log_minFac_le_of_cyclic_orbit hne horb
    rw [show 3 * (r * a) * (X.card + Y.card) = 3 * r * n * a by unfold n; ring,
        show 3 * (r * b) * (X.card + Y.card) = 3 * r * n * b by unfold n; ring] at h
    exact hP.not_ge (h.trans (hc _ hl))
  have inc : cost2Ball E P 1 ⊆ signedBall a X + signedBall b Y :=
    fun x hx => he (mem_cost2Ball_iff.mpr
      ((mem_cost2Ball_iff.mp hx).up hE_mem Subset.rfl (by decide)))
  have hs' : cost2Ball E P r ⊆ signedBall (r * a) X + signedBall (r * b) Y := by
    have h := nsmul_subset_nsmul inc (inc (zero_mem_cost2Ball hE_mem P _)) (le_refl r)
    change r • cost2Ball E P 1 ⊆ r • (signedBall a X + signedBall b Y) at h
    unfold cost2Ball at h ⊢
    simpa only [one_smul, nsmul_add, signedBall_nsmul, mul_one] using h
  exact ⟨f, fun _ hx => hsep _ (hs' hx),
    fun _ hx _ hy _ hz => htri _ (hs' hx) _ (hs' hy) _ (hs' hz)⟩

lemma graph_thresholds {s : ℝ} {q c v : ℕ} (h : v ≤ c * q ^ 3)
    (hq : 7 * 15 ^ 6 ≤ q) (hs : (q : ℝ) ^ 2000 ≤ s) :
    let r : ℕ := 2 * ((2 * q ^ 3 + 1) * splitRad 12 6 11 + 1) + 2
    11 * 12 * (q * (2 * c)) + v / (q ^ 3 + 1) ≤ 300 * q * c ∧
      12 * (r : ℝ) ≤ s := by
  intro r
  have hq' : 1 ≤ q := (by decide : 1 ≤ 7 * 15 ^ 6).trans hq
  constructor
  · have hdiv : v / (q ^ 3 + 1) ≤ c :=
      Nat.div_le_of_le_mul ((h.trans (by rw [mul_comm c]; gcongr; omega)))
    linarith only [hdiv, Nat.mul_le_mul_right c hq']
  · have hr := splitRad_le_pow 12 6 11
    have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ hq'
    have hbound : 12 * r ≤ q ^ 4 := by
      unfold r
      linarith only [Nat.mul_le_mul_left (2 * q ^ 3 + 1) hr, hq3, Nat.mul_le_mul_right (q ^ 3) hq]
    apply le_trans _ ((pow_le_pow_right₀ (by exact_mod_cast hq' : (1 : ℝ) ≤ q)
      (by decide : 4 ≤ 2000)).trans hs)
    exact_mod_cast hbound

/-! ## Peeling and the three-way restriction -/

section Peeling

variable {α : Type*} [DecidableEq α] {G : Type} [AddCommGroup G] [DecidableEq G]

/-- The three-way condition on the union of occupied and conflict edges. -/
def ThreeWay (K : Finset α) (N : α → α → Prop) [DecidableRel N] (d : ℕ) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, ¬N a b → ¬N a c → ¬N b c →
    d < (symmDiff (nbhdIn K N a) (nbhdIn K N b)).card →
    (nbhdIn K N c \ (nbhdIn K N a ∪ nbhdIn K N b)).card ≤ d

/-- The peeled graph retains a cover, a degree budget, and witnesses for every edge outside the
conflict relation. -/
def PeeledGraph (A U F : Finset G) (Δ : ℕ) : Prop :=
  ∃ (K : Finset (Finset G)) (rep : Finset G → G) (Z : Finset G)
      (N C : Finset G → Finset G → Prop),
    let _ := Classical.decRel N
    let _ := Classical.decRel C
    K.card ≤ U.card ∧ Z.card ≤ 1 + U.card + 11 * Δ * U.card ∧
    Set.InjOn rep ↑K ∧ (∀ u ∈ K, rep u ∈ U) ∧
    (∀ u ∈ K, N u u) ∧ (∀ u ∈ K, ∀ v ∈ K, N u v → N v u) ∧
    (∀ u ∈ K, (nbhdIn K C u).card ≤ Δ) ∧
    (∑ u ∈ K, (nbhdIn K N u).card ≤ 2 * A.card + Δ * K.card) ∧
    ThreeWay K N (24 * Δ) ∧
    (∀ a ∈ A, (∃ z ∈ Z, a - z ∈ F) ∨
      ∃ u ∈ K, ∃ v ∈ K, N u v ∧ a - (rep u + rep v) ∈ F) ∧
    ∀ u ∈ K, ∀ v ∈ K, N u v → ¬C u v → ∃ a ∈ A, a - (rep u + rep v) ∈ F

/-- A further set of marks gives a peeled graph with degree parameter `1 + D + D ^ 2`. -/
theorem MarkedGraph.peel {A U E : Finset G} {c d q q_id : ℕ}
    (h : MarkedGraph A U E c d q q_id) :
    let r := 2 * ((2 * q_id + 1) * splitRad 12 6 11 + 1) + 2
    let D := q_id * (1 + 11 * (24 * (24 * d ^ 12 + 1) ^ 11))
    ∃ P : Finset G, P.card ≤ 11 * 12 * (q * (2 * c)) + U.card / (q_id + 1) ∧
      PeeledGraph A U (cost2Ball E P r) (1 + D + D ^ 2) := by
  classical
  intro r D
  obtain ⟨S, T, Z, L, f, B, C, hs, ht, hl, hz, hf, hb, hc, hc0, hcd, hsum, hm,
    hcov, hinj, hw⟩ := h
  let Δ := 1 + D + D ^ 2
  let N (u v : Finset G) := B u v ∨ C u v
  let _ : DecidableRel N := Classical.decRel N
  obtain ⟨K, W, hk, hsize, hmin, hpeel⟩ := peel_to_min_deg_core L B hb (10 * Δ)
  let Y := W.image (fun p => f p.1 + f p.2)
  have hwt : T.card ≤ U.card / (q_id + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr ht
  have hc' (x) (hx : x ∈ K) : (nbhdIn K C x).card ≤ Δ :=
    (card_le_card (filter_subset_filter _ hk)).trans (hcd _ (hk hx))
  have hZ : (Z ∪ Y).card ≤ 1 + U.card + 11 * Δ * U.card := by
    have hy : Y.card ≤ 10 * Δ * L.card := card_image_le.trans hsize
    change Z.card ≤ 1 + L.card + L.card * Δ at hz
    linarith only [card_union_le Z Y, hy, hz, hl, Nat.mul_le_mul_left Δ hl]
  refine ⟨S ∪ T, (card_union_le S T).trans (Nat.add_le_add hs hwt), K, f, Z ∪ Y, N, C,
    (card_le_card hk).trans hl, hZ, ?_, fun _ hx => hf _ (hk hx), fun _ hx =>
      Or.inr (hc0 _ (hk hx)),
    ?_, hc', ?_, ?_, ?_, ?_⟩
  · exact hinj.mono (coe_subset.mpr hk)
  · exact fun x hx y hy h => h.imp (hb x (hk hx) y (hk hy)) (hc x (hk hx) y (hk hy))
  · have hle (x) (hx : x ∈ K) : (nbhdIn K N x).card ≤ (nbhdIn L B x).card + Δ := by
      have hsub : nbhdIn K N x ⊆ nbhdIn L B x ∪ nbhdIn K C x := by
        intro y h
        obtain ⟨hy, h | h⟩ := mem_filter.mp h
        · exact mem_union_left _ (mem_filter.mpr ⟨hk hy, h⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨hy, h⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (hc' x hx) _))
    apply (sum_le_sum hle).trans
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm K.card]
    exact Nat.add_le_add_right ((sum_le_sum_of_subset hk).trans hsum) _
  · have hrig := det_three_way_rigidity K B C
      (fun _ hx _ hy => hb _ (hk hx) _ (hk hy))
      (fun _ hx _ hy => hc _ (hk hx) _ (hk hy))
      (fun _ hx => hc0 _ (hk hx)) Δ hc'
      (fun _ ha _ hb _ hc _ hx _ hy _ hz =>
        hm _ (hk ha) _ (hk hb) _ (hk hc) _ (hk hx) _ (hk hy) _ (hk hz))
    intro a ha b hb c hc hab hac hbc
    have hm (x) (hx : x ∈ K) : x ∈ K.filter (fun u => 10 * Δ < (nbhdIn K B u).card) :=
      mem_filter.mpr ⟨hx, hmin x hx⟩
    have ne {x y} (hx : x ∈ K) (h : ¬N x y) : x ≠ y := by
      rintro rfl
      exact h (Or.inr (hc0 _ (hk hx)))
    have sh (x) : nbhdIn K N x = @nbhdIn _ K (fun u v => B u v ∨ C u v)
        (fun _ _ => instDecidableOr) x := by
      ext y
      simp only [nbhdIn, mem_filter, N]
    rw [sh, sh, sh]
    exact hrig a (hm a ha) b (hm b hb) c (hm c hc) (ne ha hab) (ne ha hac) (ne hb hbc) hab hac
      hbc
  · intro a ha
    rcases hcov _ ha with ⟨z, he, hz⟩ | ⟨x, hx, y, hy, hb, he⟩
    · exact Or.inl ⟨z, mem_union_left _ he, hz⟩
    rcases hpeel _ hx _ hy hb with ⟨hx, hy⟩ | h | h
    · exact Or.inr ⟨x, hx, y, hy, Or.inl hb, he⟩
    · exact Or.inl ⟨_, mem_union_right _ (mem_image_of_mem _ h), he⟩
    exact Or.inl ⟨_, mem_union_right _ (mem_image_of_mem _ h),
      by simpa only [add_comm (f y) (f x)] using he⟩
  · exact fun _ hx _ hy hnc h => hw _ (hk hx) _ (hk hy) (hnc.resolve_right h)

end Peeling

/-! ## The two minimum-degree pivots -/

section Pivots

variable {α : Type*} [DecidableEq α]

variable {V R W I K J : Finset α} {N : α → α → Prop} [DecidableRel N] {d : ℕ}

/-- The usual degree bounds hold at minimum-degree pivots. When changing the pivot, retain the
available lower bounds and allow more missing incidences without increasing the number of extra
edges. -/
structure PivotParts (V : Finset α) (N : α → α → Prop) [DecidableRel N]
    (d : ℕ) (W I K J : Finset α) (u : ℕ := W.card) (v : ℕ := K.card)
    (e : ℕ := 0) : Prop where
  cover : W ∪ I ∪ (K ∪ J) = V
  first : Disjoint W I
  second : Disjoint K J
  cross : Disjoint (W ∪ I) (K ∪ J)
  degree : ∀ x ∈ V, u ≤ (nbhdIn V N x).card
  internal : ∀ x ∈ K ∪ J, v ≤ (nbhdIn (K ∪ J) N x).card
  wing₁ : ∀ x ∈ I, (W \ nbhdIn V N x).card ≤ d + e ∧ (nbhdIn V N x \ W).card ≤ d
  wing₂ : ∀ x ∈ J, (K \ nbhdIn V N x).card ≤ d + e ∧ (nbhdIn J N x).card ≤ d

/-- Choose the first pivot freely and minimize the second internal degree. -/
lemma ThreeWay.pivot_at (h : ThreeWay V N d)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x)
    {a : α} (ha : a ∈ V) {u : ℕ} (hmin : ∀ x ∈ V, u ≤ (nbhdIn V N x).card) :
    let W := nbhdIn V N a
    let I := (V \ W).filter (fun x => (symmDiff W (nbhdIn V N x)).card ≤ d)
    ∃ K J, PivotParts V N d W I K J u := by
  intro W I
  let R := V \ (W ∪ I)
  have hsub : W ∪ I ⊆ V := union_subset (filter_subset _ _)
    (Subset.trans (filter_subset _ _) sdiff_subset)
  have hdis : Disjoint W I :=
    disjoint_left.mpr fun _ hw hi => (mem_sdiff.mp (mem_filter.mp hi).1).2 hw
  have hi (x) (hx : x ∈ I) : (W \ nbhdIn V N x).card ≤ d ∧ (nbhdIn V N x \ W).card ≤ d := by
    have he := (mem_filter.mp hx).2
    rw [Finset.symmDiff_def] at he
    exact ⟨(card_le_card subset_union_left).trans he,
      (card_le_card subset_union_right).trans he⟩
  have hcross : Disjoint (W ∪ I) R :=
    disjoint_left.mpr fun x hx hr => (mem_sdiff.mp hr).2 hx
  have hall : W ∪ I ∪ R = V := union_sdiff_of_subset hsub
  rcases R.eq_empty_or_nonempty with hr | hr
  · rw [hr, union_empty] at hall
    exact ⟨∅, ∅, by
      refine ⟨by simpa using hall, hdis, by simp, by simp, hmin, by simp, hi, by simp⟩⟩
  obtain ⟨b, hb, hmin'⟩ := exists_min_image R (fun x => (nbhdIn R N x).card) hr
  let K := nbhdIn R N b
  let J := R \ K
  have hsplit : K ∪ J = R := union_sdiff_of_subset (filter_subset _ _)
  refine ⟨K, J, ?_, hdis, ?_, ?_, hmin, ?_, hi, ?_⟩
  · rw [hsplit, hall]
  · exact disjoint_left.mpr fun x hx hj => (mem_sdiff.mp hj).2 hx
  · rwa [hsplit]
  · rw [hsplit]
    exact hmin'
  intro j hj
  obtain ⟨hjR, hjK⟩ := mem_sdiff.mp hj
  have outside (x) (hx : x ∈ R) :
      x ∈ V ∧ ¬ N a x ∧ d < (symmDiff W (nbhdIn V N x)).card := by
    obtain ⟨hxV, hn⟩ := mem_sdiff.mp hx
    have hxW : x ∉ W := fun h => hn (mem_union_left _ h)
    refine ⟨hxV, fun e => hxW (mem_filter.mpr ⟨hxV, e⟩), ?_⟩
    exact lt_of_not_ge fun e => hn (mem_union_right _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hxV, hxW⟩, e⟩))
  obtain ⟨hbV, hab, hdb⟩ := outside b hb
  obtain ⟨hjV, haj, hdj⟩ := outside j hjR
  have hbj : ¬ N b j := fun e => hjK (mem_filter.mpr ⟨hjR, e⟩)
  constructor
  · apply le_trans (card_le_card _) (h a ha j hjV b hbV haj hab (mt (hsym _ hjV _ hbV) hbj) hdj)
    intro x hx
    obtain ⟨hK, hn⟩ := mem_sdiff.mp hx
    obtain ⟨hR, hbx⟩ := mem_filter.mp hK
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hR).1, hbx⟩, fun hm =>
      (mem_union.mp hm).elim (fun e => (mem_sdiff.mp hR).2 (mem_union_left _ e)) hn⟩
  · apply le_trans (card_le_card _) (h a ha b hbV j hjV hab haj hbj hdb)
    intro x hx
    obtain ⟨hJ, hjx⟩ := mem_filter.mp hx
    obtain ⟨hR, hn⟩ := mem_sdiff.mp hJ
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hR).1, hjx⟩, ?_⟩
    intro hm
    rcases mem_union.mp hm with hw | hB
    · exact (mem_sdiff.mp hR).2 (mem_union_left _ hw)
    exact hn (mem_filter.mpr ⟨hR, (mem_filter.mp hB).2⟩)

/-- A symmetric relation satisfying the three-way alternative admits a partition by pivots. -/
theorem ThreeWay.pivots (h : ThreeWay V N d)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x) :
    ∃ W I K J, PivotParts V N d W I K J := by
  rcases V.eq_empty_or_nonempty with hv | hv
  · subst V
    exact ⟨∅, ∅, ∅, ∅, by constructor <;> simp⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image V (fun x => (nbhdIn V N x).card) hv
  obtain ⟨K, J, hp⟩ := ThreeWay.pivot_at h hsym ha hmin
  exact ⟨_, _, K, J, hp⟩

/-- Number of ordered incidences from S to T, with a loop counted once. -/
def incidences (N : α → α → Prop) [DecidableRel N] (S T : Finset α) : ℕ :=
  ∑ x ∈ S, (nbhdIn T N x).card

variable {S T U : Finset α}

omit [DecidableEq α] in
/-- Reversing every edge preserves the incidence count of a symmetric relation. -/
private lemma incidences_comm (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x)
    (hs : S ⊆ V) (ht : T ⊆ V) : incidences N S T = incidences N T S := by
  unfold incidences nbhdIn
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => sum_congr rfl fun x hx => ?_
  have he : N x y ↔ N y x := ⟨hsym _ (hs hx) _ (ht hy), hsym _ (ht hy) _ (hs hx)⟩
  simp [he]

/-- Incidences add over disjoint sets of sources. -/
private lemma incidences_union_left (h : Disjoint S T) :
    incidences N (S ∪ T) U = incidences N S U + incidences N T U := by
  exact sum_union h

/-- Incidences add over disjoint sets of targets. -/
private lemma incidences_union_right (h : Disjoint S T) :
    incidences N U (S ∪ T) = incidences N U S + incidences N U T := by
  unfold incidences nbhdIn
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by
    rw [filter_union, card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

omit [DecidableEq α] in
/-- A lower degree bound gives a lower bound on the number of incidences. -/
private lemma le_incidences_of_min_degree {m : ℕ} (h : ∀ x ∈ S, m ≤ (nbhdIn T N x).card) :
    m * S.card ≤ incidences N S T := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum h

omit [DecidableEq α] in
/-- An upper degree bound gives an upper bound on the number of incidences. -/
private lemma incidences_le_of_max_degree (h : ∀ x ∈ S, (nbhdIn T N x).card ≤ d) :
    incidences N S T ≤ d * S.card := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum h

omit [DecidableEq α] in
/-- Twice the incidences from a subset are bounded by the total plus those inside it. -/
private lemma incidences_cut_le (hs : S ⊆ V) (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x) :
    2 * incidences N S V ≤ incidences N V V + incidences N S S := by
  classical
  have hd : Disjoint S (V \ S) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have eq : incidences N V V = incidences N S V + incidences N (V \ S) V := by
    simpa only [union_sdiff_of_subset hs] using incidences_union_left (N := N) (U := V) hd
  have heq : incidences N S V = incidences N S S + incidences N S (V \ S) := by
    simpa only [union_sdiff_of_subset hs] using incidences_union_right (N := N) (U := S) hd
  have hl : incidences N S (V \ S) ≤ incidences N (V \ S) V := by
    rw [incidences_comm hsym hs sdiff_subset]
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ hs)
  omega

/-- Finite form of the three degree inequalities. The errors count the incidences of the
independent parts which do not go to the prescribed core. -/
theorem PivotParts.degree_inequalities (h : PivotParts V N d W I K J)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x) :
    let M := ∑ x ∈ V, (nbhdIn V N x).card
    W.card ^ 2 + K.card ^ 2 + W.card * I.card + K.card * J.card ≤ M ∧
    2 * W.card * I.card + K.card * (K.card + J.card) ≤ M + d * I.card ∧
    2 * (W.card * I.card + max W.card K.card * J.card) ≤
      M + d * (2 * I.card + J.card) := by
  intro M
  have hs : W ∪ I ⊆ V := by rw [← h.cover]; exact subset_union_left
  have ht : K ∪ J ⊆ V := by rw [← h.cover]; exact subset_union_right
  have hw : W ⊆ V := Subset.trans subset_union_left hs
  have hi : I ⊆ V := Subset.trans subset_union_right hs
  have hj : J ⊆ V := Subset.trans subset_union_right ht
  have eq : M = incidences N W V + incidences N I V + incidences N (K ∪ J) V := by
    change incidences N V V = _
    rw [← incidences_union_left h.first, ← incidences_union_left h.cross, h.cover]
  have hw' : W.card * W.card ≤ incidences N W V :=
    le_incidences_of_min_degree fun x hx => h.degree _ (hw hx)
  have hi' : W.card * I.card ≤ incidences N I V :=
    le_incidences_of_min_degree fun x hx => h.degree _ (hi hx)
  have hmin (x) (hx : x ∈ K ∪ J) : K.card ≤ (nbhdIn V N x).card :=
    (h.internal _ hx).trans (card_le_card (filter_subset_filter _ ht))
  have hk' := le_incidences_of_min_degree hmin
  rw [card_union_of_disjoint h.second] at hk'
  refine ⟨by linarith only [hw', hi', hk', eq], ?_, ?_⟩
  · have hwi : W.card * I.card ≤ incidences N W V + d * I.card := by
      have hincidences_le : incidences N I W ≤ incidences N W V := by
        rw [incidences_comm hsym hi hw]
        exact sum_le_sum fun x _ => card_le_card (filter_subset_filter _ hi)
      apply le_trans _ (Nat.add_le_add_right hincidences_le _)
      rw [mul_comm W.card, mul_comm d, ← smul_eq_mul, ← smul_eq_mul, ← sum_const,
        ← sum_const, incidences, ← sum_add_distrib]
      refine sum_le_sum fun x hx => ?_
      have hsub : W ⊆ nbhdIn W N x ∪ (W \ nbhdIn V N x) := by
        intro y hy
        by_cases hxy : N x y
        · exact mem_union_left _ (mem_filter.mpr ⟨hy, hxy⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨hy, fun hym => hxy (mem_filter.mp hym).2⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (h.wing₁ _ hx).1 _))
    linarith only [hwi, hi', hk', eq]
  · have hij : Disjoint I J := h.cross.mono subset_union_right subset_union_right
    have hj' : max W.card K.card * J.card ≤ incidences N J V :=
      le_incidences_of_min_degree fun x hx =>
        max_le (h.degree _ (hj hx)) (hmin _ (mem_union_right _ hx))
    have hbad : incidences N I (I ∪ J) ≤ d * I.card := by
      refine incidences_le_of_max_degree fun x hx => le_trans (card_le_card ?_) (h.wing₁ _ hx).2
      intro y hy
      obtain ⟨hy, hxy⟩ := mem_filter.mp hy
      have hny : y ∉ W := by
        intro hyw
        rcases mem_union.mp hy with hy | hy
        · exact disjoint_left.mp h.first hyw hy
        exact disjoint_left.mp h.cross (mem_union_left _ hyw) (mem_union_right _ hy)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(union_subset hi hj) hy, hxy⟩, hny⟩
    have hcut := incidences_cut_le (union_subset hi hj) hsym
    have hJJ : incidences N J J ≤ d * J.card :=
      incidences_le_of_max_degree fun _ hx => (h.wing₂ _ hx).2
    rw [incidences_union_left hij, incidences_union_left hij,
      incidences_union_right hij (U := J), incidences_comm hsym hj hi] at hcut
    have hIJ : incidences N I J ≤ incidences N I (I ∪ J) := by
      rw [incidences_union_right hij]
      omega
    change 2 * _ ≤ M + _ at hcut
    linarith only [hcut, hbad, hJJ, hIJ, hi', hj']

end Pivots

end TripleSums
