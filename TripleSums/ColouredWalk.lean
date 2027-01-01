/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Balls

/-!
Cancelling trails of the same colour gives an injective encoding and yields a basis from the
available supply. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise

section Trail

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G]
  {B P : Finset G} {x : ι → G} {I : Finset ι} {r d : ℕ} {μ : G → ℕ}

/-- An undirected edge of colour `z` with allowable signed error in `P`. -/
def Edge (P : Finset G) (z a b : G) : Prop :=
  z - (a - b) ∈ P ∨ z - (b - a) ∈ P

omit [DecidableEq G] in
lemma Edge.flip {z a b : G} (h : Edge P z a b) : Edge P z b a := h.symm

/-- Weighted vertex-cover supply: every cover of all `z`-edges on `B` has `μ`-weight ≥ `d`. -/
def WeightedSupply (B P : Finset G) (μ : G → ℕ) (d : ℕ) (z : G) : Prop :=
  ∀ S : Finset G,
    (∀ a ∈ B, ∀ b ∈ B, Edge P z a b → a ∈ S ∨ b ∈ S) → d ≤ ∑ a ∈ S, μ a

private noncomputable def incident (B P : Finset G) (x : ι → G) (I : Finset ι) (a : G) :
    Finset ι :=
  open scoped Classical in I.filter fun i => ∃ b ∈ B, Edge P (x i) a b

/-- Either some nonempty induced subgraph has more than `r` incident colours at each
vertex, or the colour classes have vertex covers of total weight at most `r` times the
weight of the graph. -/
private theorem peel {G ι : Type*} [AddCommGroup G]
    (μ : G → ℕ) (B P : Finset G) (x : ι → G) (I : Finset ι) (r : ℕ) :
    (∃ U ⊆ B, U.Nonempty ∧ ∀ a ∈ U, r < (incident U P x I a).card) ∨
      ∃ f : ι → Finset G, (∑ i ∈ I, ∑ a ∈ f i, μ a) ≤ r * (∑ a ∈ B, μ a) ∧
        ∀ i ∈ I, ∀ a ∈ B, ∀ b ∈ B, Edge P (x i) a b → a ∈ f i ∨ b ∈ f i := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hn : B.Nonempty
    · by_cases hh : ∀ a ∈ B, r < (incident B P x I a).card
      · exact .inl ⟨B, subset_rfl, hn, hh⟩
      push Not at hh
      obtain ⟨v, hv, hdeg⟩ := hh
      rcases ih (B.erase v) (erase_ssubset hv) with ⟨U, hU, h⟩ | ⟨f, hf, ht⟩
      · exact .inl ⟨U, hU.trans (erase_subset _ _), h⟩
      let D := incident B P x I v
      let g := fun i => if i ∈ D then insert v (f i) else f i
      have hs (i) : f i ⊆ g i := by unfold g; split <;> simp
      refine .inr ⟨g, ?_, ?_⟩
      · have hd : D ⊆ I := filter_subset _ _
        have hd' : ∑ i ∈ I, (if i ∈ D then μ v else 0) = D.card * μ v := by
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hd]
          simp
        calc
          _ ≤ ∑ i ∈ I, ((∑ a ∈ f i, μ a) + if i ∈ D then μ v else 0) := by
            apply sum_le_sum
            intro i _
            unfold g
            split
            · by_cases hi : v ∈ f i
              · rw [insert_eq_of_mem hi]; omega
              · rw [sum_insert hi, add_comm]
            · omega
          _ ≤ r * (∑ a ∈ B.erase v, μ a) + r * μ v := by
            rw [sum_add_distrib, hd']
            exact Nat.add_le_add hf (Nat.mul_le_mul_right _ hdeg)
          _ = _ := by rw [← Nat.left_distrib, sum_erase_add _ _ hv]
      · intro i hi a ha b hb h
        by_cases he : a = v
        · subst a
          have hD : i ∈ D := mem_filter.mpr ⟨hi, b, hb, h⟩
          exact .inl (by simp [g, hD])
        by_cases he' : b = v
        · subst b
          have hD : i ∈ D := mem_filter.mpr ⟨hi, a, ha, h.flip⟩
          exact .inr (by simp [g, hD])
        exact (ht i hi a (mem_erase.mpr ⟨he, ha⟩) b (mem_erase.mpr ⟨he', hb⟩) h).imp
          (fun h => hs _ h) (fun h => hs _ h)
    · right
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => ∅, by simp, by simp⟩

/-- A sufficiently large weighted supply forces a nonempty induced subgraph with
more than `r` incident colours at each vertex. -/
private theorem core {G ι : Type*} [AddCommGroup G]
    {B P : Finset G} {x : ι → G} {I : Finset ι} {r d : ℕ} {μ : G → ℕ}
    (hs : ∀ i ∈ I, WeightedSupply B P μ d (x i))
    (h : r * (∑ a ∈ B, μ a) < I.card * d) :
    ∃ U ⊆ B, U.Nonempty ∧ ∀ a ∈ U, r < (incident U P x I a).card := by
  rcases peel μ B P x I r with hc | ⟨f, hf, ht⟩
  · exact hc
  have h' : (∑ _i ∈ I, d) ≤ ∑ i ∈ I, ∑ a ∈ f i, μ a :=
    sum_le_sum fun i hi => hs i hi _ (ht i hi)
  simp only [sum_const, smul_eq_mul] at h'
  omega

/-- One can choose `m` distinct colours outside `L` whose signed sum joins `a` to a
vertex of `U` up to an error in `m • P`. -/
private theorem trail [DecidableEq ι] {U : Finset G} {L : Finset ι}
    (hs : -P = P) (hc : ∀ a ∈ U, r < (incident U P x I a).card)
    {m : ℕ} (hm : L.card + m ≤ r + 1) {a : G} (ha : a ∈ U) :
    ∃ S ⊆ I \ L, S.card = m ∧ ∃ T ⊆ S, ∃ b ∈ U, ∃ e ∈ m • P,
      ∑ i ∈ S, x i = a - b + e + 2 • (∑ i ∈ T, x i) := by
  classical
  induction m generalizing a L with
  | zero =>
    exact ⟨∅, empty_subset _, rfl, ∅, subset_rfl, a, ha, 0, by simp, by simp⟩
  | succ m ih =>
    have hn : ¬ incident U P x I a ⊆ L := fun h => by
      have := card_le_card h
      have := hc a ha
      omega
    obtain ⟨i, hi, hL⟩ := not_subset.mp hn
    obtain ⟨hi, b, hb, h⟩ := mem_filter.mp hi
    have hh : (insert i L).card + m ≤ r + 1 := by rw [card_insert_of_notMem hL]; omega
    obtain ⟨S, hS, hcS, T, hT, c, hc', e, he, heq⟩ := ih hh hb
    have hni : i ∉ S := fun h => (mem_sdiff.mp (hS h)).2 (mem_insert_self _ _)
    have hti : i ∉ T := fun h => hni (hT h)
    have hsub : S ⊆ I \ L := hS.trans (fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,
      fun h' => (mem_sdiff.mp h).2 (mem_insert_of_mem h')⟩)
    refine ⟨insert i S, insert_subset (mem_sdiff.mpr ⟨hi, hL⟩) hsub, by
      rw [card_insert_of_notMem hni, hcS], ?_⟩
    rw [succ_nsmul, sum_insert hni, heq]
    rcases h with h | h
    · exact ⟨T, hT.trans (subset_insert _ _), c, hc', _, add_mem_add he h, by abel⟩
    · have h' : -(x i - (b - a)) ∈ P := hs ▸ neg_mem_neg h
      exact ⟨insert i T, insert_subset_insert i hT, c, hc', _, add_mem_add he h',
        by rw [sum_insert hti]; abel⟩

/-- A weighted supply lower bound produces a trail of `r + 1` distinct colours. -/
theorem one_trail (hp : -P = P) (hs : ∀ i ∈ I, WeightedSupply B P μ d (x i))
    (h : r * (∑ a ∈ B, μ a) < I.card * d) :
    ∃ S ⊆ I, S.card = r + 1 ∧ ∃ T ⊆ S, 2 * T.card ≤ S.card ∧
      ∃ b ∈ B - B, ∃ e ∈ S.card • P,
        ∑ i ∈ S, x i = b + e + 2 • (∑ i ∈ T, x i) := by
  classical
  obtain ⟨U, hU, ⟨a, ha⟩, hc⟩ := core hs h
  obtain ⟨S, hS, hcS, T, hT, b, hb, e, he, heq⟩ :=
    trail (L := ∅) (m := r + 1) hp hc (by simp) ha
  refine ⟨S, hS.trans sdiff_subset, hcS, ?_⟩
  rw [hcS]
  by_cases hle : 2 * T.card ≤ r + 1
  · exact ⟨T, hT, hle, _, sub_mem_sub (hU ha) (hU hb), e, he, heq⟩
  have hr := card_sdiff_add_card_eq_card hT
  have he' : -e ∈ (r + 1) • P := by rw [← hp, neg_nsmul]; exact neg_mem_neg he
  refine ⟨S \ T, sdiff_subset, by omega, _, sub_mem_sub (hU hb) (hU ha), -e, he', ?_⟩
  rw [sum_sdiff_eq_sub hT, heq]
  abel

end Trail

section BasisExtraction

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private abbrev Colour := Bool × Bool
private abbrev Word (B : Finset G) := ↥B → Colour

private def paint {B : Finset G} (w : Word B) (z : G) : Colour :=
  if h : z ∈ B then w ⟨z, h⟩ else (false, false)

omit [AddCommGroup G] in
private lemma popular_colour {B : Finset G} (w : Word B) :
    ∃ col : Colour, B.card ≤ 4 * (B.filter fun z => paint w z = col).card := by
  let s (col : Colour) := (B.filter fun z => paint w z = col).card
  obtain ⟨col, _, hmax⟩ := Finset.univ.exists_max_image s Finset.univ_nonempty
  refine ⟨col, ?_⟩
  have hmaps : ∀ z ∈ B, paint w z ∈ (Finset.univ : Finset Colour) :=
    fun _ _ => Finset.mem_univ _
  calc B.card = ∑ i : Colour, s i := Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _i : Colour, s col := Finset.sum_le_sum hmax
    _ = 4 * s col := by simp [Colour]

private lemma nsmul_subset_signedBall {P : Finset G} (k : ℕ) :
    k • P ⊆ ballOn P k := by
  induction k with
  | zero =>
    intro x hx
    rw [zero_nsmul, Finset.mem_zero] at hx
    rw [hx]
    exact zero_mem_ballOn P 0
  | succ k ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    exact add_mem_ballOn (ih ha) (mem_ballOn_one hb)

private structure TrailRec (B B_val P : Finset G) (L : ℕ) (w : Word B) where
  diff : G
  hdiff : diff ∈ B_val - B_val
  col : Colour
  Ppos : Finset G
  Pneg : Finset G
  hpos : Ppos ⊆ B
  hneg : Pneg ⊆ B
  hmono : ∀ z ∈ Ppos ∪ Pneg, paint w z = col
  hdis : Disjoint Ppos Pneg
  herr : (∑ z ∈ Ppos, z) - (∑ z ∈ Pneg, z) - diff ∈ ballOn P L

private def TrailRec.encode {B B_val P : Finset G} {L : ℕ} {w : Word B}
    (rec : TrailRec B B_val P L w) (bits : ↥rec.Ppos → Bool) : Word B :=
  fun z =>
    if h : z.val ∈ rec.Ppos then (true, bits ⟨z.val, h⟩)
    else if z.val ∈ rec.Pneg then (false, false)
    else w z

private lemma TrailRec.no_cross {B B_val P : Finset G} {L : ℕ} {w v : Word B}
    {r₁ : TrailRec B B_val P L w} {r₂ : TrailRec B B_val P L v}
    {b₁ : ↥r₁.Ppos → Bool} {b₂ : ↥r₂.Ppos → Bool}
    (heq : r₁.encode b₁ = r₂.encode b₂) : Disjoint r₁.Ppos r₂.Pneg := by
  refine disjoint_left.mpr fun z hz₁ hz₂ => ?_
  have hnot₂ := disjoint_left.mp r₂.hdis.symm hz₂
  have hfun := congrFun heq ⟨z, r₁.hpos hz₁⟩
  simp [TrailRec.encode, hz₁, hz₂, hnot₂] at hfun

private lemma TrailRec.encode_inj {B B_val P : Finset G} {L : ℕ} {w : Word B}
    (rec : TrailRec B B_val P L w) : Function.Injective rec.encode := by
  intro b₁ b₂ heq
  funext z
  simpa [TrailRec.encode, z.prop] using congrFun heq ⟨z.val, rec.hpos z.prop⟩

/-- From uniform weighted supply `d` over `(B_val, μ)` of total weight `M_tot`, extracts `B ⊆
D` of size at most `(16 * M_tot / d) * (3 + 2 * log M_tot / log 2)` covering `D` inside `ballOn
B |B| + ballOn P (2 * |D|)`. -/
theorem exists_basis_of_supply
    (D P : Finset G) (hPsym : -P = P)
    (B_val : Finset G) (μ : G → ℕ) (M_tot d : ℕ)
    (hM : M_tot = ∑ g ∈ B_val, μ g) (hMpos : 1 ≤ M_tot) (hd : 1 ≤ d)
    (hsup : ∀ z ∈ D, WeightedSupply B_val P μ d z) :
    ∃ B ⊆ D,
      (B.card : ℝ) ≤ (16 * (M_tot : ℝ) / (d : ℝ)) *
        (3 + 2 * Real.log (M_tot : ℝ) / Real.log 2) ∧
      D ⊆ ballOn B B.card + ballOn P (2 * D.card) := by
  classical
  -- Choose maximal subset `B ⊆ D` with separated subset sums.
  let Sep (S : Finset G) : Prop :=
    ∀ U₁ ⊆ S, ∀ U₂ ⊆ S,
      (∑ x ∈ U₁, x) - (∑ x ∈ U₂, x) ∈ ballOn P (2 * D.card) → U₁ = U₂
  let Fam := D.powerset.filter Sep
  have hFam_ne : Fam.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun U₁ hmem_left U₂ hmem_right _ => by
      rw [Finset.subset_empty.mp hmem_left, Finset.subset_empty.mp hmem_right]⟩⟩
  obtain ⟨B, hBFam, hBmax⟩ := Fam.exists_max_image Finset.card hFam_ne
  obtain ⟨hBD_pow, hBsep⟩ := Finset.mem_filter.mp hBFam
  have hBD : B ⊆ D := Finset.mem_powerset.mp hBD_pow
  -- Cover every `z ∈ D` by `ballOn B |B| + ballOn P (2 * |D|)`.
  have hcov : D ⊆ ballOn B B.card + ballOn P (2 * D.card) := by
    intro z hzD
    by_cases hzB : z ∈ B
    · have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨z, hzB⟩
      refine Finset.mem_add.mpr ⟨z, ballOn_mono Subset.rfl hBpos (mem_ballOn_one hzB),
        0, zero_mem_ballOn P (2 * D.card), by abel⟩
    · have hnot : ¬ Sep (insert z B) := by
        intro hsep
        have hmem : insert z B ∈ Fam := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzD hBD), hsep⟩
        have hle := hBmax (insert z B) hmem
        rw [Finset.card_insert_of_notMem hzB] at hle
        omega
      unfold Sep at hnot
      push Not at hnot
      obtain ⟨U₁, hU₁, U₂, hU₂, herr, hne⟩ := hnot
      let V₁ := U₁ \ U₂
      let V₂ := U₂ \ U₁
      have hdis : Disjoint V₁ V₂ := disjoint_sdiff_sdiff
      have hsub_eq :
          (∑ x ∈ V₁, x) - (∑ x ∈ V₂, x) = (∑ x ∈ U₁, x) - (∑ x ∈ U₂, x) :=
            by
        have hV₁_mem : (∑ x ∈ V₁, x) + ∑ x ∈ U₁ ∩ U₂, x = ∑ x ∈ U₁, x := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U₁ U₂),
            Finset.sdiff_union_inter]
        have hV₂_mem : (∑ x ∈ V₂, x) + ∑ x ∈ U₂ ∩ U₁, x = ∑ x ∈ U₂, x := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U₂ U₁),
            Finset.sdiff_union_inter]
        rw [← hV₁_mem, ← hV₂_mem, Finset.inter_comm U₂ U₁]
        abel
      have hVerr : (∑ x ∈ V₁, x) - (∑ x ∈ V₂, x) ∈ ballOn P (2 * D.card) := by
        rwa [hsub_eq]
      have hVne : V₁ ≠ V₂ := by
        intro hveq
        apply hne
        ext x
        have hx := Finset.ext_iff.mp hveq x
        simp only [V₁, V₂, Finset.mem_sdiff] at hx
        tauto
      have hz_mem : z ∈ V₁ ∨ z ∈ V₂ := by
        by_contra hneither
        push Not at hneither
        have hV₁B : V₁ ⊆ B := fun x hx => by
          rcases Finset.mem_insert.mp (hU₁ (Finset.sdiff_subset hx)) with rfl | hxB
          · exact absurd hx hneither.1
          · exact hxB
        have hV₂B : V₂ ⊆ B := fun x hx => by
          rcases Finset.mem_insert.mp (hU₂ (Finset.sdiff_subset hx)) with rfl | hxB
          · exact absurd hx hneither.2
          · exact hxB
        exact hVne (hBsep V₁ hV₁B V₂ hV₂B hVerr)
      have hsum_ball : ∀ (S₁ S₂ : Finset G), S₁ ⊆ B → S₂ ⊆ B →
          Disjoint S₁ S₂ →
          (∑ x ∈ S₁, x) - (∑ x ∈ S₂, x) ∈ ballOn B B.card := by
        intro S₁ S₂ hS₁ hS₂ hd₁₂
        have hcardS₁_mem : ∑ x ∈ S₁, x ∈ ballOn B S₁.card := by
          have := sum_mem_signedBall S₁ id B 1
            (fun x hx => mem_ballOn_one (hS₁ hx))
          simpa using this
        have hcardS₂_mem : ∑ x ∈ S₂, x ∈ ballOn B S₂.card := by
          have := sum_mem_signedBall S₂ id B 1
            (fun x hx => mem_ballOn_one (hS₂ hx))
          simpa using this
        have hsub := sub_mem_ballOn hcardS₁_mem hcardS₂_mem
        have hcard : S₁.card + S₂.card ≤ B.card := by
          rw [← Finset.card_union_of_disjoint hd₁₂]
          exact Finset.card_le_card (Finset.union_subset hS₁ hS₂)
        exact ballOn_mono Subset.rfl hcard hsub
      rcases hz_mem with hz₁ | hz₂
      · have hnz₂ : z ∉ V₂ := disjoint_left.mp hdis hz₁
        have hV₁'B : V₁.erase z ⊆ B := fun x hx => by
          have hne' := (Finset.mem_erase.mp hx).1
          rcases Finset.mem_insert.mp (hU₁ (Finset.sdiff_subset (Finset.mem_erase.mp hx).2)) with
            rfl | hxB
          · exact absurd rfl hne'
          · exact hxB
        have hV₂B : V₂ ⊆ B := fun x hx => by
          rcases Finset.mem_insert.mp (hU₂ (Finset.sdiff_subset hx)) with rfl | hxB
          · exact absurd hx hnz₂
          · exact hxB
        have hz_eq : z = ((∑ x ∈ V₂, x) - ∑ x ∈ V₁.erase z, x) +
            ((∑ x ∈ V₁, x) - ∑ x ∈ V₂, x) := by
          rw [← Finset.add_sum_erase V₁ (fun x => x) hz₁]; abel
        rw [hz_eq]
        exact Finset.add_mem_add
          (hsum_ball V₂ (V₁.erase z) hV₂B hV₁'B
            (hdis.symm.mono_right (Finset.erase_subset _ _)))
          hVerr
      · have hnz₁ : z ∉ V₁ := disjoint_right.mp hdis hz₂
        have hV₂'B : V₂.erase z ⊆ B := fun x hx => by
          have hne' := (Finset.mem_erase.mp hx).1
          rcases Finset.mem_insert.mp (hU₂ (Finset.sdiff_subset (Finset.mem_erase.mp hx).2)) with
            rfl | hxB
          · exact absurd rfl hne'
          · exact hxB
        have hV₁B : V₁ ⊆ B := fun x hx => by
          rcases Finset.mem_insert.mp (hU₁ (Finset.sdiff_subset hx)) with rfl | hxB
          · exact absurd hx hnz₁
          · exact hxB
        have hz_eq : z = ((∑ x ∈ V₁, x) - ∑ x ∈ V₂.erase z, x) +
            (-((∑ x ∈ V₁, x) - ∑ x ∈ V₂, x)) := by
          rw [← Finset.add_sum_erase V₂ (fun x => x) hz₂]; abel
        rw [hz_eq]
        exact Finset.add_mem_add
          (hsum_ball V₁ (V₂.erase z) hV₁B hV₂'B
            (hdis.mono_right (Finset.erase_subset _ _)))
          (neg_mem_ballOn hVerr)
  -- Bound `|B|` via 4-colouring trail encoding.
  refine ⟨B, hBD, ?_, hcov⟩
  let m₀ : ℕ := B.card * d / (16 * M_tot)
  have hMposR : (0 : ℝ) < (M_tot : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdposR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM_nn : 0 ≤ Real.log (M_tot : ℝ) := Real.log_nonneg (by exact_mod_cast hMpos)
  by_cases hm₀ : m₀ = 0
  · have hlt : B.card * d < 16 * M_tot := by
      by_contra hge
      have hcardB_one : 1 ≤ B.card * d / (16 * M_tot) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hcardB_eq : B.card * d / (16 * M_tot) = 0 := hm₀
      rw [hcardB_eq] at hcardB_one
      exact Nat.not_succ_le_zero 0 hcardB_one
    have hltR : (B.card : ℝ) * (d : ℝ) ≤ 16 * (M_tot : ℝ) := by exact_mod_cast hlt.le
    have hdiv : (B.card : ℝ) ≤ 16 * (M_tot : ℝ) / (d : ℝ) := (le_div_iff₀ hdposR).mpr hltR
    have hfac : (1 : ℝ) ≤ 3 + 2 * Real.log (M_tot : ℝ) / Real.log 2 := by
      have : 0 ≤ 2 * Real.log (M_tot : ℝ) / Real.log 2 := by positivity
      linarith
    exact hdiv.trans (le_mul_of_one_le_right (by positivity) hfac)
  -- Case `m₀ ≥ 1`: every 4-colouring `w : Word B` admits a `TrailRec` with `|Ppos| ≥ m₀`.
  have hm₀_pos : 1 ≤ m₀ := Nat.pos_of_ne_zero hm₀
  let B_pos := B_val.filter fun g => 0 < μ g
  have hM_pos : M_tot = ∑ g ∈ B_pos, μ g := by
    rw [hM]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hnot => ?_
    simp only [B_pos, Finset.mem_filter, hg, true_and, not_lt, Nat.le_zero] at hnot
    exact hnot
  have hBpos_le : B_pos.card ≤ M_tot := by
    rw [hM_pos]
    calc B_pos.card = ∑ _g ∈ B_pos, 1 := by simp
      _ ≤ ∑ g ∈ B_pos, μ g := Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2
  have hsup_pos : ∀ z ∈ D, WeightedSupply B_pos P μ d z := by
    intro z hz S hS
    let S' := S ∪ (B_val \ B_pos)
    have hS'_cov : ∀ a ∈ B_val, ∀ b ∈ B_val, Edge P z a b → a ∈ S' ∨ b ∈ S' := by
      intro a ha b hb he
      by_cases hap : a ∈ B_pos
      · by_cases hbp : b ∈ B_pos
        · exact (hS a hap b hbp he).imp
            (Finset.mem_union_left _) (Finset.mem_union_left _)
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb, hbp⟩))
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, hap⟩))
    have hsum_eq : ∑ a ∈ S', μ a = ∑ a ∈ S, μ a := by
      symm
      refine Finset.sum_subset Finset.subset_union_left fun a ha hnot => ?_
      have hsd : a ∈ B_val \ B_pos := (Finset.mem_union.mp ha).resolve_left hnot
      obtain ⟨hav, hnp⟩ := Finset.mem_sdiff.mp hsd
      simp only [B_pos, Finset.mem_filter, hav, true_and, not_lt, Nat.le_zero] at hnp
      exact hnp
    rw [← hsum_eq]
    exact hsup z hz S' hS'_cov
  have hrec_exists : ∀ w : Word B, ∃ rec : TrailRec B B_pos P D.card w, m₀ ≤
      rec.Ppos.card := by
    intro w
    obtain ⟨col, hcol⟩ := popular_colour w
    let U := B.filter fun z => paint w z = col
    have hUB : U ⊆ B := Finset.filter_subset _ _
    let r : ℕ := U.card * d / (2 * M_tot)
    have hUd_ge : 4 * M_tot ≤ U.card * d := by
      have hM_le : 16 * M_tot ≤ B.card * d := by
        have := Nat.div_mul_le_self (B.card * d) (16 * M_tot)
        change m₀ * (16 * M_tot) ≤ B.card * d at this
        nlinarith
      have hcardB_le : B.card * d ≤ 4 * (U.card * d) := by
        have := Nat.mul_le_mul_right d hcol; linarith
      omega
    have hbudget : r * (∑ g ∈ B_pos, μ g) < U.card * d := by
      rw [← hM_pos]
      have hr_le : r * (2 * M_tot) ≤ U.card * d := Nat.div_mul_le_self _ _
      have hr_pos : 1 ≤ r := by
        dsimp only [r]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      nlinarith
    have hsupU : ∀ z ∈ U, WeightedSupply B_pos P μ d z := fun z hz => hsup_pos z (hBD (hUB hz))
    obtain ⟨S, hSU, hScard, T, hTS, hTcard, diff, hdiff, e, he, heq⟩ :=
      one_trail (x := id) hPsym hsupU hbudget
    let Ppos := S \ T
    have hPpos_card : m₀ ≤ Ppos.card := by
      have hST : Ppos.card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
      have h2P : r + 1 ≤ 2 * Ppos.card := by omega
      have hdiv_lt : U.card * d < (r + 1) * (2 * M_tot) :=
        (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self r)
      have h4U : B.card * d ≤ 4 * (U.card * d) := by
        have := Nat.mul_le_mul_right d hcol; linarith
      have hm_le : m₀ * (16 * M_tot) ≤ B.card * d := Nat.div_mul_le_self _ _
      have hcomb : m₀ * (16 * M_tot) < (2 * Ppos.card) * (8 * M_tot) := by nlinarith
      nlinarith
    have hPpos_sub : Ppos ⊆ B := (Finset.sdiff_subset.trans hSU).trans hUB
    have hT_sub : T ⊆ B := (hTS.trans hSU).trans hUB
    have hScard_D : S.card ≤ D.card := Finset.card_le_card ((hSU.trans hUB).trans hBD)
    refine ⟨⟨diff, hdiff, col, Ppos, T, hPpos_sub, hT_sub, ?_,
      disjoint_sdiff_self_left, ?_⟩, hPpos_card⟩
    · intro z hz
      have hzU : z ∈ U := by
        rcases Finset.mem_union.mp hz with hmem_left | hmem_right
        · exact hSU (Finset.sdiff_subset hmem_left)
        · exact hSU (hTS hmem_right)
      exact (Finset.mem_filter.mp hzU).2
    · have herr_eq : (∑ z ∈ Ppos, z) - (∑ z ∈ T, z) - diff = e := by
        dsimp only [Ppos]
        rw [Finset.sum_sdiff_eq_sub hTS]
        change (∑ z ∈ S, z) = diff + e + 2 • (∑ z ∈ T, z) at heq
        rw [heq]; abel
      rw [herr_eq]
      exact ballOn_mono Subset.rfl hScard_D (nsmul_subset_signedBall S.card he)
  choose rec hrec_card using hrec_exists
  -- Inject `Word B × (Fin m₀ → Bool)` into `(B_pos - B_pos) × Colour × Word B`.
  have hemb :
      ∀ w : Word B, Nonempty ((Fin m₀ → Bool) ↪ (↥(rec w).Ppos → Bool)) := fun w => by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) (hrec_card w)
  let emb (w : Word B) := Classical.choice (hemb w)
  let enc : Word B × (Fin m₀ → Bool) → ↥(B_pos - B_pos) × Colour × Word B := fun p =>
    (⟨(rec p.1).diff, (rec p.1).hdiff⟩, (rec p.1).col, (rec p.1).encode (emb p.1 p.2))
  have henc_inj : Function.Injective enc := by
    rintro ⟨w₁, b₁⟩ ⟨w₂, b₂⟩ h
    simp only [enc, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hdiff, hcol, henc⟩ := h
    have hw : w₁ = w₂ := by
      have hdis₁₂ := TrailRec.no_cross henc
      have hdis₂₁ := TrailRec.no_cross henc.symm
      have herr_sub : (∑ z ∈ (rec w₁).Ppos ∪ (rec w₂).Pneg, z) -
          (∑ z ∈ (rec w₂).Ppos ∪ (rec w₁).Pneg, z) ∈ ballOn P (2 * D.card) := by
        rw [Finset.sum_union hdis₁₂, Finset.sum_union hdis₂₁]
        have hmem_left := (rec w₁).herr
        have hmem_right := (rec w₂).herr
        rw [hdiff] at hmem_left
        have hs := sub_mem_ballOn hmem_left hmem_right
        rw [show D.card + D.card = 2 * D.card by omega] at hs
        convert hs using 1
        abel
      have hu_eq : (rec w₁).Ppos ∪ (rec w₂).Pneg = (rec w₂).Ppos ∪ (rec w₁).Pneg :=
        hBsep _ (Finset.union_subset (rec w₁).hpos (rec w₂).hneg)
          _ (Finset.union_subset (rec w₂).hpos (rec w₁).hneg) herr_sub
      have hp_eq : (rec w₁).Ppos = (rec w₂).Ppos := by
        ext z
        have hz := Finset.ext_iff.mp hu_eq z
        simp only [Finset.mem_union] at hz
        exact ⟨fun hmem_left =>
            (hz.mp (.inl hmem_left)).resolve_right (disjoint_left.mp (rec w₁).hdis hmem_left),
          fun hmem_right =>
            (hz.mpr (.inl hmem_right)).resolve_right (disjoint_left.mp
              (rec w₂).hdis hmem_right)⟩
      have hn_eq : (rec w₁).Pneg = (rec w₂).Pneg := by
        ext z
        have hz := Finset.ext_iff.mp hu_eq z
        simp only [Finset.mem_union] at hz
        exact ⟨fun hmem_left =>
            (hz.mpr (.inr hmem_left)).resolve_left (disjoint_left.mp (rec
              w₁).hdis.symm hmem_left),
          fun hmem_right =>
            (hz.mp (.inr hmem_right)).resolve_left (disjoint_left.mp (rec
              w₂).hdis.symm hmem_right)⟩
      funext z
      by_cases hm : z.val ∈ (rec w₁).Ppos ∪ (rec w₁).Pneg
      · have hm₂ : z.val ∈ (rec w₂).Ppos ∪ (rec w₂).Pneg := by rwa [← hp_eq, ← hn_eq]
        have hmem_left := (rec w₁).hmono z.val hm
        have hmem_right := (rec w₂).hmono z.val hm₂
        simpa [paint, z.prop] using hmem_left.trans (hcol.trans hmem_right.symm)
      · have hP₁ : z.val ∉ (rec w₁).Ppos := fun h => hm (Finset.mem_union_left _ h)
        have hN₁ : z.val ∉ (rec w₁).Pneg := fun h => hm (Finset.mem_union_right _ h)
        have hP₂ : z.val ∉ (rec w₂).Ppos := by rwa [← hp_eq]
        have hN₂ : z.val ∉ (rec w₂).Pneg := by rwa [← hn_eq]
        simpa [TrailRec.encode, hP₁, hN₁, hP₂, hN₂] using congrFun henc z
    subst hw
    have hb := (emb w₁).injective ((rec w₁).encode_inj henc)
    rw [hb]
  have hcard_le := Fintype.card_le_of_injective enc henc_inj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe] at hcard_le
  have hpow_le : 2 ^ m₀ ≤ (B_pos - B_pos).card * 4 := by
    have hW_pos : 0 < (2 * 2) ^ B.card := by positivity
    have hcardm₀_le : 2 ^ m₀ * (2 * 2) ^ B.card ≤
        ((B_pos - B_pos).card * 4) * (2 * 2) ^ B.card := by linarith
    exact Nat.le_of_mul_le_mul_right hcardm₀_le hW_pos
  have hdiff_le : (B_pos - B_pos).card ≤ M_tot ^ 2 := by
    calc (B_pos - B_pos).card ≤ B_pos.card * B_pos.card := Finset.card_sub_le
      _ ≤ M_tot * M_tot := Nat.mul_le_mul hBpos_le hBpos_le
      _ = M_tot ^ 2 := (sq _).symm
  have hpow_M : (2 : ℝ) ^ m₀ ≤ 4 * (M_tot : ℝ) ^ 2 := by
    have hm₀_le' : 2 ^ m₀ ≤ 4 * M_tot ^ 2 := by linarith [Nat.mul_le_mul_right 4 hdiff_le]
    exact_mod_cast hm₀_le'
  have hlog_pow : (m₀ : ℝ) * Real.log 2 ≤ 2 * Real.log 2 + 2 * Real.log (M_tot : ℝ) := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m₀) hpow_M
    rw [Real.log_pow, Real.log_mul (by norm_num) (pow_ne_zero 2 hMposR.ne'),
      Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hm₀_le : (m₀ : ℝ) ≤ 2 + 2 * Real.log (M_tot : ℝ) / Real.log 2 := by
    rw [show 2 + 2 * Real.log (M_tot : ℝ) / Real.log 2 =
        (2 * Real.log 2 + 2 * Real.log (M_tot : ℝ)) / Real.log 2 by field_simp]
    exact (le_div_iff₀ hlog2_pos).mpr hlog_pow
  have hdiv_lt : B.card * d < (m₀ + 1) * (16 * M_tot) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self m₀)
  have hdivR : (B.card : ℝ) * (d : ℝ) ≤ ((m₀ : ℝ) + 1) * (16 * (M_tot : ℝ)) := by
    exact_mod_cast hdiv_lt.le
  rw [show (16 * (M_tot : ℝ) / (d : ℝ)) * (3 + 2 * Real.log (M_tot : ℝ) / Real.log 2) =
      (16 * (M_tot : ℝ) * (3 + 2 * Real.log (M_tot : ℝ) / Real.log 2)) / (d : ℝ) by ring,
    le_div_iff₀ hdposR]
  calc (B.card : ℝ) * (d : ℝ)
      ≤ ((m₀ : ℝ) + 1) * (16 * (M_tot : ℝ)) := hdivR
    _ ≤ (3 + 2 * Real.log (M_tot : ℝ) / Real.log 2) * (16 * (M_tot : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 16 * (M_tot : ℝ) * (3 + 2 * Real.log (M_tot : ℝ) / Real.log 2) := by ring

end BasisExtraction

end TripleSums
