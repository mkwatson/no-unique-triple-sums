/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Balls
public import TripleSums.SmallRemainder
public import TripleSums.LargeRemainder
public import TripleSums.InternalTriples
public import TripleSums.ExternalTriples

/-!
We choose the scales for the rank-one contraction in the proof of the initial cover. (Section 5
of the paper.)
-/

@[expose] public section

namespace TripleSums

open Filter Finset Real
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Maximal `d`-separated subset of `R` inside `ballOn F d`, covering all of `R` within `ballOn
F d`. -/
lemma maximal_sep_subset (R F : Finset G) (d : ℕ) :
    ∃ R' ⊆ R,
      (∀ x ∈ R', ∀ y ∈ R', x - y ∈ ballOn F d → x = y) ∧
      (∀ x ∈ R, ∃ t ∈ R', x - t ∈ ballOn F d) := by
  classical
  let Sep (U : Finset G) : Prop := ∀ x ∈ U, ∀ y ∈ U, x - y ∈ ballOn F d → x = y
  let Fam := R.powerset.filter Sep
  have hne : Fam.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ hx => by simp at hx⟩⟩
  obtain ⟨R', hR'Fam, hR'max⟩ := Fam.exists_max_image Finset.card hne
  obtain ⟨hR'pow, hR'sep⟩ := Finset.mem_filter.mp hR'Fam
  have hR'R : R' ⊆ R := Finset.mem_powerset.mp hR'pow
  refine ⟨R', hR'R, hR'sep, fun x hxR => ?_⟩
  by_cases hxR' : x ∈ R'
  · exact ⟨x, hxR', by rw [sub_self]; exact zero_mem_ballOn _ _⟩
  · by_contra hno
    push Not at hno
    have hsep_ins : Sep (insert x R') := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · exact absurd hab (hno b hb')
      · exact absurd (ballOn_sub_symm hab) (hno a ha')
      · exact hR'sep a ha' b hb' hab
    have hmem : insert x R' ∈ Fam := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxR hR'R), hsep_ins⟩
    have hle := hR'max (insert x R') hmem
    rw [Finset.card_insert_of_notMem hxR'] at hle
    omega

/-- Monotonicity of `PackingHalted` under passing to a subset `R₁ ⊆ R₂` containing at least
half the elements of `R₂`: doubles the stopping density `θ`. -/
lemma packingHalted_subset_two {R₁ R₂ F : Finset G} {r M_mark M_rad : ℕ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hsub : R₁ ⊆ R₂) (hhalf : R₂.card ≤ 2 * R₁.card)
    (hPack : PackingHalted R₂ F r M_mark M_rad θ) :
    PackingHalted R₁ F r M_mark M_rad (2 * θ) := by
  intro F_new hFnew
  have hfilt : (R₁.filter fun x => ∃ y ∈ R₁, y ≠ x ∧
      x - y ∈ ballOn (F ∪ F_new) (M_rad * r)) ⊆
      (R₂.filter fun x => ∃ y ∈ R₂, y ≠ x ∧
      x - y ∈ ballOn (F ∪ F_new) (M_rad * r)) := fun x hx => by
    obtain ⟨hx1, y, hy1, hne, hdiff⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hsub hx1, y, hsub hy1, hne, hdiff⟩
  have hR₁_mem : ((R₁.filter fun x => ∃ y ∈ R₁, y ≠ x ∧
      x - y ∈ ballOn (F ∪ F_new) (M_rad * r)).card : ℝ) ≤ θ * (R₂.card : ℝ) :=
    (by exact_mod_cast Finset.card_le_card hfilt : (_ : ℝ) ≤ _).trans (hPack F_new hFnew)
  have hcardR₂_le : (R₂.card : ℝ) ≤ 2 * (R₁.card : ℝ) := by exact_mod_cast hhalf
  calc _ ≤ θ * (R₂.card : ℝ) := hR₁_mem
    _ ≤ θ * (2 * (R₁.card : ℝ)) := mul_le_mul_of_nonneg_left hcardR₂_le hθ
    _ = 2 * θ * (R₁.card : ℝ) := by ring

/-- Compresses any cover `A ⊆ R_in + ballOn F r` to a subset `R' ⊆ R_in` with `R'.card ≤
A.card` still covering `A`. -/
lemma compress_rep_set {A R_in F : Finset G} {r : ℕ}
    (hcov : A ⊆ R_in + ballOn F r) :
    ∃ R' ⊆ R_in, R'.card ≤ A.card ∧ A ⊆ R' + ballOn F r := by
  classical
  have hex : ∀ a : ↥A, ∃ t ∈ R_in, a.val - t ∈ ballOn F r := fun a => by
    obtain ⟨t, ht, e, he, hsum⟩ := Finset.mem_add.mp (hcov a.prop)
    exact ⟨t, ht, by rwa [show a.val - t = e by rw [← hsum]; abel]⟩
  choose rep hrepR hrepB using hex
  let R' : Finset G := Finset.univ.image rep
  refine ⟨R', fun x hx => ?_, ?_, fun a ha => ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hrepR a
  · calc R'.card ≤ (Finset.univ : Finset ↥A).card := Finset.card_image_le
      _ = A.card := by simp
  · exact Finset.mem_add.mpr ⟨rep ⟨a, ha⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      a - rep ⟨a, ha⟩, hrepB ⟨a, ha⟩, by abel⟩

/-- From exiting triples `T_out ⊆ (Fin 3 → ↥X)` whose `cl`-cluster has `< 2` bags in `Bag3
R_S`, build `W_out ⊆ X^3` of cardinality `T_out.card` with an at-most-`6`-to-`1` partner map
into `R^3 \ R_S^3` and sum error in `ballOn F_S r_cl`. -/
private lemma partners_of_exiting_subtriples {R R_S X F_S : Finset G} {r_cl : ℕ}
    (hRSR : R_S ⊆ R) (hXsub : X ⊆ R_S) (cl : Bag3 R → Bag3 R)
    (hcl2 : ∀ M : Bag3 R, 2 ≤ (Finset.univ.filter fun M' : Bag3 R => cl M' = cl M).card)
    (hdiam : ∀ M₁ M₂ : Bag3 R, cl M₁ = cl M₂ →
      bag3Sum M₁ - bag3Sum M₂ ∈ ballOn F_S r_cl) :
    let liftX (u : Fin 3 → ↥X) : Bag3 R_S := toBag3 (fun i => ⟨(u i).val, hXsub (u i).prop⟩)
    let clS (M : Bag3 R_S) : Bag3 R := cl (embBag3Sub hRSR M)
    let T_out : Finset (Fin 3 → ↥X) :=
      Finset.univ.filter fun u =>
        (Finset.univ.filter fun M : Bag3 R_S => clS M = clS (liftX u)).card < 2
    ∃ (W_out : Finset (G × G × G)) (z : G × G × G → G × G × G),
      W_out.card = T_out.card ∧
      (∀ ω ∈ W_out, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X) ∧
      (∀ ω ∈ W_out, (z ω).1 ∈ R ∧ (z ω).2.1 ∈ R ∧ (z ω).2.2 ∈ R) ∧
      (∀ ω ∈ W_out, (z ω).1 ∉ R_S ∨ (z ω).2.1 ∉ R_S ∨ (z ω).2.2 ∉ R_S) ∧
      (∀ ω ∈ W_out, (ω.1 + ω.2.1 + ω.2.2) - ((z ω).1 + (z ω).2.1 + (z ω).2.2) ∈
        ballOn F_S r_cl) ∧
      (∀ t : G × G × G, (W_out.filter fun ω => z ω = t).card ≤ 6) := by
  classical
  intro liftX clS T_out
  let emb (u : Fin 3 → ↥X) : G × G × G := ((u 0).val, (u 1).val, (u 2).val)
  have hemb_inj : Function.Injective emb := fun u₁ u₂ h => funext fun i => by
    fin_cases i
    · exact Subtype.ext (congrArg Prod.fst h)
    · exact Subtype.ext (congrArg (fun p => p.2.1) h)
    · exact Subtype.ext (congrArg (fun p => p.2.2) h)
  let W_out : Finset (G × G × G) := T_out.image emb
  have hex_mate : ∀ u : Fin 3 → ↥X, u ∈ T_out →
      ∃ v : Fin 3 → ↥R, cl (toBag3 v) = clS (liftX u) ∧
        ((v 0).val ∉ R_S ∨ (v 1).val ∉ R_S ∨ (v 2).val ∉ R_S) := by
    intro u hu
    have hlt2 := (Finset.mem_filter.mp hu).2
    have hge2 : 2 ≤ (Finset.univ.filter fun M' : Bag3 R => cl M' = clS (liftX u)).card :=
      hcl2 (embBag3Sub hRSR (liftX u))
    have hex_ne : ∃ M' : Bag3 R, cl M' = clS (liftX u) ∧ M' ≠ embBag3Sub hRSR (liftX u) := by
      obtain ⟨M₁, hM₁, M₂, hM₂, hfirstPair⟩ := Finset.one_lt_card.mp (by omega : 1 <
        (Finset.univ.filter fun M' : Bag3 R => cl M' = clS (liftX u)).card)
      by_cases hleft : M₁ = embBag3Sub hRSR (liftX u)
      · exact ⟨M₂, (Finset.mem_filter.mp hM₂).2, fun h => hfirstPair (hleft.trans h.symm)⟩
      · exact ⟨M₁, (Finset.mem_filter.mp hM₁).2, hleft⟩
    obtain ⟨M', hclM', hneM'⟩ := hex_ne
    obtain ⟨v, hv⟩ := exists_tuple_of_bag3 M'
    refine ⟨v, hv.symm ▸ hclM', ?_⟩
    by_contra hall
    push Not at hall
    have hvRS : ∀ i : Fin 3, (v i).val ∈ R_S := fun i => by fin_cases i <;> tauto
    let M_RS : Bag3 R_S := toBag3 (fun i => ⟨(v i).val, hvRS i⟩)
    have hemb_eq : embBag3Sub hRSR M_RS = M' := by
      rw [← hv]; apply Subtype.ext
      simp [embBag3Sub, M_RS, toBag3, bag]
    have hM_ne : M_RS ≠ liftX u :=
        fun h => hneM' (hemb_eq.symm.trans (congrArg (embBag3Sub hRSR) h))
    have hpair : ({M_RS, liftX u} : Finset (Bag3 R_S)) ⊆
        Finset.univ.filter fun M : Bag3 R_S => clS M = clS (liftX u) := by
      intro M hM
      rcases Finset.mem_insert.mp hM with rfl | hM'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [clS, hemb_eq, hclM']⟩
      · rw [Finset.mem_singleton.mp hM']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hle2 : 2 ≤ (Finset.univ.filter fun M : Bag3 R_S => clS M = clS (liftX u)).card := by
      calc 2 = ({M_RS, liftX u} : Finset (Bag3 R_S)).card := (Finset.card_pair hM_ne).symm
        _ ≤ _ := Finset.card_le_card hpair
    omega
  -- Choose mate depending only on the bag `liftX u`.
  have hex_bag : ∀ M : Bag3 R_S,
      (Finset.univ.filter fun M' : Bag3 R_S => clS M' = clS M).card < 2 →
      ∃ v : Fin 3 → ↥R, cl (toBag3 v) = clS M ∧
        ((v 0).val ∉ R_S ∨ (v 1).val ∉ R_S ∨ (v 2).val ∉ R_S) := by
    intro M hlt2
    have hge2 : 2 ≤ (Finset.univ.filter fun M' : Bag3 R => cl M' = clS M).card :=
      hcl2 (embBag3Sub hRSR M)
    have hex_ne : ∃ M' : Bag3 R, cl M' = clS M ∧ M' ≠ embBag3Sub hRSR M := by
      obtain ⟨M₁, hM₁, M₂, hM₂, hfirstPair⟩ := Finset.one_lt_card.mp (by omega : 1 <
        (Finset.univ.filter fun M' : Bag3 R => cl M' = clS M).card)
      by_cases hleft : M₁ = embBag3Sub hRSR M
      · exact ⟨M₂, (Finset.mem_filter.mp hM₂).2, fun h => hfirstPair (hleft.trans h.symm)⟩
      · exact ⟨M₁, (Finset.mem_filter.mp hM₁).2, hleft⟩
    obtain ⟨M', hclM', hneM'⟩ := hex_ne
    obtain ⟨v, hv⟩ := exists_tuple_of_bag3 M'
    refine ⟨v, hv.symm ▸ hclM', ?_⟩
    by_contra hall; push Not at hall
    have hvRS : ∀ i : Fin 3, (v i).val ∈ R_S := fun i => by fin_cases i <;> tauto
    let M_RS : Bag3 R_S := toBag3 (fun i => ⟨(v i).val, hvRS i⟩)
    have hemb_eq : embBag3Sub hRSR M_RS = M' := by
      rw [← hv]; apply Subtype.ext
      simp [embBag3Sub, M_RS, toBag3, bag]
    have hM_ne : M_RS ≠ M := fun h => hneM' (hemb_eq.symm.trans (congrArg (embBag3Sub hRSR) h))
    have hpair : ({M_RS, M} : Finset (Bag3 R_S)) ⊆
        Finset.univ.filter fun M' : Bag3 R_S => clS M' = clS M := by
      intro M₀ hM₀
      rcases Finset.mem_insert.mp hM₀ with rfl | hM'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [clS, hemb_eq, hclM']⟩
      · rw [Finset.mem_singleton.mp hM']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hle2 : 2 ≤ (Finset.univ.filter fun M' : Bag3 R_S => clS M' = clS M).card := by
      calc 2 = ({M_RS, M} : Finset (Bag3 R_S)).card := (Finset.card_pair hM_ne).symm
        _ ≤ _ := Finset.card_le_card hpair
    omega
  let mateOf (M : Bag3 R_S) : G × G × G :=
    if h : (Finset.univ.filter fun M' : Bag3 R_S => clS M' = clS M).card < 2 then
      let v := (hex_bag M h).choose
      ((v 0).val, (v 1).val, (v 2).val)
    else (0, 0, 0)
  let z (ω : G × G × G) : G × G × G :=
    if h : ∃ u ∈ T_out, emb u = ω then mateOf (liftX h.choose) else (0, 0, 0)
  have hz_eq : ∀ u ∈ T_out, z (emb u) = mateOf (liftX u) := fun u hu => by
    have hex : ∃ u' ∈ T_out, emb u' = emb u := ⟨u, hu, rfl⟩
    have heq : hex.choose = u := hemb_inj hex.choose_spec.2
    simp only [z, hex, ↓reduceDIte, heq]
  have hms_eq : ∀ u : Fin 3 → ↥X,
      ((liftX u).val.map Subtype.val : Multiset G) = {(u 0).val, (u 1).val, (u 2).val} := by
    intro u
    change (↑((List.ofFn (fun i : Fin 3 => (⟨(u i).val, hXsub (u i).prop⟩ : ↥R_S))).map
      Subtype.val) : Multiset G) = _
    simp [List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Multiset.insert_eq_cons]
    rfl
  refine ⟨W_out, z, Finset.card_image_of_injective _ hemb_inj, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω hω; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hω
    exact ⟨(u 0).prop, (u 1).prop, (u 2).prop⟩
  · intro ω hω; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hω
    rw [hz_eq u hu]; have hlt := (Finset.mem_filter.mp hu).2
    simp only [mateOf, hlt, ↓reduceDIte]
    exact ⟨((hex_bag _ hlt).choose 0).prop, ((hex_bag _ hlt).choose 1).prop,
      ((hex_bag _ hlt).choose 2).prop⟩
  · intro ω hω; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hω
    rw [hz_eq u hu]; have hlt := (Finset.mem_filter.mp hu).2
    simp only [mateOf, hlt, ↓reduceDIte]; exact (hex_bag _ hlt).choose_spec.2
  · intro ω hω; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hω
    rw [hz_eq u hu]; have hlt := (Finset.mem_filter.mp hu).2
    simp only [mateOf, hlt, ↓reduceDIte]
    let v := (hex_bag (liftX u) hlt).choose
    have hcl_eq : cl (embBag3Sub hRSR (liftX u)) = cl (toBag3 v) :=
      (hex_bag (liftX u) hlt).choose_spec.1.symm
    have hd := hdiam _ _ hcl_eq
    dsimp only [liftX] at hd
    simp only [bag3Sum_embBag3Sub, bag3Sum_toBag3, Fin.sum_univ_three] at hd
    exact hd
  · intro t
    by_cases hne : (W_out.filter fun ω => z ω = t).Nonempty
    · obtain ⟨ω₀, hω₀⟩ := hne
      obtain ⟨hω₀W, hzt₀⟩ := Finset.mem_filter.mp hω₀
      obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hω₀W
      have hsub : (W_out.filter fun ω => z ω = t) ⊆
          W_out.filter fun ω => ({ω.1, ω.2.1, ω.2.2} : Multiset G) =
            {(u₀ 0).val, (u₀ 1).val, (u₀ 2).val} := by
        intro ω hω
        obtain ⟨hωW, hzt⟩ := Finset.mem_filter.mp hω
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hωW
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu, ?_⟩
        rw [hz_eq u hu] at hzt; rw [hz_eq u₀ hu₀] at hzt₀
        have hlt := (Finset.mem_filter.mp hu).2
        have hlt₀ := (Finset.mem_filter.mp hu₀).2
        let v := (hex_bag (liftX u) hlt).choose
        let v₀ := (hex_bag (liftX u₀) hlt₀).choose
        have hv_eq : ((v 0).val, (v 1).val, (v 2).val) =
            ((v₀ 0).val, (v₀ 1).val, (v₀ 2).val) := by
          have hleft : mateOf (liftX u) = mateOf (liftX u₀) := hzt.trans hzt₀.symm
          simpa only [mateOf, hlt, hlt₀, ↓reduceDIte] using hleft
        have hve : v = v₀ := funext fun i => Subtype.ext (by
          fin_cases i
          · exact congrArg Prod.fst hv_eq
          · exact congrArg (fun p => p.2.1) hv_eq
          · exact congrArg (fun p => p.2.2) hv_eq)
        have hcl_eq : clS (liftX u) = clS (liftX u₀) := by
          dsimp only [v, v₀] at hve
          rw [← (hex_bag (liftX u) hlt).choose_spec.1,
            ← (hex_bag (liftX u₀) hlt₀).choose_spec.1,
            hve]
        have hbag_eq : liftX u = liftX u₀ := by
          by_contra hne_b
          have hpair : ({liftX u, liftX u₀} : Finset (Bag3 R_S)) ⊆
              Finset.univ.filter fun M : Bag3 R_S => clS M = clS (liftX u₀) := by
            intro M hM
            rcases Finset.mem_insert.mp hM with rfl | hM'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl_eq⟩
            · rw [Finset.mem_singleton.mp hM']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                rfl⟩
          have huniv_eq : 2 ≤ (Finset.univ.filter fun M : Bag3 R_S => clS M =
            clS (liftX u₀)).card :=
              by
            calc 2 = ({liftX u, liftX u₀} : Finset (Bag3 R_S)).card :=
                (Finset.card_pair hne_b).symm
              _ ≤ _ := Finset.card_le_card hpair
          omega
        simpa only [emb, ← hms_eq u, ← hms_eq u₀] using
          congrArg (fun M : Bag3 R_S => M.val.map Subtype.val) hbag_eq
      exact (Finset.card_le_card hsub).trans
        (card_triple_same_multiset_le_six W_out (u₀ 0).val (u₀ 1).val (u₀ 2).val)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- No-closed-box verification for `cluster_partition_of_cover` inside `rank_one_contraction`.
-/
lemma no_closed_box_of_rank_one_bounds
    {H : Type} [AddCommGroup H] [Finite H] [DecidableEq H]
    {A R_clean F₂ : Finset H} {r_cov : ℕ} {s s0 : ℝ}
    (hr_cov : 1 ≤ r_cov) (hs_ge1 : 1 ≤ s) (hs0_eq : s0 = (Real.log s) ^ ((3 : ℝ) / 5))
    (hs0_ge : (10 ^ 15 : ℝ) ≤ s0)
    (hs_le_logP : s ≤ Real.log ((Nat.card H).minFac : ℝ))
    (hF₂_card : (F₂.card : ℝ) ≤ 2 * s * Real.exp (-15 * s0))
    (hlog_rcov : Real.log (r_cov : ℝ) ≤ 1.5 * Real.exp (3.5 * s0))
    (hocc : ∀ t ∈ R_clean, ∃ a ∈ A, a - t ∈ ballOn F₂ r_cov) :
    ∀ t : Fin 3 → ↥R_clean,
      ¬ ClosedBox (fun i : Fin 3 => A.filter fun a => a - (t i).val ∈ ballOn F₂ r_cov) :=
        by
  intro t
  have hs_pos : 0 < s := by linarith
  let k_dom : ℕ := Nat.ceil (20 * s)
  have hk_dom1 : 1 ≤ k_dom := Nat.ceil_pos.mpr (by positivity)
  have hrad1 : 1 ≤ k_dom * r_cov := Nat.mul_pos hk_dom1 hr_cov
  have hrad3 : 1 ≤ 3 * k_dom * r_cov := Nat.mul_pos (Nat.mul_pos (by decide) hk_dom1) hr_cov
  have hlog_ball : ∀ rad : ℕ, 1 ≤ rad → Real.log (rad : ℝ) ≤ 2 * Real.exp (3.5 * s0) →
      Real.log ((ballOn F₂ rad).card : ℝ) ≤ s / 100 := by
    intro rad hrad hlr
    by_cases hF0 : F₂.card = 0
    · have hFe : F₂ = ∅ := Finset.card_eq_zero.mp hF0
      have hb1 : (ballOn (∅ : Finset H) rad).card = 1 := by
        rw [ballOn_eq_nsmul]; simp
      rw [hFe, hb1]; simp; linarith
    have hFpos : 1 ≤ F₂.card := by omega
    have hb := log_card_signedBall_le F₂ rad hFpos hrad
    have hlog_step : Real.log (1 + (rad : ℝ) / (2 * (F₂.card : ℝ))) ≤
        1 + Real.log (rad : ℝ) := by
      have hrad_pos : (0 : ℝ) < (rad : ℝ) := Nat.cast_pos.mpr (by omega)
      have hFposR : (1 : ℝ) ≤ (F₂.card : ℝ) := by exact_mod_cast hFpos
      have hdiv : (rad : ℝ) / (2 * (F₂.card : ℝ)) ≤ (rad : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hcardrad_le : 1 + (rad : ℝ) / (2 * (F₂.card : ℝ)) ≤ 2 * (rad : ℝ) := by
        have : (1 : ℝ) ≤ (rad : ℝ) := by exact_mod_cast hrad
        linarith
      have hlog := Real.log_le_log (by positivity) hcardrad_le
      rw [Real.log_mul (by norm_num) hrad_pos.ne'] at hlog
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    have h2le : (2 : ℝ) ≤ Real.exp (3.5 * s0) := by
      have := Real.add_one_le_exp (3.5 * s0); linarith
    have hbrack : 2 + Real.log (rad : ℝ) ≤ 3 * Real.exp (3.5 * s0) := by linarith
    have hexp_neg : 12 * Real.exp (-11.5 * s0) ≤ 1 / 100 := by
      have hconst_le'' : (1200 : ℝ) ≤ Real.exp (11.5 * s0) := by
        have := Real.add_one_le_exp (11.5 * s0); linarith
      have hexps0_eq : Real.exp (-11.5 * s0) = (Real.exp (11.5 * s0))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexps0_eq, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    calc Real.log ((ballOn F₂ rad).card : ℝ)
        ≤ 2 * (F₂.card : ℝ) * (1 + Real.log (1 + (rad : ℝ) / (2 * (F₂.card : ℝ)))) := hb
      _ ≤ 2 * (F₂.card : ℝ) * (2 + Real.log (rad : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (4 * s * Real.exp (-15 * s0)) * (3 * Real.exp (3.5 * s0)) :=
          mul_le_mul (by linarith) hbrack (by positivity) (by positivity)
      _ = s * (12 * (Real.exp (-15 * s0) * Real.exp (3.5 * s0))) := by ring
      _ = s * (12 * Real.exp (-11.5 * s0)) := by rw [← Real.exp_add]; congr 3; ring
      _ ≤ s * (1 / 100) := mul_le_mul_of_nonneg_left hexp_neg hs_pos.le
      _ = s / 100 := by ring
  have hlog3 : Real.log ((3 * k_dom * r_cov : ℕ) : ℝ) ≤ 2 * Real.exp (3.5 * s0) := by
    have hk_le : (k_dom : ℝ) ≤ 21 * s := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 20 * s by positivity); linarith
    have hprod : ((3 * k_dom * r_cov : ℕ) : ℝ) ≤ 63 * s * (r_cov : ℝ) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r_cov]
    have hlog' := Real.log_le_log (Nat.cast_pos.mpr hrad3) hprod
    rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr hr_cov).ne',
      Real.log_mul (by norm_num) hs_pos.ne'] at hlog'
    have hlog63 : Real.log 63 ≤ 5 := by
      have hconst_le : (63 : ℝ) ≤ Real.exp 5 := by
        have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num) 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have := Real.log_le_log (by norm_num) hconst_le; rwa [Real.log_exp] at this
    have hls_exp : Real.log s ≤ 0.4 * Real.exp (3.5 * s0) := by
      have hfac := Real.sum_le_exp_of_nonneg (show 0 ≤ 3.5 * s0 by positivity) 4
      have hs0_le : (3.5 * s0) ^ 3 / 6 ≤ Real.exp (3.5 * s0) := by
        have hmem : 3 ∈ Finset.range 4 := by decide
        have hterm := Finset.single_le_sum (f := fun i => (3.5 * s0) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) hmem
        rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]] at hterm
        exact hterm.trans hfac
      have hls1 : 1 ≤ Real.log s := by
        by_contra hlt; push Not at hlt
        have hle1 : (Real.log s) ^ ((3 : ℝ) / 5) ≤ 1 :=
          (Real.rpow_le_rpow (Real.log_nonneg hs_ge1) hlt.le (by norm_num)).trans_eq
            (Real.one_rpow _)
        linarith only [hs0_ge, hs0_eq, hle1]
      have hs0_pow : Real.log s ≤ s0 ^ 2 := by
        calc Real.log s = (Real.log s) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.log s) ^ ((6 : ℝ) / 5) :=
              Real.rpow_le_rpow_of_exponent_le hls1 (by norm_num)
          _ = ((Real.log s) ^ ((3 : ℝ) / 5)) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          _ = s0 ^ 2 := by rw [hs0_eq]
      have hcoef : s0 ^ 2 ≤ 0.4 * ((3.5 * s0) ^ 3 / 6) := by nlinarith only [hs0_ge]
      linarith only [hs0_pow, hcoef, hs0_le]
    have hconst_le' : (5 : ℝ) ≤ 0.1 * Real.exp (3.5 * s0) := by
      have := Real.add_one_le_exp (3.5 * s0); linarith
    linarith [hlog', hlog63, hls_exp, hlog_rcov, hconst_le']
  have hlog1 : Real.log ((k_dom * r_cov : ℕ) : ℝ) ≤ 2 * Real.exp (3.5 * s0) := by
    have hle : k_dom * r_cov ≤ 3 * k_dom * r_cov := Nat.mul_le_mul_right _ (by omega)
    exact (Real.log_le_log (Nat.cast_pos.mpr hrad1) (by exact_mod_cast hle)).trans hlog3
  have hb1 := hlog_ball (k_dom * r_cov) hrad1 hlog1
  have hb3 := hlog_ball (3 * k_dom * r_cov) hrad3 hlog3
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this; exact this
  have hdom : 2 * Real.log ((ballOn F₂ (k_dom * r_cov)).card : ℝ) <
      (k_dom : ℝ) * Real.log (3 / 2 : ℝ) := by
    have hk_ge : 20 * s ≤ (k_dom : ℝ) := Nat.le_ceil _
    nlinarith [hb1, hlog32, hk_ge, hs_pos]
  have hP_lt : Real.log ((ballOn F₂ (3 * k_dom * r_cov)).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ) := by linarith [hb3, hs_le_logP, hs_pos]
  refine no_closedBox_of_signedBall_bound hk_dom1
    (fun i => A.filter fun a => a - (t i).val ∈ ballOn F₂ r_cov) (fun i => (t i).val)
    (fun i => ?_) (fun i a ha => ?_) hdom hP_lt
  · obtain ⟨a, haA, haB⟩ := hocc (t i).val (t i).prop
    exact ⟨a, Finset.mem_filter.mpr ⟨haA, haB⟩⟩
  · exact Finset.mem_add.mpr ⟨(t i).val, Finset.mem_singleton_self _,
      a - (t i).val, (Finset.mem_filter.mp ha).2, by abel⟩

/-- The large remainder estimate combines `cover_large_remainder`, the internal/exiting split
on `X^3`, and `internal_triples` / `external_triples` whenever `s^2 exp(-1000 s₀) < |R_S|`. -/
lemma large_remainder_alternative :
    ∃ (C_2 S₀ : ℝ), 1 ≤ C_2 ∧ 2 ≤ S₀ ∧
      ∀ {G : Type} [AddCommGroup G] [DecidableEq G]
        {R R_S V F₀ F_S : Finset G} {r₀ r_S r_cl M_mark M_rad : ℕ} {θ s : ℝ},
        S₀ ≤ s →
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        R_S.Nonempty → R_S ⊆ R → (0 : G) ∈ V → F₀ ⊆ F_S → 1 ≤ r₀ →
          r₀ ≤ r_S → r_S ≤ r_cl →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
        (R.card : ℝ) ≤ 2 * s ^ (2 : ℝ) →
        s ^ (2 : ℝ) * Real.exp (-1002 * s0) ≤ (R_S.card : ℝ) →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
        (V.card : ℝ) ≤ s * Real.exp (25 * s0) →
        (F_S.card : ℝ) ≤ (1 / 8 : ℝ) * s ^ (2 : ℝ) →
        ((F_S \ F₀).card : ℝ) ≤ (1 / 16 : ℝ) * (M_mark : ℝ) →
        (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (M_mark : ℝ) →
        Real.exp ((Real.log s) ^ 2 / 3) * (r_cl : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ ≤ Real.exp (-2 * s0) →
        (∀ x ∈ R \ R_S, ∀ y ∈ R \ R_S, x - y ∈ ballOn F_S (2 * r_S) → x = y) →
        (∀ x ∈ R \ R_S, x ∈ V + V + ballOn F_S r_S) →
        ∀ (cl : Bag3 R → Bag3 R),
          (∀ M : Bag3 R, 2 ≤ (Finset.univ.filter fun M' : Bag3 R => cl M' = cl M).card) →
          (∀ M₁ M₂ : Bag3 R, cl M₁ = cl M₂ →
            bag3Sum M₁ - bag3Sum M₂ ∈ ballOn F_S r_cl) →
          ∃ (V_add F_out : Finset G) (r_out : ℕ),
            F_S ⊆ F_out ∧ r_cl ≤ r_out ∧
            (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
            ((F_out \ F_S).card : ℝ) ≤ (5 / 8 : ℝ) * (M_mark : ℝ) ∧
            (r_out : ℝ) ≤ s ^ C_2 * (r_cl : ℝ) ∧
            (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
              ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) := by
  obtain ⟨C_2A, S_2A, hC2A, hS2A, hstep2A⟩ := cover_large_remainder
  obtain ⟨S_B1, hSB1, hB1⟩ := internal_triples
  obtain ⟨α_B2, C_B2, S_B2, hαB2_pos, hCB2, hSB2, hB2⟩ := external_triples
  let C_2 : ℝ := max C_B2 10 + C_2A
  let L_thr : ℝ := max (max ((10 : ℝ) ^ (25 : ℕ)) ((100 / α_B2) ^ 3))
    (max (Real.log S_2A) (max (Real.log S_B1) (Real.log S_B2)))
  let S₀ : ℝ := Real.exp L_thr
  refine ⟨C_2, S₀, by dsimp only [C_2]; linarith [le_max_right C_B2 10, hC2A], by
    have hconst_le : (2 : ℝ) ≤ L_thr :=
      (by norm_num : (2 : ℝ) ≤
        (10 : ℝ) ^ (25 : ℕ)).trans ((le_max_left _ _).trans (le_max_left _ _))
    have := Real.add_one_le_exp L_thr; dsimp only [S₀]; linarith, ?_⟩
  intro G _ _ R R_S V F₀ F_S r₀ r_S r_cl M_mark M_rad θ s hs s0
    hRSne hRSR h0V hF0S hr0 hr0S hrScl hPack hR_ub hRS_ge hRS_le hV_le hFS_le hFS_bud
    hMmark hMrad hθ hRS_sep hRS_cov cl hcl2 hdiam
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hlogs : L_thr ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hlogs)
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs1 : 1 < s := by
    have := Real.exp_lt_exp.mpr hlogs_pos; rwa [Real.exp_zero, Real.exp_log hs0] at this
  have hs_2A : S_2A ≤ s := (Real.log_le_log_iff (by linarith) hs0).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hlogs))
  have hs_B1 : S_B1 ≤ s := (Real.log_le_log_iff (by linarith) hs0).mp
    (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hlogs))
  have hs_B2 : S_B2 ≤ s := (Real.log_le_log_iff (by linarith) hs0).mp
    (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hlogs))
  -- 99.9% square cover `X ⊆ R_S`.
  obtain ⟨V'_raw, F_E, X, r_E, hVV', hV'_le, hFSE, hrclE, hFE_card, hFE_bud, hrE_ub,
    hMrad_E, hXsub, hX_ge, hX_cov⟩ :=
    hstep2A hs_2A hRSne hRSR h0V hF0S hr0 hr0S hrScl hPack hR_ub hRS_ge hRS_le hV_le
      hFS_le hFS_bud hMmark hMrad hθ hRS_sep hRS_cov cl hcl2 hdiam
  have h0V' : (0 : G) ∈ V'_raw := hVV' h0V
  have hFE_FS_bud : ((F_E \ F_S).card : ℝ) ≤ (1 / 8 : ℝ) * (M_mark : ℝ) :=
    (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hF0S) :
      ((F_E \ F_S).card : ℝ) ≤ ((F_E \ F₀).card : ℝ)).trans hFE_bud
  have hex_yz : ∀ x ∈ X, ∃ p : G × G, p.1 ∈ V'_raw ∧ p.2 ∈ V'_raw ∧
      x - (p.1 + p.2) ∈ ballOn F_E r_E := fun x hx => by
    obtain ⟨vv, hvv, e, he, hsum⟩ := Finset.mem_add.mp (hX_cov x hx)
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hvv
    exact ⟨(y, z), hy, hz, by rwa [show x - (y + z) = e by rw [← hsum]; abel]⟩
  let leftPoint (x : G) : G := if h : x ∈ X then (hex_yz x h).choose.1 else 0
  let rightPoint (x : G) : G := if h : x ∈ X then (hex_yz x h).choose.2 else 0
  have hyz : ∀ x ∈ X, leftPoint x ∈ V'_raw ∧ rightPoint x ∈ V'_raw ∧
      x - (leftPoint x + rightPoint x) ∈ ballOn F_E r_E := fun x hx => by
    simp only [leftPoint, rightPoint, hx, ↓reduceDIte]; exact (hex_yz x hx).choose_spec
  -- Split `Fin 3 → ↥X` into internal (`T_in`) and exiting (`T_out`) triples.
  let liftX (u : Fin 3 → ↥X) : Bag3 R_S := toBag3 (fun i => ⟨(u i).val, hXsub (u i).prop⟩)
  let clS (M : Bag3 R_S) : Bag3 R := cl (embBag3Sub hRSR M)
  let D_in : Finset (Bag3 R_S) :=
    Finset.univ.filter fun M => 2 ≤ (Finset.univ.filter fun M' => clS M' = clS M).card
  let T_in : Finset (Fin 3 → ↥X) := Finset.univ.filter fun u => liftX u ∈ D_in
  let T_out : Finset (Fin 3 → ↥X) :=
    Finset.univ.filter fun u =>
      (Finset.univ.filter fun M : Bag3 R_S => clS M = clS (liftX u)).card < 2
  have hpart : T_in.card + T_out.card = X.card ^ 3 := by
    have hcard' := Finset.card_filter_add_card_filter_not (s :=
      (Finset.univ : Finset (Fin 3 → ↥X)))
      (p := fun u => 2 ≤ (Finset.univ.filter fun M : Bag3 R_S => clS M = clS (liftX u)).card)
    have hTeq : T_in = Finset.univ.filter fun u : Fin 3 → ↥X =>
        2 ≤ (Finset.univ.filter fun M : Bag3 R_S => clS M = clS (liftX u)).card := by
      ext u; simp [T_in, D_in]
    have hcard : (Finset.univ : Finset (Fin 3 → ↥X)).card = X.card ^ 3 := by
      simp
    simpa only [← hTeq, T_out, not_le, hcard] using hcard'
  let capture : Prop :=
    ∃ (V_add F_out : Finset G) (r_out : ℕ),
      F_S ⊆ F_out ∧ r_cl ≤ r_out ∧
      (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
      ((F_out \ F_S).card : ℝ) ≤ (5 / 8 : ℝ) * (M_mark : ℝ) ∧
      (r_out : ℝ) ≤ s ^ C_2 * (r_cl : ℝ) ∧
      (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
        ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ)
  have internalCapture (hIn : X.card ^ 3 ≤ 2 * T_in.card) : capture := by
    obtain ⟨τ, hτ_spec, hτ_inj⟩ := exists_internal_bag_shift hRSR cl
    let emb (u : Fin 3 → ↥X) : G × G × G := ((u 0).val, (u 1).val, (u 2).val)
    have hemb_inj : Function.Injective emb := fun u₁ u₂ h => funext fun i => by
      fin_cases i
      · exact Subtype.ext (congrArg Prod.fst h)
      · exact Subtype.ext (congrArg (fun p => p.2.1) h)
      · exact Subtype.ext (congrArg (fun p => p.2.2) h)
    let W_in : Finset (G × G × G) := T_in.image emb
    let tupOf (M : Bag3 R_S) : Fin 3 → ↥R_S := (exists_tuple_of_bag3 M).choose
    have htup_eq : ∀ M : Bag3 R_S, toBag3 (tupOf M) = M :=
      fun M => (exists_tuple_of_bag3 M).choose_spec
    let u_map (ω : G × G × G) : G × G × G :=
      if h : ∃ u ∈ T_in, emb u = ω then
        let v := tupOf (τ (liftX h.choose))
        ((v 0).val, (v 1).val, (v 2).val)
      else (0, 0, 0)
    have hu_eq : ∀ u ∈ T_in, u_map (emb u) =
        let v := tupOf (τ (liftX u)); ((v 0).val, (v 1).val, (v 2).val) := fun u hu => by
      have hex : ∃ u' ∈ T_in, emb u' = emb u := ⟨u, hu, rfl⟩
      have heq : hex.choose = u := hemb_inj hex.choose_spec.2
      simp only [u_map, hex, ↓reduceDIte, heq]
    have hms_RS : ∀ v : Fin 3 → ↥R_S,
        ((toBag3 v).val.map Subtype.val : Multiset G) = {(v 0).val, (v 1).val, (v 2).val} := by
      intro v
      change (↑((List.ofFn v).map Subtype.val) : Multiset G) = _
      simp [List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Multiset.insert_eq_cons]
      rfl
    have hms_X : ∀ u : Fin 3 → ↥X,
        ((liftX u).val.map Subtype.val : Multiset G) = {(u 0).val, (u 1).val, (u 2).val} := by
      intro u
      change (↑((List.ofFn (fun i : Fin 3 => (⟨(u i).val, hXsub (u i).prop⟩ : ↥R_S))).map
        Subtype.val) : Multiset G) = _
      simp [List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Multiset.insert_eq_cons]
      rfl
    have hWin_ge : (1 / 2 : ℝ) * (X.card : ℝ) ^ 3 ≤ (W_in.card : ℝ) := by
      rw [Finset.card_image_of_injective _ hemb_inj]
      have : (X.card : ℝ) ^ 3 ≤ 2 * (T_in.card : ℝ) := by exact_mod_cast hIn
      linarith only [this]
    have hMrad_100k : (100000 : ℝ) * (r_E : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) := by
      have h100k : (100000 : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 5) := by
        have := Real.add_one_le_exp ((Real.log s) ^ 2 / 5)
        have hsq : (10 ^ 25 : ℝ) ≤ (Real.log s) ^ 2 := by nlinarith [hlogs25]
        linarith only [this, hsq]
      exact (mul_le_mul_of_nonneg_right h100k (Nat.cast_nonneg _)).trans hMrad_E
    obtain ⟨V_add, F_out, r_out, hFEout, hrEout, hVadd_le, hFout_diff, hrout_ub, hcov_ge⟩ :=
      hB1 hs_B1 hRSne hXsub h0V' (hF0S.trans hFSE) hr0 ((hr0S.trans hrScl).trans hrclE)
        hPack hRS_ge hRS_le hX_ge hV'_le
        (by linarith only [hFE_bud, Nat.cast_nonneg (α := ℝ) M_mark])
        hMmark hMrad_100k hθ leftPoint rightPoint W_in u_map hyz
        (fun ω hω => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hω
          exact ⟨(u 0).prop, (u 1).prop, (u 2).prop⟩)
        hWin_ge
        (fun ω hω => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hω; rw [hu_eq u hu]
          exact ⟨(tupOf _ 0).prop, (tupOf _ 1).prop, (tupOf _ 2).prop⟩)
        (fun ω hω => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hω; rw [hu_eq u hu]
          intro heq
          have hτ_eq' : (τ (liftX u)).val.map Subtype.val = (liftX u).val.map Subtype.val := by
            rw [← htup_eq (τ (liftX u)), hms_RS, hms_X]; exact heq
          have hτ_eq : (τ (liftX u)).val = (liftX u).val :=
            Multiset.map_injective Subtype.val_injective hτ_eq'
          exact (hτ_spec (liftX u) (Finset.mem_filter.mp hu).2).2.2 (Subtype.ext hτ_eq))
        (fun ω hω => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hω; rw [hu_eq u hu]
          have hcl_eq : cl (embBag3Sub hRSR (liftX u)) = cl (embBag3Sub hRSR (τ (liftX u))) :=
            (hτ_spec (liftX u) (Finset.mem_filter.mp hu).2).2.1.symm
          have hd := hdiam _ _ hcl_eq
          rw [← htup_eq (τ (liftX u))] at hd
          dsimp only [liftX] at hd
          simp only [bag3Sum_embBag3Sub, Fin.sum_univ_three] at hd
          exact ballOn_mono hFSE hrclE hd)
        (fun t => by
          by_cases hne : (W_in.filter fun ω => u_map ω = t).Nonempty
          · obtain ⟨ω₀, hω₀⟩ := hne
            obtain ⟨hω₀W, hu₀t⟩ := Finset.mem_filter.mp hω₀
            obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hω₀W
            have hsub : (W_in.filter fun ω => u_map ω = t) ⊆
                W_in.filter fun ω => ({ω.1, ω.2.1, ω.2.2} : Multiset G) =
                  {(u₀ 0).val, (u₀ 1).val, (u₀ 2).val} := by
              intro ω hω
              obtain ⟨hωW, hut⟩ := Finset.mem_filter.mp hω
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hωW
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu, ?_⟩
              rw [hu_eq u hu] at hut; rw [hu_eq u₀ hu₀] at hu₀t
              have hveq := hut.trans hu₀t.symm
              have hm_eq : (τ (liftX u)).val.map Subtype.val =
                  (τ (liftX u₀)).val.map Subtype.val := by
                rw [← htup_eq (τ (liftX u)), ← htup_eq (τ (liftX u₀)), hms_RS, hms_RS]
                dsimp only at hveq
                have htupOf_eq : (tupOf (τ (liftX u)) 0).val = (tupOf (τ (liftX u₀)) 0).val :=
                  congrArg Prod.fst hveq
                have htupOf_eq' : (tupOf (τ (liftX u)) 1).val = (tupOf (τ (liftX u₀)) 1).val :=
                  congrArg (fun p => p.2.1) hveq
                have htupOf_eq'' : (tupOf (τ (liftX u)) 2).val = (tupOf (τ (liftX u₀)) 2).val :=
                  congrArg (fun p => p.2.2) hveq
                rw [htupOf_eq, htupOf_eq', htupOf_eq'']
              have hτeq : τ (liftX u) = τ (liftX u₀) :=
                Subtype.ext (Multiset.map_injective Subtype.val_injective hm_eq)
              have hbeq : liftX u = liftX u₀ :=
                hτ_inj (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hu₀).2 hτeq
              simpa only [emb, ← hms_X u, ← hms_X u₀] using
                congrArg (fun M : Bag3 R_S => M.val.map Subtype.val) hbeq
            exact (Finset.card_le_card hsub).trans
              (card_triple_same_multiset_le_six W_in (u₀ 0).val (u₀ 1).val (u₀ 2).val)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp)
    refine ⟨V_add, F_out, r_out, hFSE.trans hFEout, hrclE.trans hrEout, hVadd_le, ?_, ?_, ?_⟩
    · have hsub : F_out \ F_S ⊆ (F_out \ F_E) ∪ (F_E \ F_S) := fun x hx => by
        obtain ⟨ho, hS⟩ := Finset.mem_sdiff.mp hx
        by_cases hE : x ∈ F_E
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hE, hS⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ho, hE⟩)
      have hcardF_le : ((F_out \ F_S).card : ℝ) ≤
          ((F_out \ F_E).card : ℝ) + ((F_E \ F_S).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith only [hcardF_le, hFout_diff, hFE_FS_bud, Nat.cast_nonneg (α := ℝ) M_mark]
    · have h9k : (9000 : ℝ) ≤ s ^ (max C_B2 10) := by
        have hconst_le : (9000 : ℝ) ≤ Real.log s := by norm_num at hlogs25; linarith
        have hlogs_le'' : Real.log s ≤ s ^ (10 : ℝ) := by
          have := Real.log_le_sub_one_of_pos hs0
          have hs_le : s ≤ s ^ (10 : ℝ) := by
            calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
              _ ≤ s ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
          linarith only [this, hs_le]
        exact (hconst_le.trans hlogs_le'').trans (Real.rpow_le_rpow_of_exponent_le
          hs1.le (le_max_right _ _))
      calc (r_out : ℝ) ≤ 9000 * (r_E : ℝ) := hrout_ub
        _ ≤ s ^ (max C_B2 10) * (s ^ C_2A * (r_cl : ℝ)) :=
            mul_le_mul h9k hrE_ub (Nat.cast_nonneg _) (Real.rpow_nonneg hs0.le _)
        _ = s ^ C_2 * (r_cl : ℝ) := by rw [← mul_assoc, ← Real.rpow_add hs0]
    · have hsub_cov : R_S ∩ (V_add + V_add + ballOn F_out r_out) ⊆
          R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out) :=
        Finset.inter_subset_inter Subset.rfl (Finset.add_subset_add
          (Finset.add_subset_add Finset.subset_union_right Finset.subset_union_right) Subset.rfl)
      have hlogs_le' : (1 / (10 ^ 7 * (Real.log s) ^ 4)) ≤ 1 / 8 := by
        have hlogs_one : (1 : ℝ) ≤ (Real.log s) ^ 4 :=
          one_le_pow₀ (by norm_num at hlogs25; linarith)
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hlogs_pos 4)) (by norm_num)]
        linarith only [hlogs_one]
      exact (mul_le_mul_of_nonneg_right hlogs_le' (Nat.cast_nonneg _)).trans
        (hcov_ge.trans (by exact_mod_cast Finset.card_le_card hsub_cov))
  have externalCapture (hIn : ¬ (X.card ^ 3 ≤ 2 * T_in.card)) : capture := by
    have hTout_ge : (1 / 2 : ℝ) * (X.card : ℝ) ^ 3 ≤ (T_out.card : ℝ) := by
      have : X.card ^ 3 ≤ 2 * T_out.card := by omega
      have hR : (X.card : ℝ) ^ 3 ≤ 2 * (T_out.card : ℝ) := by exact_mod_cast this
      linarith only [hR]
    obtain ⟨W_out, z, hWcard, hWsub, hzR, hz_out, hzsum, hz6⟩ :=
      partners_of_exiting_subtriples hRSR hXsub cl hcl2 hdiam
    have hV_rpow : (V.card : ℝ) ≤ s ^ (1 + α_B2) := by
      have hα_cub : (100 / α_B2) ^ 3 ≤ Real.log s :=
        (le_max_right _ _).trans ((le_max_left _ _).trans hlogs)
      have hα_le : 100 / α_B2 ≤ (Real.log s) ^ ((1 : ℝ) / 3) := by
        have hα_le' : ((100 / α_B2) ^ 3) ^ ((1 : ℝ) / 3) ≤ (Real.log s) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hα_cub (by norm_num)
        have hα_eq : ((100 / α_B2) ^ 3) ^ ((1 : ℝ) / 3) = 100 / α_B2 := by
          rw [← Real.rpow_natCast (100 / α_B2) 3, ← Real.rpow_mul (by positivity)]; norm_num
        linarith only [hα_le', hα_eq]
      have hlogs_le : (Real.log s) ^ ((1 : ℝ) / 3) ≤ (Real.log s) ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num at hlogs25; linarith) (by norm_num)
      have hprod : (100 / α_B2) * s0 ≤ Real.log s := by
        calc (100 / α_B2) * s0 ≤ (Real.log s) ^ ((2 : ℝ) / 5) * s0 :=
              mul_le_mul_of_nonneg_right (hα_le.trans hlogs_le) (by positivity)
          _ = Real.log s := by dsimp only [s0]; rw [← Real.rpow_add hlogs_pos]; norm_num
      have h25s0 : 25 * s0 ≤ α_B2 * Real.log s := by
        have hm := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ α_B2 / 4)
        have hlhs : (α_B2 / 4) * ((100 / α_B2) * s0) = 25 * s0 := by
          rw [← mul_assoc, div_mul_div_comm, mul_comm α_B2 100,
            mul_div_mul_right _ _ hαB2_pos.ne']; norm_num
        linarith only [hm, hlhs,
          mul_le_mul_of_nonneg_right (by linarith only [hαB2_pos] : α_B2 / 4 ≤ α_B2)
            hlogs_pos.le]
      calc (V.card : ℝ) ≤ s * Real.exp (25 * s0) := hV_le
        _ = Real.exp (Real.log s + 25 * s0) := by rw [Real.exp_add, Real.exp_log hs0]
        _ ≤ Real.exp (Real.log s * (1 + α_B2)) := Real.exp_le_exp.mpr (by linarith only [h25s0])
        _ = s ^ (1 + α_B2) := (Real.rpow_def_of_pos hs0 _).symm
    obtain ⟨V_add, F_out, r_out, hFEout, hrEout, hVadd_le, hFout_diff, hrout_ub, hcov_ge⟩ :=
      hB2 hs_B2 hRSne hRSR hXsub h0V ⟨0, h0V'⟩ hF0S hFSE hr0 hr0S (hrScl.trans hrclE)
        hPack hR_ub hRS_ge hRS_le hX_ge hV_rpow hV'_le hFE_card hFE_bud hMmark hMrad_E hθ
        hRS_sep hRS_cov leftPoint rightPoint W_out z hyz hWsub (by rw [hWcard]; exact hTout_ge)
        hzR hz_out (fun ω hω => ballOn_mono hFSE hrclE (hzsum ω hω)) hz6
    refine ⟨V_add, F_out, r_out, hFSE.trans hFEout, hrclE.trans hrEout, hVadd_le, ?_, ?_,
      hcov_ge⟩
    · have hsub : F_out \ F_S ⊆ (F_out \ F_E) ∪ (F_E \ F_S) := fun x hx => by
        obtain ⟨ho, hS⟩ := Finset.mem_sdiff.mp hx
        by_cases hE : x ∈ F_E
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hE, hS⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ho, hE⟩)
      have hcardF_le : ((F_out \ F_S).card : ℝ) ≤
          ((F_out \ F_E).card : ℝ) + ((F_E \ F_S).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith only [hcardF_le, hFout_diff, hFE_FS_bud, Nat.cast_nonneg (α := ℝ) M_mark]
    · calc (r_out : ℝ) ≤ s ^ C_B2 * (r_E : ℝ) := hrout_ub
        _ ≤ s ^ (max C_B2 10) * (s ^ C_2A * (r_cl : ℝ)) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le hs1.le (le_max_left _ _))
              hrE_ub (Nat.cast_nonneg _) (by positivity)
        _ = s ^ C_2 * (r_cl : ℝ) := by rw [← mul_assoc, ← Real.rpow_add hs0]
  exact Classical.byCases internalCapture externalCapture

/-- Bounds on the number of marks, radii and iterations in `contract_rank_one`. -/
lemma rank_one_packing_bounds {s : ℝ} (hs0 : 0 < s)
    (hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s) :
    let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
    let M_mark : ℕ := Nat.floor (s * Real.exp (-19.1 * s0))
    let M_rad : ℕ := Nat.ceil (Real.exp ((Real.log s) ^ 2))
    let T_max : ℕ := Nat.ceil (Real.exp (2.05 * s0))
    (Real.log s) ^ 2 ≤ Real.exp (0.1 * s0) ∧
    (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (M_mark : ℝ) ∧
    (M_mark : ℝ) ≤ s * Real.exp (-19.1 * s0) ∧
    ((T_max * M_mark : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (s * Real.exp (-17 * s0)) ∧
    1 ≤ M_rad ∧
    200 ≤ M_rad ∧
    Real.exp ((Real.log s) ^ 2) ≤ (M_rad : ℝ) ∧
    (T_max : ℝ) * Real.log ((2 * M_rad + 1 : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * Real.exp (3 * s0) ∧
    (1 - (Real.exp (-2 * s0) / 2) / 2) ^ T_max ≤ 1 / 2 := by
  intro s0 M_mark M_rad T_max
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs0_ge : (10 ^ 15 : ℝ) ≤ s0 := by
    have hpow_le' : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s0 :=
      Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 ^ 15 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le', hpow_eq]
  have hlogs_le_exp01 : (Real.log s) ^ 2 ≤ Real.exp (0.1 * s0) := by
    have hs0_pow : (Real.log s) ^ 2 ≤ s0 ^ 4 := by
      have hlogs_le : (Real.log s) ^ (2 : ℝ) ≤ (Real.log s) ^ ((12 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num at hlogs25; linarith) (by norm_num)
      have hlogs_eq : (Real.log s) ^ ((12 : ℝ) / 5) = s0 ^ 4 := by
        dsimp only [s0]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogs_pos.le]; norm_num
      rw [← Real.rpow_two (Real.log s)]; linarith only [hlogs_le, hlogs_eq]
    have hfac5 := Real.sum_le_exp_of_nonneg (show 0 ≤ 0.1 * s0 by linarith only [hs0_ge]) 6
    have hs0_le : (0.1 * s0) ^ 5 / 120 ≤ Real.exp (0.1 * s0) := by
      have hterm := Finset.single_le_sum (f := fun i => (0.1 * s0) ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg (by linarith only [hs0_ge]) i) (Nat.cast_nonneg _))
        (by decide : 5 ∈ Finset.range 6)
      rw [show ((5 : ℕ).factorial : ℝ) = 120 by norm_num [Nat.factorial]] at hterm
      exact hterm.trans hfac5
    have hcoef5 : s0 ^ 4 ≤ (0.1 * s0) ^ 5 / 120 := by
      have hpow : (0.1 * s0) ^ 5 / 120 = ((0.1 : ℝ) ^ 5 / 120 * s0) * s0 ^ 4 := by ring
      rw [hpow]
      have hs0_one : (1 : ℝ) ≤ (0.1 : ℝ) ^ 5 / 120 * s0 := by linarith only [hs0_ge]
      nlinarith only [hs0_one, pow_nonneg (show 0 ≤ s0 by linarith only [hs0_ge]) 4]
    exact (hs0_pow.trans hcoef5).trans hs0_le
  have h19_s0 : 19.1 * s0 ≤ 0.001 * Real.log s := by
    have hpow_le : (10 ^ 10 : ℝ) ≤ (Real.log s) ^ ((2 : ℝ) / 5) := by
      have hpow_le' : ((10 : ℝ) ^ (25 : ℕ)) ^ ((2 : ℝ) / 5) ≤ (Real.log s) ^ ((2 :
        ℝ) / 5) :=
        Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
      have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((2 : ℝ) / 5) = (10 ^ 10 : ℝ) := by
        rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [hpow_le', hpow_eq]
    have hprod : (10 ^ 10 : ℝ) * s0 ≤ Real.log s := by
      calc (10 ^ 10 : ℝ) * s0 ≤ (Real.log s) ^ ((2 : ℝ) / 5) * s0 :=
            mul_le_mul_of_nonneg_right hpow_le (by linarith only [hs0_ge])
        _ = Real.log s := by dsimp only [s0]; rw [← Real.rpow_add hlogs_pos]; norm_num
    linarith only [hprod, hs0_ge]
  have hs_exp191_big : (1000 : ℝ) ≤ s * Real.exp (-19.1 * s0) := by
    have hexplog_le : Real.exp (0.999 * Real.log s) ≤ s * Real.exp (-19.1 * s0) := by
      calc Real.exp (0.999 * Real.log s)
          ≤ Real.exp (Real.log s + (-19.1 * s0)) :=
            Real.exp_le_exp.mpr (by linarith only [h19_s0])
        _ = s * Real.exp (-19.1 * s0) := by rw [Real.exp_add, Real.exp_log hs0]
    have hadd := Real.add_one_le_exp (0.999 * Real.log s)
    linarith only [hexplog_le, hadd, hlogs25]
  have hMmark_ge : (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (M_mark : ℝ) := by
    have hlt := Nat.lt_floor_add_one (s * Real.exp (-19.1 * s0))
    have hs_le : (0.99 : ℝ) * (s * Real.exp (-19.1 * s0)) ≤ (M_mark : ℝ) := by
      dsimp only [M_mark]; linarith only [hlt, hs_exp191_big]
    have he : Real.exp (-19.2 * s0) ≤ Real.exp (-19.1 * s0) :=
      Real.exp_le_exp.mpr (by linarith only [hs0_ge])
    have hs_le' : (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ 0.99 * (s *
      Real.exp (-19.1 * s0)) := by
      have hm := mul_le_mul_of_nonneg_left he hs0.le
      have hpos := mul_nonneg hs0.le (Real.exp_pos (-19.1 * s0)).le
      have heq : (0.9 : ℝ) * s * Real.exp (-19.2 * s0) = 0.9 * (s * Real.exp (-19.2 * s0)) := by
          ring
      linarith only [hm, hpos, heq]
    exact hs_le'.trans hs_le
  have hMmark_le : (M_mark : ℝ) ≤ s * Real.exp (-19.1 * s0) :=
    Nat.floor_le (mul_nonneg hs0.le (Real.exp_pos _).le)
  have hTmax_le : (T_max : ℝ) ≤ 2 * Real.exp (2.05 * s0) := by
    have hlt := Nat.ceil_lt_add_one (Real.exp_pos (2.05 * s0)).le
    have hexps0_one : (1 : ℝ) ≤ Real.exp (2.05 * s0) :=
      Real.one_le_exp (by linarith only [hs0_ge])
    dsimp only [T_max]; linarith only [hlt, hexps0_one]
  have hTM_le : ((T_max * M_mark : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (s * Real.exp (-17 * s0)) := by
    rw [Nat.cast_mul]
    have hconst_le'' : (4 : ℝ) ≤ Real.exp (0.05 * s0) := by
      have := Real.add_one_le_exp (0.05 * s0); linarith only [this, hs0_ge]
    have hex : 2 * Real.exp (2.05 * s0) * Real.exp (-19.1 * s0) ≤
        (1 / 2 : ℝ) * Real.exp (-17 * s0) := by
      rw [mul_assoc, ← Real.exp_add]
      have hpow_le' : Real.exp (2.05 * s0 + -19.1 * s0) =
          Real.exp (-17 * s0) * (Real.exp (0.05 * s0))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [hpow_le']
      have hi : (Real.exp (0.05 * s0))⁻¹ ≤ 1 / 4 := by
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num), show ((1 / 4 : ℝ))⁻¹ =
          4 by norm_num]
        exact hconst_le''
      have := mul_le_mul_of_nonneg_left hi (Real.exp_pos (-17 * s0)).le
      linarith only [this]
    calc (T_max : ℝ) * (M_mark : ℝ)
        ≤ (2 * Real.exp (2.05 * s0)) * (s * Real.exp (-19.1 * s0)) :=
          mul_le_mul hTmax_le hMmark_le (Nat.cast_nonneg _)
            (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      _ = s * (2 * Real.exp (2.05 * s0) * Real.exp (-19.1 * s0)) := by ring
      _ ≤ s * ((1 / 2 : ℝ) * Real.exp (-17 * s0)) := mul_le_mul_of_nonneg_left hex hs0.le
      _ = (1 / 2 : ℝ) * (s * Real.exp (-17 * s0)) := by ring
  have hMrad1 : 1 ≤ M_rad := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hMrad_ge : Real.exp ((Real.log s) ^ 2) ≤ (M_rad : ℝ) := Nat.le_ceil _
  have hMrad_le : (M_rad : ℝ) ≤ 2 * Real.exp ((Real.log s) ^ 2) := by
    have hlt := Nat.ceil_lt_add_one (Real.exp_pos ((Real.log s) ^ 2)).le
    have hexplog_one : (1 : ℝ) ≤ Real.exp ((Real.log s) ^ 2) := Real.one_le_exp (sq_nonneg _)
    dsimp only [M_rad]; linarith only [hlt, hexplog_one]
  have hTlogM : (T_max : ℝ) * Real.log ((2 * M_rad + 1 : ℕ) : ℝ) ≤
      (1 / 4 : ℝ) * Real.exp (3 * s0) := by
    have h2M : ((2 * M_rad + 1 : ℕ) : ℝ) ≤ Real.exp (2 * (Real.log s) ^ 2) := by
      have hconst_leBound : (5 : ℝ) ≤ Real.exp ((Real.log s) ^ 2) := by
        have hsq : (10 ^ 25 : ℝ) ≤ (Real.log s) ^ 2 := by nlinarith only [hlogs25]
        have := Real.add_one_le_exp ((Real.log s) ^ 2); linarith only [this, hsq]
      calc ((2 * M_rad + 1 : ℕ) : ℝ) = 2 * (M_rad : ℝ) + 1 := by push_cast; ring
        _ ≤ 5 * Real.exp ((Real.log s) ^ 2) := by
            linarith only [hMrad_le, Real.one_le_exp (sq_nonneg (Real.log s))]
        _ ≤ Real.exp ((Real.log s) ^ 2) * Real.exp ((Real.log s) ^ 2) :=
            mul_le_mul_of_nonneg_right hconst_leBound (Real.exp_pos _).le
        _ = Real.exp (2 * (Real.log s) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have hlog2M : Real.log ((2 * M_rad + 1 : ℕ) : ℝ) ≤ 2 * (Real.log s) ^ 2 := by
      have := Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) h2M
      rwa [Real.log_exp] at this
    have hconst_le : (16 : ℝ) ≤ Real.exp (0.85 * s0) := by
      have := Real.add_one_le_exp (0.85 * s0); linarith only [this, hs0_ge]
    calc (T_max : ℝ) * Real.log ((2 * M_rad + 1 : ℕ) : ℝ)
        ≤ (2 * Real.exp (2.05 * s0)) * (2 * (Real.log s) ^ 2) :=
          mul_le_mul hTmax_le hlog2M
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M_rad + 1 by omega)))
            (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      _ ≤ 4 * Real.exp (2.05 * s0) * Real.exp (0.1 * s0) := by
          have := mul_le_mul_of_nonneg_left hlogs_le_exp01
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_pos (2.05 * s0)).le)
          linarith only [this]
      _ = 4 * Real.exp (2.15 * s0) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 4 : ℝ) * (Real.exp (0.85 * s0) * Real.exp (2.15 * s0)) := by
          have := mul_le_mul_of_nonneg_right hconst_le (Real.exp_pos (2.15 * s0)).le
          linarith only [this]
      _ = (1 / 4 : ℝ) * Real.exp (3 * s0) := by rw [← Real.exp_add]; congr 2; ring
  have hMrad200 : 200 ≤ M_rad := by
    have hconst_le' : (200 : ℝ) ≤ (M_rad : ℝ) := by
      have hadd := Real.add_one_le_exp ((Real.log s) ^ 2)
      have hsq : (10 ^ 25 : ℝ) ≤ (Real.log s) ^ 2 := by nlinarith only [hlogs25]
      linarith only [hadd, hsq, hMrad_ge]
    exact_mod_cast hconst_le'
  have hpow_half : (1 - (Real.exp (-2 * s0) / 2) / 2) ^ T_max ≤ 1 / 2 := by
    let θ_s : ℝ := Real.exp (-2 * s0) / 2
    have hθ1 : θ_s ≤ 1 := by
      have : Real.exp (-2 * s0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs0_ge])
      dsimp only [θ_s]; linarith
    have hq_exp : 1 - θ_s / 2 ≤ Real.exp (-(θ_s / 2)) := by
      have := Real.add_one_le_exp (-(θ_s / 2)); linarith
    have hq_nn : 0 ≤ 1 - θ_s / 2 := by linarith only [hθ1]
    have hT_ge : Real.exp (2.05 * s0) ≤ (T_max : ℝ) := Nat.le_ceil _
    have hprod : (4 : ℝ) ≤ (T_max : ℝ) * (θ_s / 2) := by
      have hexps0_le : Real.exp (0.05 * s0) / 4 ≤ (T_max : ℝ) * (θ_s / 2) := by
        have hmul := mul_le_mul_of_nonneg_right hT_ge
          (div_nonneg (div_nonneg (Real.exp_pos _).le (by norm_num)) (by norm_num) : 0 ≤ θ_s / 2)
        have hexps0_eq : Real.exp (2.05 * s0) * (θ_s / 2) = Real.exp (0.05 * s0) / 4 := by
          dsimp only [θ_s]
          rw [show Real.exp (2.05 * s0) * (Real.exp (-2 * s0) / 2 / 2) =
            Real.exp (2.05 * s0) * Real.exp (-2 * s0) / 4 by ring, ← Real.exp_add]
          congr 2; ring
        linarith only [hmul, hexps0_eq]
      have hconst_le : (16 : ℝ) ≤ Real.exp (0.05 * s0) := by
        have := Real.add_one_le_exp (0.05 * s0); linarith only [this, hs0_ge]
      linarith only [hexps0_le, hconst_le]
    calc (1 - θ_s / 2) ^ T_max ≤ (Real.exp (-(θ_s / 2))) ^ T_max :=
          pow_le_pow_left₀ hq_nn hq_exp T_max
      _ = Real.exp (-((T_max : ℝ) * (θ_s / 2))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith only [hprod])
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          have := Real.add_one_le_exp (4 : ℝ); norm_num at this ⊢; linarith
  exact ⟨hlogs_le_exp01, hMmark_ge, hMmark_le, hTM_le, hMrad1, hMrad200, hMrad_ge, hTlogM,
    hpow_half⟩

end

end TripleSums
