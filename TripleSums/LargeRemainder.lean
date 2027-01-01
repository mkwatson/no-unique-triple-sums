/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.OccupiedCoordinates
public import TripleSums.BinaryReduction
public import TripleSums.TernaryCover

/-!
Repeated capture covers at least 99.9 percent of the large remainder. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Per-round covering fraction `c_step = min(c_I, 10^(-25) / 10^6)`, independent of all
precision parameters. -/
noncomputable def captureRate : ℝ :=
  min cIConst ((10 : ℝ) ^ (-25 : ℤ) / 1000000)

lemma captureRate_pos : 0 < captureRate := by
  unfold captureRate cIConst; positivity

lemma captureRate_le_half : captureRate ≤ 1 / 2 :=
  (min_le_right _ _).trans (by norm_num)

/-- Explicit constant round horizon `T_max = ⌈log 1000 / c_step⌉ + 1`. -/
noncomputable def captureLimit : ℕ :=
  Nat.ceil (Real.log 1000 / captureRate) + 1

omit [AddCommGroup G] in
/-- If `u : Fin 3 → α` is injective and `toBag3 v ≠ toBag3 u`, then `u` and `v` have distinct
images as `Finset α`. -/
private lemma image_ne_of_inj_of_toBag3_ne {rest : Finset G} {u v : Fin 3 → ↥rest}
    (hu : Function.Injective u) (hne : toBag3 v ≠ toBag3 u) :
    Finset.univ.image u ≠ Finset.univ.image v := by
  intro him
  have hcu : (Finset.univ.image u).card = 3 := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
  have hcv : (Finset.univ.image v).card = 3 := him ▸ hcu
  have hv : Function.Injective v := by
    have hcard_eq : (Finset.univ.image v).card = (Finset.univ : Finset (Fin 3)).card := by
      rw [hcv, Finset.card_univ, Fintype.card_fin]
    have hinjOn := Finset.card_image_iff.mp hcard_eq
    exact fun i j hij => hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hnd_u : (toBag3 u).val.Nodup := by
    change (↑(List.ofFn u) : Multiset ↥rest).Nodup
    rw [Multiset.coe_nodup, List.nodup_ofFn]; exact hu
  have hnd_v : (toBag3 v).val.Nodup := by
    change (↑(List.ofFn v) : Multiset ↥rest).Nodup
    rw [Multiset.coe_nodup, List.nodup_ofFn]; exact hv
  have hmem_bag : ∀ (w : Fin 3 → ↥rest) (x : ↥rest),
      x ∈ (toBag3 w).val ↔ x ∈ Finset.univ.image w := fun w x => by
    change x ∈ (↑(List.ofFn w) : Multiset ↥rest) ↔ x ∈ Finset.univ.image w
    simp only [Multiset.mem_coe, List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]
  apply hne
  exact Subtype.ext ((Multiset.Nodup.ext hnd_v hnd_u).mpr fun x => by
    rw [hmem_bag, hmem_bag, him])

omit [AddCommGroup G] in
/-- At most `6` ordered triples in `G^3` share a given 3-element multiset `{a, b, c}`. -/
lemma card_triple_same_multiset_le_six (W : Finset (G × G × G)) (a b c : G) :
    (W.filter fun ω => ({ω.1, ω.2.1, ω.2.2} : Multiset G) = {a, b, c}).card ≤ 6 := by
  let P6 : Finset (G × G × G) :=
    {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
  have hP6_le : P6.card ≤ 6 := by
    have hleft :=
        Finset.card_insert_le (a, b, c) {(a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hright := Finset.card_insert_le (a, c, b) {(b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hcard'' := Finset.card_insert_le (b, a, c) {(b, c, a), (c, a, b), (c, b, a)}
    have hcard' := Finset.card_insert_le (b, c, a) {(c, a, b), (c, b, a)}
    have hcard := Finset.card_insert_le (c, a, b) {(c, b, a)}
    have hcardc_eq : ({(c, b, a)} : Finset (G × G × G)).card = 1 := Finset.card_singleton _
    dsimp only [P6]
    omega
  have hsub : (W.filter fun ω => ({ω.1, ω.2.1, ω.2.2} : Multiset G) = {a, b, c}) ⊆ P6 := by
    intro ω hω
    rcases ω with ⟨x, y, z⟩
    have hms : ({x, y, z} : Multiset G) = {a, b, c} := (Finset.mem_filter.mp hω).2
    have hmem_x : x ∈ ({a, b, c} : Multiset G) := hms ▸ Multiset.mem_cons_self x _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem_x
    have hpair : ∀ {u₁ u₂ v₁ v₂ : G}, ({u₁, u₂} : Multiset G) = {v₁, v₂} →
        (u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁) := by
      intro u₁ u₂ v₁ v₂ hp
      have hm1 : u₁ ∈ ({v₁, v₂} : Multiset G) := hp ▸ Multiset.mem_cons_self u₁ _
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm1
      rcases hm1 with rfl | rfl
      · left; refine ⟨rfl, ?_⟩
        have hc := Multiset.cons_inj_right u₁ |>.mp hp
        exact Multiset.singleton_inj.mp hc
      · right; refine ⟨rfl, ?_⟩
        rw [Multiset.pair_comm v₁ u₁] at hp
        have hc := Multiset.cons_inj_right u₁ |>.mp hp
        exact Multiset.singleton_inj.mp hc
    rcases hmem_x with rfl | rfl | rfl
    · have hp : ({y, z} : Multiset G) = {b, c} := Multiset.cons_inj_right x |>.mp hms
      rcases hpair hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P6]
    · have hswap : ({a, x, c} : Multiset G) = {x, a, c} := Multiset.cons_swap a x {c}
      rw [hswap] at hms
      have hp : ({y, z} : Multiset G) = {a, c} := Multiset.cons_inj_right x |>.mp hms
      rcases hpair hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P6]
    · have hswap : ({a, b, x} : Multiset G) = {x, a, b} := by
        calc ({a, b, x} : Multiset G) = {a, x, b} := by
              congr 1; exact Multiset.pair_comm b x
          _ = {x, a, b} := Multiset.cons_swap a x {b}
      rw [hswap] at hms
      have hp : ({y, z} : Multiset G) = {a, b} := Multiset.cons_inj_right x |>.mp hms
      rcases hpair hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P6]
  exact (Finset.card_le_card hsub).trans hP6_le

/-- From the exiting-triple set `T_out ⊆ (Fin 3 → ↥rest)` of a cluster partition `cl`, build
the embedded triple set `W ⊆ rest^3` and an at-most-`6`-to-`1` partner map `z : W → R^3 \
rest^3` with sum error in `ballOn marks radius`. -/
lemma partners_of_exiting_triples {R rest marks : Finset G} {radius : ℕ}
    (hsub : rest ⊆ R) (cl : Bag3 R → Bag3 R)
    (hcl2 : ∀ M : Bag3 R, 2 ≤ (Finset.univ.filter fun M' : Bag3 R => cl M' = cl M).card)
    (hdiam : ∀ M₁ M₂ : Bag3 R, cl M₁ = cl M₂ →
      bag3Sum M₁ - bag3Sum M₂ ∈ ballOn marks radius) :
    let lift (u : Fin 3 → ↥rest) : Bag3 R := toBag3 (fun i => ⟨(u i).val, hsub (u i).prop⟩)
    let T_out : Finset (Fin 3 → ↥rest) :=
      Finset.univ.filter fun u =>
        (Finset.univ.filter fun M : Bag3 rest =>
          cl ⟨M.val.map fun x => ⟨x.val, hsub x.prop⟩, by simp [M.prop]⟩ =
            cl (lift u)).card < 2
    ∃ (W : Finset (G × G × G)) (z : G × G × G → G × G × G),
      W.card = T_out.card ∧
      (∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest) ∧
      (∀ ω ∈ W, (z ω).1 ∈ R ∧ (z ω).2.1 ∈ R ∧ (z ω).2.2 ∈ R) ∧
      (∀ ω ∈ W, (z ω).1 ∉ rest ∨ (z ω).2.1 ∉ rest ∨ (z ω).2.2 ∉ rest) ∧
      (∀ ω ∈ W, (ω.1 + ω.2.1 + ω.2.2) - ((z ω).1 + (z ω).2.1 + (z ω).2.2) ∈
        ballOn marks radius) ∧
      (∀ t : G × G × G, (W.filter fun ω => z ω = t).card ≤ 6) := by
  classical
  intro lift T_out
  let emb (u : Fin 3 → ↥rest) : G × G × G := ((u 0).val, (u 1).val, (u 2).val)
  have hemb_inj : Function.Injective emb := fun u₁ u₂ h => funext fun i => by
    fin_cases i
    · exact Subtype.ext (congrArg Prod.fst h)
    · exact Subtype.ext (congrArg (fun p => p.2.1) h)
    · exact Subtype.ext (congrArg (fun p => p.2.2) h)
  let W : Finset (G × G × G) := T_out.image emb
  have hW_card : W.card = T_out.card := Finset.card_image_of_injective _ hemb_inj
  have hex_mate : ∀ u : Fin 3 → ↥rest, u ∈ T_out →
      ∃ v : Fin 3 → ↥R, cl (toBag3 v) = cl (lift u) ∧
        ((v 0).val ∉ rest ∨ (v 1).val ∉ rest ∨ (v 2).val ∉ rest) := by
    intro u hu
    have hlt2 := (Finset.mem_filter.mp hu).2
    have hge2 := hcl2 (lift u)
    have hex_ne : ∃ M' : Bag3 R, cl M' = cl (lift u) ∧ M' ≠ lift u := by
      obtain ⟨M₁, hM₁, M₂, hM₂, hfirstPair⟩ := Finset.one_lt_card.mp (by omega : 1 <
        (Finset.univ.filter fun M' : Bag3 R => cl M' = cl (lift u)).card)
      by_cases hleft : M₁ = lift u
      · exact ⟨M₂, (Finset.mem_filter.mp hM₂).2, fun h => hfirstPair (hleft.trans h.symm)⟩
      · exact ⟨M₁, (Finset.mem_filter.mp hM₁).2, hleft⟩
    obtain ⟨M', hclM', hneM'⟩ := hex_ne
    obtain ⟨v, hv⟩ := exists_tuple_of_bag3 M'
    refine ⟨v, hv.symm ▸ hclM', ?_⟩
    by_contra hall
    push Not at hall
    have hv_in : ∀ k : Fin 3, (v k).val ∈ rest := fun k => by
      fin_cases k <;> [exact hall.1; exact hall.2.1; exact hall.2.2]
    let vB : Fin 3 → ↥rest := fun k => ⟨(v k).val, hv_in k⟩
    have hmap_vB : (⟨(toBag3 vB).val.map fun x =>
        ⟨x.val, hsub x.prop⟩, by simp [(toBag3 vB).prop]⟩ :
        Bag3 R) = M' := by
      rw [← hv]; apply Subtype.ext
      simp [toBag3, vB, bag]
    have hmap_u : (⟨(toBag3 u).val.map fun x =>
        ⟨x.val, hsub x.prop⟩, by simp [(toBag3 u).prop]⟩ :
        Bag3 R) = lift u := by
      apply Subtype.ext; simp [lift, toBag3, bag]
    have hne_bag : toBag3 vB ≠ toBag3 u := fun h => hneM' (by
      rw [← hmap_vB, ← hmap_u, h])
    have hpair : ({toBag3 vB, toBag3 u} : Finset (Bag3 rest)) ⊆
        Finset.univ.filter fun M : Bag3 rest =>
          cl ⟨M.val.map fun x => ⟨x.val, hsub x.prop⟩, by simp [M.prop]⟩ = cl (lift u) := by
      intro M hM
      rcases Finset.mem_insert.mp hM with rfl | hM'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmap_vB, hclM']⟩
      · rw [Finset.mem_singleton.mp hM']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [hmap_u]⟩
    have hcard := (Finset.card_pair hne_bag).symm.trans_le (Finset.card_le_card hpair)
    omega
  have hex_u : ∀ ω : G × G × G, ω ∈ W → ∃ u ∈ T_out, emb u = ω := fun ω hω =>
    Finset.mem_image.mp hω
  let z (ω : G × G × G) : G × G × G :=
    if h : ω ∈ W then
      let u := (hex_u ω h).choose
      let v := (hex_mate u (hex_u ω h).choose_spec.1).choose
      ((v 0).val, (v 1).val, (v 2).val)
    else (0, 0, 0)
  refine ⟨W, z, hW_card, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω hω
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hω
    exact ⟨(u 0).prop, (u 1).prop, (u 2).prop⟩
  · intro ω hω
    let u := (hex_u ω hω).choose
    have hu : u ∈ T_out := (hex_u ω hω).choose_spec.1
    simp only [z, hω, ↓reduceDIte]
    exact ⟨((hex_mate u hu).choose 0).prop, ((hex_mate u hu).choose 1).prop,
      ((hex_mate u hu).choose 2).prop⟩
  · intro ω hω
    let u := (hex_u ω hω).choose
    have hu : u ∈ T_out := (hex_u ω hω).choose_spec.1
    simp only [z, hω, ↓reduceDIte]
    exact (hex_mate u hu).choose_spec.2
  · intro ω hω
    have hu_eq : emb (hex_u ω hω).choose = ω := (hex_u ω hω).choose_spec.2
    have hmate := (hex_mate _ (hex_u ω hω).choose_spec.1).choose_spec.1
    have hd := hdiam _ _ hmate.symm
    rw [bag3Sum_toBag3, bag3Sum_toBag3, Fin.sum_univ_three, Fin.sum_univ_three] at hd
    simp only [z, hω, ↓reduceDIte]
    have hω1 : ω.1 = ((hex_u ω hω).choose 0).val := (congrArg Prod.fst hu_eq).symm
    have hω2 : ω.2.1 = ((hex_u ω hω).choose 1).val := (congrArg (fun p => p.2.1) hu_eq).symm
    have hω3 : ω.2.2 = ((hex_u ω hω).choose 2).val := (congrArg (fun p => p.2.2) hu_eq).symm
    simpa only [hω1, hω2, hω3, add_assoc] using hd
  · intro t
    rcases (W.filter fun ω => z ω = t).eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
    · simp [he]
    obtain ⟨hω₀W, hz₀⟩ := Finset.mem_filter.mp hω₀
    have hsub_ms : (W.filter fun ω => z ω = t) ⊆
        W.filter fun ω =>
          ({ω.1, ω.2.1, ω.2.2} : Multiset G) = {ω₀.1, ω₀.2.1, ω₀.2.2} := by
      intro ω hω
      obtain ⟨hωW, hzω⟩ := Finset.mem_filter.mp hω
      refine Finset.mem_filter.mpr ⟨hωW, ?_⟩
      let u := (hex_u ω hωW).choose
      let u₀ := (hex_u ω₀ hω₀W).choose
      let v := (hex_mate u (hex_u ω hωW).choose_spec.1).choose
      let v₀ := (hex_mate u₀ (hex_u ω₀ hω₀W).choose_spec.1).choose
      have hv_eq : v = v₀ := funext fun i => by
        have hzeq : ((v 0).val, (v 1).val, (v 2).val) =
            ((v₀ 0).val, (v₀ 1).val, (v₀ 2).val) := by
          have hleft : z ω = ((v 0).val, (v 1).val, (v 2).val) := by
            dsimp only [z]; simp only [hωW, ↓reduceDIte]; rfl
          have hz_eq : z ω₀ = ((v₀ 0).val, (v₀ 1).val, (v₀ 2).val) := by
            dsimp only [z]; simp only [hω₀W, ↓reduceDIte]; rfl
          rw [← hleft, ← hz_eq, hzω, hz₀]
        fin_cases i
        · exact Subtype.ext (congrArg Prod.fst hzeq)
        · exact Subtype.ext (congrArg (fun p => p.2.1) hzeq)
        · exact Subtype.ext (congrArg (fun p => p.2.2) hzeq)
      have hcl_eq : cl (lift u) = cl (lift u₀) := by
        have hleft := (hex_mate u (hex_u ω hωW).choose_spec.1).choose_spec.1
        have hcard := (hex_mate u₀ (hex_u ω₀ hω₀W).choose_spec.1).choose_spec.1
        exact hleft.symm.trans ((congrArg (fun w => cl (toBag3 w)) hv_eq).trans hcard)
      have hlt2 : (Finset.univ.filter fun M : Bag3 rest =>
          cl ⟨M.val.map fun x => ⟨x.val, hsub x.prop⟩, by simp [M.prop]⟩ =
            cl (lift u₀)).card < 2 :=
        (Finset.mem_filter.mp (hex_u ω₀ hω₀W).choose_spec.1).2
      have hbag_eq : toBag3 u = toBag3 u₀ := by
        by_contra hne
        have hmap : ∀ w : Fin 3 → ↥rest,
            (⟨(toBag3 w).val.map fun x => ⟨x.val, hsub x.prop⟩, by simp [(toBag3 w).prop]⟩ :
              Bag3 R) = lift w := fun w => by
          apply Subtype.ext; simp [lift, toBag3, bag]
        have hpair : ({toBag3 u, toBag3 u₀} : Finset (Bag3 rest)) ⊆
            Finset.univ.filter fun M : Bag3 rest =>
              cl ⟨M.val.map fun x => ⟨x.val, hsub x.prop⟩, by simp [M.prop]⟩ =
                cl (lift u₀) := by
          intro M hM
          rcases Finset.mem_insert.mp hM with rfl | hM'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmap u, hcl_eq]⟩
          · rw [Finset.mem_singleton.mp hM']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmap u₀]⟩
        have hcard := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hpair)
        omega
      have hms_u : ((toBag3 u).val.map Subtype.val) = ((toBag3 u₀).val.map Subtype.val) :=
        congrArg (fun M : Bag3 rest => M.val.map Subtype.val) hbag_eq
      have hms_eval : ∀ (w : Fin 3 → ↥rest),
          ((toBag3 w).val.map Subtype.val) = ({(w 0).val, (w 1).val, (w 2).val} : Multiset G) :=
            fun w => by
        simp [toBag3, bag, List.ofFn_succ, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two,
          Multiset.insert_eq_cons]
        rfl
      rw [hms_eval u, hms_eval u₀] at hms_u
      have hu1 := (hex_u ω hωW).choose_spec.2
      have hu0 := (hex_u ω₀ hω₀W).choose_spec.2
      have hleft : ω.1 = (u 0).val := (congrArg Prod.fst hu1).symm
      have hω_eq' : ω.2.1 = (u 1).val := (congrArg (fun p => p.2.1) hu1).symm
      have hω_eq : ω.2.2 = (u 2).val := (congrArg (fun p => p.2.2) hu1).symm
      have hω₀_eq : ω₀.1 = (u₀ 0).val := (congrArg Prod.fst hu0).symm
      have hω₀_eq' : ω₀.2.1 = (u₀ 1).val := (congrArg (fun p => p.2.1) hu0).symm
      have hω₀_eq'' : ω₀.2.2 = (u₀ 2).val := (congrArg (fun p => p.2.2) hu0).symm
      rw [hleft, hω_eq', hω_eq, hω₀_eq, hω₀_eq', hω₀_eq'']; exact hms_u
    exact (Finset.card_le_card hsub_ms).trans
      (card_triple_same_multiset_le_six W ω₀.1 ω₀.2.1 ω₀.2.2)

/-- One round of covers at least `captureRate * |rest|` elements of `rest` via either
`three_ary_split_cover` (when `|T_out| < 10^(-25) |rest|^3`) or
`cover_of_occupied_coordinates`. -/
private lemma shrink_large_remainder (α_out : ℝ) (hα_pos : 0 < α_out) (hα_ub :
    α_out ≤ 1 / 100) :
    ∃ (α_in C_rad S₀ : ℝ), 0 < α_in ∧ α_in ≤ α_out / 2 ∧ 1 ≤ C_rad ∧
      2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R R_S rest letters F₀ F_S marks : Finset G}
        {r₀ r_S radius M_mark M_rad : ℕ} {θ s : ℝ},
        S₀ ≤ s →
        R_S.Nonempty → rest.Nonempty → R_S ⊆ R → rest ⊆ R_S → (0 : G) ∈ letters →
        F₀ ⊆ F_S → F_S ⊆ marks → 1 ≤ r₀ → r₀ ≤ r_S → r_S ≤ radius →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
        (R.card : ℝ) ≤ 2 * s ^ (2 : ℝ) →
        s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R_S.card : ℝ) →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
        (0.001 : ℝ) * (R_S.card : ℝ) ≤ (rest.card : ℝ) →
        (letters.card : ℝ) ≤ s ^ (1 + α_in) →
        (marks.card : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 10 : ℝ) * (M_mark : ℝ) →
        (0.9 : ℝ) * s * Real.exp (-19.2 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (M_mark : ℝ) →
        Real.exp ((Real.log s) ^ 2 / 10) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        (∀ x ∈ R \ R_S, ∀ y ∈ R \ R_S, x - y ∈ ballOn F_S (2 * r_S) → x = y) →
        (∀ x ∈ R \ R_S, x ∈ letters + letters + ballOn F_S r_S) →
        (∀ x ∈ R_S \ rest, x ∈ letters + letters + ballOn marks radius) →
        ∀ (cl : Bag3 R → Bag3 R),
          (∀ M : Bag3 R, 2 ≤ (Finset.univ.filter fun M' : Bag3 R => cl M' = cl M).card) →
          (∀ M₁ M₂ : Bag3 R, cl M₁ = cl M₂ →
            bag3Sum M₁ - bag3Sum M₂ ∈ ballOn marks radius) →
          ∃ (V_next F_next : Finset G) (r_next : ℕ) (captured : Finset G),
            letters ⊆ V_next ∧ (V_next.card : ℝ) ≤ s ^ (1 + α_out) ∧
            marks ⊆ F_next ∧ radius ≤ r_next ∧
            ((F_next \ marks).card : ℝ) ≤ s ^ (0.98 : ℝ) ∧
            (r_next : ℝ) ≤ s ^ C_rad * (radius : ℝ) ∧
            captured ⊆ rest ∧
            captureRate * (rest.card : ℝ) ≤ (captured.card : ℝ) ∧
            ∀ x ∈ captured, x ∈ V_next + V_next + ballOn F_next r_next := by
  obtain ⟨α_A, C_A, S_A, hαA_pos, hαA_half, hCA, hSA_2, hoccupied⟩ :=
    cover_of_occupied_coordinates ((10 : ℝ) ^ (-25 : ℤ)) ((10 : ℝ) ^ (-4 : ℤ)) α_out
      (by positivity) (by positivity) hα_pos hα_ub
  obtain ⟨S_3, hS3_1, h3ary⟩ :=
    three_ary_split_cover (γ₀ := α_out / 4) (by positivity) (by linarith)
  let θ_3 : ℝ := (1 / 2 : ℝ) * (10 ^ (-25 : ℤ) : ℝ) / (3 : ℝ) ^ (2 * l3Horizon)
  have hθ3_pos : 0 < θ_3 := by dsimp only [θ_3]; positivity
  let L_thr : ℝ := max (max ((10 : ℝ) ^ (25 : ℕ)) ((20000 / α_out) ^ 3))
    (max (Real.log (1 / θ_3 + 10) ^ 2 + 100) (max (Real.log 3 / (α_out / 2) + 10) 10000))
  let S₀ : ℝ := max (max S_A (S_3 + 1)) (Real.exp L_thr)
  refine ⟨α_A, C_A, S₀, hαA_pos, by linarith only [hαA_half, hα_pos],
    by linarith only [hCA],
    hSA_2.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro G _ _ R R_S rest letters F₀ F_S marks r₀ r_S radius M_mark M_rad θ s
    hs hRSne hRbad_ne hRSR hRbadS h0V hF0S hFScur hr0 hr0S hrScur hPack hR_ub
    hRS_ge hRS_le hRbad_rel hV_le hFcur_le hFcur_bud hMmark hMrad hθ hRS_sep
    hRS_cov hRbad_cov cl hcl2 hdiam
  classical
  have hs_A : S_A ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have hs_3 : S_3 ≤ s := by
    have hS_le : S_3 + 1 ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
    linarith
  have hs_exp : Real.exp L_thr ≤ s := (le_max_right _ _).trans hs
  have hlogs : L_thr ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs_exp; rwa [Real.log_exp] at this
  have hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hlogs
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs_exp
  have hs1 : 1 < s := by
    have := Real.exp_lt_exp.mpr hlogs_pos; rwa [Real.exp_zero, Real.exp_log hs0] at this
  let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  have hs0_ge : (10 ^ 15 : ℝ) ≤ s0 := by
    have hpow_le : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s0 :=
      Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 ^ 15 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le, hpow_eq]
  let lift (u : Fin 3 → ↥rest) : Bag3 R :=
      toBag3 (fun i => ⟨(u i).val, hRSR (hRbadS (u i).prop)⟩)
  let T_out : Finset (Fin 3 → ↥rest) :=
    Finset.univ.filter fun u =>
      (Finset.univ.filter fun M : Bag3 rest =>
        cl ⟨M.val.map fun x => ⟨x.val, hRSR (hRbadS x.prop)⟩, by simp [M.prop]⟩ =
          cl (lift u)).card < 2
  by_cases hout : (T_out.card : ℝ) < (10 : ℝ) ^ (-25 : ℤ) * (rest.card : ℝ) ^ 3
  · -- `|T_out| < 10^(-25) |rest|^3` → apply `three_ary_split_cover`.
    obtain ⟨T, E_3, hTeq, hE3_loss, hTerr, hE3_spec⟩ :=
      s3_equivariant_bijection_of_clusters (hRbadS.trans hRSR) (zero_mem_ballOn marks radius) cl
        hdiam
    have hRbad_ge_s : s ^ (1.9 : ℝ) ≤ (rest.card : ℝ) := by
      have hs0_le : 1002 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
        mul_s0_le_tiny_logs hlogs25 (by norm_num)
      have hconst_le : (1000 : ℝ) ≤ s ^ (0.05 : ℝ) :=
        (by norm_num at hlogs25; linarith only [hlogs25] : (1000 : ℝ) ≤ Real.log s).trans
          (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
      have hs_le' : s ^ (1.9 : ℝ) ≤ (0.001 : ℝ) * (s ^ (2 : ℝ) *
        Real.exp (-1002 * s0)) := by
        have hs_le'' : 1000 * s ^ (1.9 : ℝ) ≤ s ^ (1.95 : ℝ) := by
          calc 1000 * s ^ (1.9 : ℝ) ≤ s ^ (0.05 : ℝ) * s ^ (1.9 : ℝ) :=
                mul_le_mul_of_nonneg_right hconst_le (by positivity)
            _ = s ^ (1.95 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        have hs_le : s ^ (1.95 : ℝ) ≤ s ^ (2 : ℝ) * Real.exp (-1002 * s0) := by
          rw [Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hs0, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by norm_num at hs0_le hlogs25; linarith only [hs0_le, hlogs25])
        linarith only [hs_le'', hs_le]
      exact hs_le'.trans ((mul_le_mul_of_nonneg_left hRS_ge (by norm_num)).trans hRbad_rel)
    have hE3_mass : ((Finset.univ \ E_3).card : ℝ) ≤
        10 ^ (-24 : ℤ) * (rest.card : ℝ) ^ 3 := by
      have hlossR : ((Finset.univ \ E_3).card : ℝ) ≤
          (T_out.card : ℝ) + 9 * (rest.card : ℝ) ^ 2 := by
        exact_mod_cast hE3_loss
      have h9_le : (9 : ℝ) ≤ 9 * (10 : ℝ) ^ (-25 : ℤ) * (rest.card : ℝ) := by
        have hbig : (10 : ℝ) ^ (25 : ℕ) ≤ s ^ (1.9 : ℝ) :=
          hlogs25.trans (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
        have hpow_le : (10 : ℝ) ^ (25 : ℕ) ≤ (rest.card : ℝ) := hbig.trans hRbad_ge_s
        have hm :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤
            9 * (10 : ℝ) ^ (-25 : ℤ))
        have hlhs : 9 * (10 : ℝ) ^ (-25 : ℤ) * (10 : ℝ) ^ (25 : ℕ) = 9 := by norm_num
        linarith only [hm, hlhs]
      have h9sq : 9 * (rest.card : ℝ) ^ 2 ≤
          9 * (10 : ℝ) ^ (-25 : ℤ) * (rest.card : ℝ) ^ 3 := by
        have hm := mul_le_mul_of_nonneg_right h9_le (sq_nonneg (rest.card : ℝ))
        linarith only [hm,
          show 9 * (10 : ℝ) ^ (-25 : ℤ) * (rest.card : ℝ) * (rest.card : ℝ) ^ 2 =
          9 * (10 : ℝ) ^ (-25 : ℤ) * (rest.card : ℝ) ^ 3 by ring]
      have hsum_c : (10 : ℝ) ^ (-25 : ℤ) + 9 * (10 : ℝ) ^ (-25 : ℤ) =
          (10 : ℝ) ^ (-24 : ℤ) := by norm_num
      have hmul_c : ((10 : ℝ) ^ (-25 : ℤ) + 9 * (10 : ℝ) ^ (-25 : ℤ)) *
          (rest.card : ℝ) ^ 3 =
          (10 : ℝ) ^ (-24 : ℤ) * (rest.card : ℝ) ^ 3 := by rw [hsum_c]
      linarith only [hlossR, hout, h9sq, hmul_c]
    have hM_big : s ^ (1 - (α_out / 4) / 200) ≤ (M_mark : ℝ) := by
      have hα_cub : (20000 / α_out) ^ 3 ≤ Real.log s :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hlogs
      have hα_le : 20000 / α_out ≤ (Real.log s) ^ ((1 : ℝ) / 3) := by
        have hα_le' : ((20000 / α_out) ^ 3) ^ ((1 : ℝ) / 3) ≤ (Real.log s) ^ ((1 :
          ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hα_cub (by norm_num)
        have hα_eq : ((20000 / α_out) ^ 3) ^ ((1 : ℝ) / 3) = 20000 / α_out := by
          rw [← Real.rpow_natCast (20000 / α_out) 3, ← Real.rpow_mul (by positivity)]; norm_num
        linarith only [hα_le', hα_eq]
      have hlogs_le : (Real.log s) ^ ((1 : ℝ) / 3) ≤ (Real.log s) ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num at hlogs25; linarith) (by norm_num)
      have hprod : (20000 / α_out) * s0 ≤ Real.log s := by
        calc (20000 / α_out) * s0 ≤ (Real.log s) ^ ((2 : ℝ) / 5) * s0 :=
              mul_le_mul_of_nonneg_right (hα_le.trans hlogs_le) (by positivity)
          _ = Real.log s := by dsimp only [s0]; rw [← Real.rpow_add hlogs_pos]; norm_num
      have h25s0 : 25 * s0 ≤ (α_out / 800) * Real.log s := by
        have hm := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ α_out / 800)
        have hlhs : (α_out / 800) * ((20000 / α_out) * s0) = 25 * s0 := by
          rw [← mul_assoc, div_mul_div_comm, mul_comm α_out 20000,
            mul_div_mul_right _ _ hα_pos.ne']; norm_num
        linarith only [hm, hlhs]
      have hexps0_le : Real.exp (-25 * s0) ≤ 0.9 * Real.exp (-19.2 * s0) := by
        have hconst_le' : (2 : ℝ) ≤ Real.exp (5.8 * s0) := by
          have := Real.add_one_le_exp (5.8 * s0); linarith only [this, hs0_ge]
        have hexps0_le' : 2 * Real.exp (-25 * s0) ≤ Real.exp (-19.2 * s0) := by
          calc 2 * Real.exp (-25 * s0) ≤ Real.exp (5.8 * s0) * Real.exp (-25 * s0) :=
                mul_le_mul_of_nonneg_right hconst_le' (Real.exp_pos _).le
            _ = Real.exp (-19.2 * s0) := by rw [← Real.exp_add]; congr 1; ring
        linarith only [hexps0_le', Real.exp_pos (-19.2 * s0)]
      have hstep : s ^ (1 - (α_out / 4) / 200) ≤ s * Real.exp (-25 * s0) := by
        calc s ^ (1 - (α_out / 4) / 200) = Real.exp (Real.log s * (1 - (α_out / 4) / 200)) :=
              Real.rpow_def_of_pos hs0 _
          _ ≤ Real.exp (Real.log s + (-25 * s0)) := Real.exp_le_exp.mpr (by linarith only [h25s0])
          _ = s * Real.exp (-25 * s0) := by rw [Real.exp_add, Real.exp_log hs0]
      have hmul := mul_le_mul_of_nonneg_left hexps0_le hs0.le
      calc s ^ (1 - (α_out / 4) / 200) ≤ s * Real.exp (-25 * s0) := hstep
        _ ≤ s * (0.9 * Real.exp (-19.2 * s0)) := hmul
        _ = 0.9 * s * Real.exp (-19.2 * s0) := by ring
        _ ≤ (M_mark : ℝ) := hMmark
    have hr_big : s ^ (105 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) := by
      have hs_le' : s ^ (105 : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 10) := by
        rw [Real.rpow_def_of_pos hs0]
        exact Real.exp_le_exp.mpr (by norm_num at hlogs25; nlinarith only [hlogs25])
      exact (mul_le_mul_of_nonneg_right hs_le' (Nat.cast_nonneg _)).trans hMrad
    have hθ_small : θ ≤ θ_3 := by
      have hsq : Real.log (1 / θ_3 + 10) ^ 2 + 100 ≤ Real.log s :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hlogs
      have hnn : 0 ≤ Real.log (1 / θ_3 + 10) := Real.log_nonneg (by
        have : 0 ≤ 1 / θ_3 := by positivity
        linarith)
      have hsqrt : Real.log (1 / θ_3 + 10) ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt hnn hlogs_pos.le).mpr (by linarith only [hsq])
      have hhalf : (Real.log s) ^ ((1 : ℝ) / 2) ≤ s0 :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num at hlogs25; linarith) (by norm_num)
      have hexp1 : 1 / θ_3 ≤ Real.exp (2 * s0) := by
        have hlogθ_le : Real.log (1 / θ_3 + 10) ≤ 2 * s0 := by
          linarith only [hsqrt, hhalf, hs0_ge]
        have hexp := Real.exp_le_exp.mpr hlogθ_le
        rw [Real.exp_log (by positivity)] at hexp; linarith only [hexp]
      have hinv : Real.exp (-2 * s0) ≤ θ_3 := by
        rw [show (-2 : ℝ) * s0 = -(2 * s0) by ring, Real.exp_neg]
        have := (inv_le_inv₀ (Real.exp_pos (2 * s0)) (by positivity : 0 < 1 / θ_3)).mpr hexp1
        simpa [one_div] using this
      exact hθ.trans hinv
    have hRS_sq : (R_S.card : ℝ) ≤ s ^ 2 := by
      rw [← Real.rpow_two s]; exact hRS_le
    obtain ⟨U₁, U₂, hU₁, hU₂, hUcov⟩ :=
        h3ary hs_3 hRbad_ne hRbadS (hF0S.trans hFScur) hr0
      (hr0S.trans hrScur)
      ((by exact_mod_cast Finset.card_le_card hRbadS : (rest.card : ℝ) ≤
        (R_S.card : ℝ)).trans hRS_sq)
      ((mul_le_mul_of_nonneg_right (by norm_num : (10 ^ (-4 : ℤ) : ℝ) ≤
        0.001) (Nat.cast_nonneg _)).trans
        hRbad_rel)
      hPack hFcur_bud hM_big hr_big hθ_small T hTeq hTerr E_3
      (fun u hu i j hij heq => hij ((hE3_spec u hu).1 heq))
      (fun u hu => image_ne_of_inj_of_toBag3_ne (hE3_spec u hu).1 (hE3_spec u hu).2)
      hE3_mass
    let V_next : Finset G := letters ∪ (U₁ ∪ U₂)
    have hVnext_le : (V_next.card : ℝ) ≤ s ^ (1 + α_out) := by
      have h3_le : (3 : ℝ) ≤ s ^ (α_out / 2) := by
        have hlogα_le : Real.log 3 / (α_out / 2) + 10 ≤ Real.log s :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogs
        have hlog_le : Real.log 3 ≤ Real.log s * (α_out / 2) :=
          (div_le_iff₀ (by positivity : 0 < α_out / 2)).mp
            (by linarith only [hlogα_le] : Real.log 3 / (α_out / 2) ≤ Real.log s)
        calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (Real.log s * (α_out / 2)) := Real.exp_le_exp.mpr hlog_le
          _ = s ^ (α_out / 2) := (Real.rpow_def_of_pos hs0 _).symm
      have hu : (V_next.card : ℝ) ≤
          (letters.card : ℝ) + (U₁.card : ℝ) + (U₂.card : ℝ) := by
        have hcard := Finset.card_union_le letters (U₁ ∪ U₂)
        have hcard' := Finset.card_union_le U₁ U₂
        have hnat : V_next.card ≤ letters.card + U₁.card + U₂.card := by
            dsimp only [V_next]; omega
        exact_mod_cast hnat
      have hV' : (letters.card : ℝ) ≤ s ^ (1 + α_out / 2) :=
        hV_le.trans
          (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hαA_half, hα_pos]))
      have hU₁' : (U₁.card : ℝ) ≤ s ^ (1 + α_out / 2) :=
        hU₁.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hα_pos]))
      have hU₂' : (U₂.card : ℝ) ≤ s ^ (1 + α_out / 2) :=
        hU₂.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hα_pos]))
      calc (V_next.card : ℝ) ≤ 3 * s ^ (1 + α_out / 2) := by
            linarith only [hu, hV', hU₁', hU₂']
        _ ≤ s ^ (α_out / 2) * s ^ (1 + α_out / 2) :=
            mul_le_mul_of_nonneg_right h3_le (by positivity)
        _ = s ^ (1 + α_out) := by rw [← Real.rpow_add hs0]; congr 1; ring
    refine ⟨V_next, marks, radius, rest ∩ (U₁ + U₂ + ballOn marks radius),
      Finset.subset_union_left, hVnext_le, Subset.rfl, le_rfl,
      by rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]; positivity,
      le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_rpow hs1.le (by linarith only [hCA])),
      Finset.inter_subset_left,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hUcov, ?_⟩
    intro x hx
    obtain ⟨u12, hu12, e, he, hsum⟩ := Finset.mem_add.mp (Finset.mem_inter.mp hx).2
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp hu12
    rw [← hsum]
    exact Finset.add_mem_add
      (Finset.add_mem_add (Finset.mem_union_right _ (Finset.mem_union_left _ hu1))
        (Finset.mem_union_right _ (Finset.mem_union_right _ hu2))) he
  · -- `10^(-25) |rest|^3 ≤ |T_out|` → apply `cover_of_occupied_coordinates`.
    push Not at hout
    obtain ⟨W, z, hWcard, hWsub, hzR, hz_out, hzsum, hz6⟩ :=
      partners_of_exiting_triples (hRbadS.trans hRSR) cl hcl2 hdiam
    have hMmark_exp20 : s * Real.exp (-20 * s0) ≤ (M_mark : ℝ) := by
      have hconst_le' : (2 : ℝ) ≤ Real.exp (0.8 * s0) := by
        have := Real.add_one_le_exp (0.8 * s0); linarith only [this, hs0_ge]
      have hs_le' : 2 * (s * Real.exp (-20 * s0)) ≤ s * Real.exp (-19.2 * s0) := by
        calc 2 * (s * Real.exp (-20 * s0)) ≤ Real.exp (0.8 * s0) * (s * Real.exp (-20 * s0)) :=
              mul_le_mul_of_nonneg_right hconst_le' (by positivity)
          _ = s * (Real.exp (0.8 * s0) * Real.exp (-20 * s0)) := by ring
          _ = s * Real.exp (-19.2 * s0) := by rw [← Real.exp_add]; congr 2; ring
      have hM_eq : (0.9 : ℝ) * s * Real.exp (-19.2 * s0) = 0.9 * (s * Real.exp (-19.2 * s0)) := by
        ring
      linarith only [hs_le', hMmark, hM_eq, show (0 : ℝ) ≤ s * Real.exp (-19.2 *
        s0) by positivity]
    obtain ⟨V_next, F_A, r_A, captured, hVsub, hVnext, hFA, hrA, hFAdiff, hrA_ub,
      hRcov_sub, hRcov_ge, hRcov⟩ :=
      hoccupied hs_A hRSne hRbad_ne hRSR hRbadS h0V hF0S hFScur hr0 hr0S hrScur hPack
        hR_ub hRS_ge hRS_le
        ((mul_le_mul_of_nonneg_right (by norm_num : (10 ^ (-4 : ℤ) : ℝ) ≤
          0.001) (Nat.cast_nonneg _)).trans
          hRbad_rel)
        hV_le hFcur_le (by linarith only [hFcur_bud, Nat.cast_nonneg (α := ℝ) M_mark])
        hMmark_exp20 hMrad hθ hRS_sep hRS_cov hRbad_cov z hWsub (by rw [hWcard]; exact hout)
        hzR hz_out hzsum hz6
    exact ⟨V_next, F_A, r_A, captured, hVsub, hVnext, hFA, hrA, hFAdiff, hrA_ub, hRcov_sub,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans hRcov_ge, hRcov⟩

/-- `k`-round reverse induction for shrinks the uncovered set `rest ⊆ R_S` to at most `max
(0.001 * |R_S|) ((1 - captureRate)^k * |R_S|)`. -/
private lemma iterate_large_remainder (k : ℕ) :
    ∀ (α_out : ℝ), 0 < α_out → α_out ≤ 1 / 100 →
      ∃ (α_in C_rad S₀ : ℝ), 0 < α_in ∧ α_in ≤ α_out ∧ 1 ≤ C_rad ∧
        2 ≤ S₀ ∧
        ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
          {R R_S letters F₀ F_S marks : Finset G}
          {r₀ r_S radius M_mark M_rad : ℕ} {θ s : ℝ},
          S₀ ≤ s →
          R_S.Nonempty → R_S ⊆ R → (0 : G) ∈ letters →
          F₀ ⊆ F_S → F_S ⊆ marks → 1 ≤ r₀ → r₀ ≤ r_S → r_S ≤ radius →
          PackingHalted R_S F₀ r₀ M_mark M_rad θ →
          (R.card : ℝ) ≤ 2 * s ^ (2 : ℝ) →
          s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R_S.card : ℝ) →
          (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
          (letters.card : ℝ) ≤ s ^ (1 + α_in) →
          (marks.card : ℝ) + (k : ℝ) * s ^ (0.98 : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) →
          ((marks \ F₀).card : ℝ) + (k : ℝ) * s ^ (0.98 : ℝ) ≤
            (1 / 10 : ℝ) * (M_mark : ℝ) →
          (0.9 : ℝ) * s * Real.exp (-19.2 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (M_mark : ℝ) →
          Real.exp ((Real.log s) ^ 2 / 10) * (s ^ C_rad * (radius : ℝ)) ≤
            ((M_rad * r₀ : ℕ) : ℝ) →
          θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
          (∀ x ∈ R \ R_S, ∀ y ∈ R \ R_S, x - y ∈ ballOn F_S (2 * r_S) → x = y) →
          (∀ x ∈ R \ R_S, x ∈ letters + letters + ballOn F_S r_S) →
          ∀ (cl : Bag3 R → Bag3 R),
            (∀ M : Bag3 R, 2 ≤ (Finset.univ.filter fun M' : Bag3 R => cl M' = cl M).card) →
            (∀ M₁ M₂ : Bag3 R, cl M₁ = cl M₂ →
              bag3Sum M₁ - bag3Sum M₂ ∈ ballOn marks radius) →
            ∃ (V_fin F_fin : Finset G) (r_fin : ℕ) (rest : Finset G),
              letters ⊆ V_fin ∧ (V_fin.card : ℝ) ≤ s ^ (1 + α_out) ∧
              marks ⊆ F_fin ∧ radius ≤ r_fin ∧
              ((F_fin \ marks).card : ℝ) ≤ (k : ℝ) * s ^ (0.98 : ℝ) ∧
              (r_fin : ℝ) ≤ s ^ C_rad * (radius : ℝ) ∧
              rest ⊆ R_S ∧
              (∀ x ∈ R_S \ rest, x ∈ V_fin + V_fin + ballOn F_fin r_fin) ∧
              ((rest.card : ℝ) ≤ (0.001 : ℝ) * (R_S.card : ℝ) ∨
                (rest.card : ℝ) ≤ (1 - captureRate) ^ k * (R_S.card : ℝ)) := by
  induction k with
  | zero =>
    intro α_out hα_pos _
    refine ⟨α_out, 1, 2, hα_pos, le_rfl, le_rfl, le_rfl, ?_⟩
    intro G _ _ R R_S letters F₀ F_S marks r₀ r_S radius M_mark M_rad θ s hs _ _ _ _ _ _ _ _
      _ _ _ _ hV _ _ _ _ _ _ _ cl _ _
    have hs1 : 1 ≤ s := by linarith
    refine ⟨letters, marks, radius, R_S, Subset.rfl, hV, Subset.rfl, le_rfl, by simp, ?_,
      Subset.rfl, by simp, Or.inr (by simp)⟩
    rw [Real.rpow_one]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) hs1
  | succ k ih =>
    intro α_out hα_pos hα_ub
    obtain ⟨α_mid, C_one, S_one, hαm_pos, hαm_half, hCone, hSone_2, hone⟩ :=
      shrink_large_remainder α_out hα_pos hα_ub
    obtain ⟨α_in, C_prev, S_prev, hαin_pos, hαin_le, hCprev, hSprev_2, hprev⟩ :=
      ih α_mid hαm_pos (by linarith only [hαm_half, hα_ub])
    refine ⟨α_in, C_prev + C_one, max S_prev S_one, hαin_pos,
      by linarith only [hαin_le, hαm_half, hα_pos],
      by linarith only [hCprev, hCone], hSprev_2.trans (le_max_left _ _), ?_⟩
    intro G _ _ R R_S letters F₀ F_S marks r₀ r_S radius M_mark M_rad θ s hs
      hRSne hRSR h0V hF0S hFScur hr0 hr0S hrScur hPack hR_ub hRS_ge hRS_le hV_le
      hFcur_le hFcur_bud hMmark hMrad hθ hRS_sep hRS_cov cl hcl2 hdiam
    classical
    have hs1 : 1 < s := lt_of_lt_of_le (by norm_num) (hSprev_2.trans ((le_max_left _ _).trans hs))
    have hs0 : 0 < s := by linarith
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hMrad_prev : Real.exp ((Real.log s) ^ 2 / 10) * (s ^ C_prev * (radius : ℝ)) ≤
        ((M_rad * r₀ : ℕ) : ℝ) := by
      have hs_le : s ^ C_prev ≤ s ^ (C_prev + C_one) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hCone])
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_le (Nat.cast_nonneg _))
        (Real.exp_pos _).le).trans hMrad
    obtain ⟨V_m, F_m, r_m, R_m, hVm_sub, hVm_le, hFm_sub, hrm_ge, hFm_diff, hrm_ub,
      hRm_sub, hRm_cov, hRm_sz⟩ :=
      hprev ((le_max_left _ _).trans hs) hRSne hRSR h0V hF0S hFScur hr0 hr0S hrScur hPack
        hR_ub hRS_ge hRS_le hV_le
        (by rw [hk_cast] at hFcur_le; linarith only [hFcur_le,
          Real.rpow_pos_of_pos hs0 (0.98 : ℝ)])
        (by rw [hk_cast] at hFcur_bud; linarith only [hFcur_bud,
          Real.rpow_pos_of_pos hs0 (0.98 : ℝ)])
        hMmark hMrad_prev hθ hRS_sep hRS_cov cl hcl2 hdiam
    by_cases hdone : (R_m.card : ℝ) ≤ (0.001 : ℝ) * (R_S.card : ℝ)
    · refine ⟨V_m, F_m, r_m, R_m, hVm_sub,
        hVm_le.trans
          (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hαm_half, hα_pos])),
        hFm_sub, hrm_ge,
        hFm_diff.trans (by rw [hk_cast]; linarith only [Real.rpow_pos_of_pos hs0 (0.98 : ℝ)]),
        hrm_ub.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hCone])) (Nat.cast_nonneg _)),
        hRm_sub, hRm_cov, Or.inl hdone⟩
    · push Not at hdone
      have hRm_ne : R_m.Nonempty := Finset.card_pos.mp (by
        have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
        have : (0 : ℝ) < (R_m.card : ℝ) := lt_trans (by positivity) hdone
        exact_mod_cast this)
      have hFm_card : (F_m.card : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) := by
        have hcardF_eq : (F_m.card : ℝ) = (marks.card : ℝ) + ((F_m \ marks).card : ℝ) := by
          exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hFm_sub] : F_m.card = marks.card + (F_m \ marks).card)
        rw [hk_cast] at hFcur_le
        linarith only [hcardF_eq, hFm_diff, hFcur_le, Real.rpow_pos_of_pos hs0 (0.98 : ℝ)]
      have hFm_bud : ((F_m \ F₀).card : ℝ) ≤ (1 / 10 : ℝ) * (M_mark : ℝ) := by
        have hsub : F_m \ F₀ ⊆ (marks \ F₀) ∪ (F_m \ marks) := fun x hx => by
          obtain ⟨hm, hzero⟩ := Finset.mem_sdiff.mp hx
          by_cases hc : x ∈ marks
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hzero⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hm, hc⟩)
        have hcardF_le : ((F_m \ F₀).card : ℝ) ≤
            ((marks \ F₀).card : ℝ) + ((F_m \ marks).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [hk_cast] at hFcur_bud
        linarith only [hcardF_le, hFm_diff, hFcur_bud, Real.rpow_pos_of_pos hs0 (0.98 : ℝ)]
      have hMrad_m : Real.exp ((Real.log s) ^ 2 / 10) * (r_m : ℝ) ≤
          ((M_rad * r₀ : ℕ) : ℝ) :=
        (mul_le_mul_of_nonneg_left hrm_ub (Real.exp_pos _).le).trans hMrad_prev
      obtain ⟨newLetters, newMarks, newRadius, captured, hVf_sub, hVf_le, hFf_sub,
        hrf_ge, hFf_diff, hrf_ub,
        hRcov_sub, hRcov_ge, hRcov⟩ :=
        hone ((le_max_right _ _).trans hs) hRSne hRm_ne hRSR hRm_sub (hVm_sub h0V) hF0S
          (hFScur.trans hFm_sub) hr0 hr0S (hrScur.trans hrm_ge) hPack hR_ub hRS_ge hRS_le
          hdone.le hVm_le hFm_card hFm_bud hMmark hMrad_m hθ hRS_sep
          (fun x hx => by
            obtain ⟨vv, hvv, e, he, hsum⟩ := Finset.mem_add.mp (hRS_cov x hx)
            obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Finset.mem_add.mp hvv
            rw [← hsum]
            exact Finset.add_mem_add (Finset.add_mem_add (hVm_sub hv₁) (hVm_sub hv₂)) he)
          hRm_cov cl hcl2
          (fun M₁ M₂ h => ballOn_mono hFm_sub hrm_ge (hdiam M₁ M₂ h))
      let R_next := R_m \ captured
      refine ⟨newLetters, newMarks, newRadius, R_next, hVm_sub.trans hVf_sub, hVf_le,
        hFm_sub.trans hFf_sub,
        hrm_ge.trans hrf_ge, ?_, ?_, Finset.sdiff_subset.trans hRm_sub, ?_, Or.inr ?_⟩
      · have hsub : newMarks \ marks ⊆ (F_m \ marks) ∪ (newMarks \ F_m) := fun x hx => by
          obtain ⟨hf, hc⟩ := Finset.mem_sdiff.mp hx
          by_cases hm : x ∈ F_m
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm, hc⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf, hm⟩)
        have hcard_le : ((newMarks \ marks).card : ℝ) ≤
            ((F_m \ marks).card : ℝ) + ((newMarks \ F_m).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [hk_cast]; linarith only [hcard_le, hFm_diff, hFf_diff]
      · calc (newRadius : ℝ) ≤ s ^ C_one * (r_m : ℝ) := hrf_ub
          _ ≤ s ^ C_one * (s ^ C_prev * (radius : ℝ)) :=
              mul_le_mul_of_nonneg_left hrm_ub (by positivity)
          _ = (s ^ C_prev * s ^ C_one) * (radius : ℝ) := by ring
          _ = s ^ (C_prev + C_one) * (radius : ℝ) := by rw [← Real.rpow_add hs0]
      · intro x hx
        obtain ⟨hxRS, hxnNext⟩ := Finset.mem_sdiff.mp hx
        by_cases hxm : x ∈ R_m
        · have hxCov : x ∈ captured := by
            by_contra hnc; exact hxnNext (Finset.mem_sdiff.mpr ⟨hxm, hnc⟩)
          exact hRcov x hxCov
        · obtain ⟨vv, hvv, e, he, hsum⟩ :=
            Finset.mem_add.mp (hRm_cov x (Finset.mem_sdiff.mpr ⟨hxRS, hxm⟩))
          obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Finset.mem_add.mp hvv
          rw [← hsum]
          exact Finset.add_mem_add (Finset.add_mem_add (hVf_sub hv₁) (hVf_sub hv₂))
            (ballOn_mono hFf_sub hrf_ge he)
      · have hRm_shrink : (R_m.card : ℝ) ≤ (1 - captureRate) ^ k * (R_S.card : ℝ) :=
          hRm_sz.resolve_left (not_le.mpr hdone)
        have hsd : (R_next.card : ℝ) + (captured.card : ℝ) = (R_m.card : ℝ) := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card hRcov_sub
        have hcardR_le : (R_next.card : ℝ) ≤ (1 - captureRate) * (R_m.card : ℝ) := by
            linarith only [hsd, hRcov_ge]
        have hq_nn : 0 ≤ 1 - captureRate := by linarith only [captureRate_le_half]
        calc (R_next.card : ℝ) ≤ (1 - captureRate) * (R_m.card : ℝ) := hcardR_le
          _ ≤ (1 - captureRate) * ((1 - captureRate) ^ k * (R_S.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hRm_shrink hq_nn
          _ = (1 - captureRate) ^ (k + 1) * (R_S.card : ℝ) := by rw [pow_succ']; ring

/-- Covers at least `0.999 * |R_S|` elements of `R_S` inside `V'_raw + V'_raw + B_{r_E}(F_E)`
with `|V'_raw| ≤ s^1.0000001`, `|F_E \ F₀| ≤ (1/8) * M_mark`,
  and polynomial radius growth `r_E
≤ s^C_2A * r_cl`. -/
theorem cover_large_remainder :
    ∃ (C_2A S₀ : ℝ), 1 ≤ C_2A ∧ 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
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
          ∃ (V'_raw F_E X : Finset G) (r_E : ℕ),
            V ⊆ V'_raw ∧ (V'_raw.card : ℝ) ≤ s ^ (1.0000001 : ℝ) ∧
            F_S ⊆ F_E ∧ r_cl ≤ r_E ∧
            (F_E.card : ℝ) ≤ (1 / 4 : ℝ) * s ^ (2 : ℝ) ∧
            ((F_E \ F₀).card : ℝ) ≤ (1 / 8 : ℝ) * (M_mark : ℝ) ∧
            (r_E : ℝ) ≤ s ^ C_2A * (r_cl : ℝ) ∧
            Real.exp ((Real.log s) ^ 2 / 5) * (r_E : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) ∧
            X ⊆ R_S ∧ (0.999 : ℝ) * (R_S.card : ℝ) ≤ (X.card : ℝ) ∧
            ∀ x ∈ X, x ∈ V'_raw + V'_raw + ballOn F_E r_E := by
  obtain ⟨α_in, C_2A, S_k, hαin_pos, _, hC2A, hSk_2, hk_run⟩ :=
    iterate_large_remainder captureLimit ((10 : ℝ) ^ (-7 : ℤ)) (by positivity) (by norm_num)
  let L_thr : ℝ := max (max ((10 : ℝ) ^ (25 : ℕ)) ((100 / α_in) ^ 3))
    (max (Real.log ((captureLimit : ℝ) + 10) * 1000 + 1000) (100 * C_2A + 1000))
  let S₀ : ℝ := max S_k (Real.exp L_thr)
  refine ⟨C_2A, S₀, hC2A, hSk_2.trans (le_max_left _ _), ?_⟩
  intro G _ _ R R_S V F₀ F_S r₀ r_S r_cl M_mark M_rad θ s hs s0
    hRSne hRSR h0V hF0S hr0 hr0S hrScl hPack hR_ub hRS_ge hRS_le hV_le hFS_le hFS_bud
    hMmark hMrad hθ hRS_sep hRS_cov cl hcl2 hdiam
  classical
  have hs_exp : Real.exp L_thr ≤ s := (le_max_right _ _).trans hs
  have hlogs : L_thr ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs_exp; rwa [Real.log_exp] at this
  have hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hlogs
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs_exp
  have hs1 : 1 < s := by
    have := Real.exp_lt_exp.mpr hlogs_pos; rwa [Real.exp_zero, Real.exp_log hs0] at this
  have hV_rpow : (V.card : ℝ) ≤ s ^ (1 + α_in) := by
    have hα_cub : (100 / α_in) ^ 3 ≤ Real.log s :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hlogs
    have hα_le : 100 / α_in ≤ (Real.log s) ^ ((1 : ℝ) / 3) := by
      have hα_le' : ((100 / α_in) ^ 3) ^ ((1 : ℝ) / 3) ≤ (Real.log s) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hα_cub (by norm_num)
      have hα_eq : ((100 / α_in) ^ 3) ^ ((1 : ℝ) / 3) = 100 / α_in := by
        rw [← Real.rpow_natCast (100 / α_in) 3, ← Real.rpow_mul (by positivity)]; norm_num
      linarith only [hα_le', hα_eq]
    have hlogs_le : (Real.log s) ^ ((1 : ℝ) / 3) ≤ (Real.log s) ^ ((2 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num at hlogs25; linarith) (by norm_num)
    have hprod : (100 / α_in) * s0 ≤ Real.log s := by
      calc (100 / α_in) * s0 ≤ (Real.log s) ^ ((2 : ℝ) / 5) * s0 :=
            mul_le_mul_of_nonneg_right (hα_le.trans hlogs_le) (by positivity)
        _ = Real.log s := by dsimp only [s0]; rw [← Real.rpow_add hlogs_pos]; norm_num
    have h25s0 : 25 * s0 ≤ α_in * Real.log s := by
      have hm := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ α_in / 4)
      have hlhs : (α_in / 4) * ((100 / α_in) * s0) = 25 * s0 := by
        rw [← mul_assoc, div_mul_div_comm, mul_comm α_in 100,
          mul_div_mul_right _ _ hαin_pos.ne']; norm_num
      linarith only [hm, hlhs,
        mul_le_mul_of_nonneg_right (by linarith only [hαin_pos] : α_in / 4 ≤ α_in)
        hlogs_pos.le]
    refine hV_le.trans ?_
    calc s * Real.exp (25 * s0) = Real.exp (Real.log s + 25 * s0) := by
          rw [Real.exp_add, Real.exp_log hs0]
      _ ≤ Real.exp (Real.log s * (1 + α_in)) := Real.exp_le_exp.mpr (by linarith only [h25s0])
      _ = s ^ (1 + α_in) := (Real.rpow_def_of_pos hs0 _).symm
  have ht_s98_M : (captureLimit : ℝ) * s ^ (0.98 : ℝ) ≤ (1 / 32 : ℝ) * (M_mark : ℝ) := by
    have hs0_le : 19.2 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
      mul_s0_le_tiny_logs hlogs25 (by norm_num)
    have ht_le : 40 * ((captureLimit : ℝ) + 1) ≤ s ^ (0.01 : ℝ) := by
      have hlogt : Real.log ((captureLimit : ℝ) + 10) * 1000 + 1000 ≤ Real.log s :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hlogs
      have hlog_le : Real.log 40 ≤ 4 := by
        have hconst_le'' : (40 : ℝ) ≤ Real.exp 4 := by
          have hexp_eq : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
          have hconst_le' : (7 : ℝ) ≤ Real.exp 2 := by
            have hb : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            have hc : (2.7 : ℝ) ≤ Real.exp 1 := by
              have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
              simp [Finset.sum_range_succ, Nat.factorial] at hexp; norm_num at hexp; linarith
            nlinarith only [hb, hc]
          nlinarith only [hexp_eq, hconst_le']
        have := Real.log_le_log (by norm_num) hconst_le''
        rwa [Real.log_exp] at this
      have hlt_log : Real.log (40 * ((captureLimit : ℝ) + 1)) ≤ 0.01 * Real.log s := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        have hmono : Real.log ((captureLimit : ℝ) + 1) ≤ Real.log ((captureLimit : ℝ) + 10) :=
          Real.log_le_log (by positivity) (by linarith)
        norm_num at hlogs25
        linarith only [hlogt, hlog_le, hmono, hlogs25]
      calc 40 * ((captureLimit : ℝ) + 1) = Real.exp (Real.log (40 *
        ((captureLimit : ℝ) + 1))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log s * 0.01) := Real.exp_le_exp.mpr (by linarith only [hlt_log])
        _ = s ^ (0.01 : ℝ) := (Real.rpow_def_of_pos hs0 _).symm
    have hcaptureLim_le : 40 * ((captureLimit : ℝ) * s ^ (0.98 : ℝ)) ≤ s * Real.exp (-19.2 *
      s0) := by
      have hstep : s ^ (0.99 : ℝ) ≤ s * Real.exp (-19.2 * s0) := by
        calc s ^ (0.99 : ℝ) = Real.exp (Real.log s * 0.99) := Real.rpow_def_of_pos hs0 _
          _ ≤ Real.exp (Real.log s + (-19.2 * s0)) :=
              Real.exp_le_exp.mpr (by norm_num at hs0_le hlogs25; linarith only [hs0_le, hlogs25])
          _ = s * Real.exp (-19.2 * s0) := by rw [Real.exp_add, Real.exp_log hs0]
      calc 40 * ((captureLimit : ℝ) * s ^ (0.98 : ℝ))
          ≤ (40 * ((captureLimit : ℝ) + 1)) * s ^ (0.98 : ℝ) := by
            have := Real.rpow_pos_of_pos hs0 (0.98 : ℝ); nlinarith only [this]
        _ ≤ s ^ (0.01 : ℝ) * s ^ (0.98 : ℝ) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = s ^ (0.99 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s * Real.exp (-19.2 * s0) := hstep
    have hM_eq : (0.9 : ℝ) * s * Real.exp (-19.2 * s0) = 0.9 * (s * Real.exp (-19.2 * s0)) := by
        ring
    linarith only [hcaptureLim_le, hMmark, hM_eq, show (0 : ℝ) ≤ s * Real.exp (-19.2 *
      s0) by positivity]
  have ht_s98_s2 : (captureLimit : ℝ) * s ^ (0.98 : ℝ) ≤ (1 / 8 : ℝ) * s ^ (2 : ℝ) := by
    have ht_le : (captureLimit : ℝ) ≤ s ^ (0.01 : ℝ) := by
      have hlogt : Real.log ((captureLimit : ℝ) + 10) * 1000 + 1000 ≤ Real.log s :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hlogs
      have hlt : Real.log ((captureLimit : ℝ) + 10) ≤ 0.01 * Real.log s := by
        linarith only [hlogt, hlogs_pos]
      have hcaptureLim_le : (captureLimit : ℝ) + 10 ≤ s ^ (0.01 : ℝ) := by
        calc (captureLimit : ℝ) + 10 = Real.exp (Real.log ((captureLimit : ℝ) + 10)) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (Real.log s * 0.01) := Real.exp_le_exp.mpr (by linarith only [hlt])
          _ = s ^ (0.01 : ℝ) := (Real.rpow_def_of_pos hs0 _).symm
      linarith only [hcaptureLim_le]
    have hconst_le : (8 : ℝ) ≤ s ^ (1.01 : ℝ) :=
      (by norm_num at hlogs25; linarith only [hlogs25] : (8 : ℝ) ≤ Real.log s).trans
        (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
    have hm : 8 * ((captureLimit : ℝ) * s ^ (0.98 : ℝ)) ≤ s ^ (2 : ℝ) := by
      calc 8 * ((captureLimit : ℝ) * s ^ (0.98 : ℝ))
          ≤ s ^ (1.01 : ℝ) * (s ^ (0.01 : ℝ) * s ^ (0.98 : ℝ)) :=
            mul_le_mul hconst_le (mul_le_mul_of_nonneg_right ht_le (by positivity)) (by positivity)
              (by positivity)
        _ = s ^ (2 : ℝ) := by
            rw [← mul_assoc, ← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
    linarith only [hm]
  have hsC2A_exp : s ^ C_2A ≤ Real.exp ((Real.log s) ^ 2 / 100) := by
    have hC_log : 100 * C_2A + 1000 ≤ Real.log s :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlogs
    rw [Real.rpow_def_of_pos hs0]
    exact Real.exp_le_exp.mpr (by nlinarith only [hC_log, hlogs_pos])
  have hMrad_k : Real.exp ((Real.log s) ^ 2 / 10) * (s ^ C_2A * (r_cl : ℝ)) ≤
      ((M_rad * r₀ : ℕ) : ℝ) := by
    calc Real.exp ((Real.log s) ^ 2 / 10) * (s ^ C_2A * (r_cl : ℝ))
        ≤ Real.exp ((Real.log s) ^ 2 / 10) * (Real.exp ((Real.log s) ^ 2 / 100) * (r_cl : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsC2A_exp (Nat.cast_nonneg _))
            (Real.exp_pos _).le
      _ = Real.exp ((Real.log s) ^ 2 / 10 + (Real.log s) ^ 2 / 100) * (r_cl : ℝ) := by
          rw [← mul_assoc, ← Real.exp_add]
      _ ≤ Real.exp ((Real.log s) ^ 2 / 3) * (r_cl : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log s)]))
            (Nat.cast_nonneg _)
      _ ≤ ((M_rad * r₀ : ℕ) : ℝ) := hMrad
  obtain ⟨V'_raw, F_E, r_E, rest, hVsub, hV'_le, hFE_sub, hrE_ge, hFE_diff, hrE_ub,
    hRbad_sub, hRbad_cov, hRbad_sz⟩ :=
    hk_run ((le_max_left _ _).trans hs) hRSne hRSR h0V hF0S Subset.rfl hr0 hr0S hrScl hPack
      hR_ub hRS_ge hRS_le hV_rpow
      (by linarith only [hFS_le, ht_s98_s2, Real.rpow_pos_of_pos hs0 (2 : ℝ)])
      (by linarith only [hFS_bud, ht_s98_M, Nat.cast_nonneg (α := ℝ) M_mark])
      hMmark hMrad_k hθ hRS_sep hRS_cov cl hcl2 hdiam
  have hcrowded_le : (rest.card : ℝ) ≤ (0.001 : ℝ) * (R_S.card : ℝ) := by
    rcases hRbad_sz with hα_le' | hα_eq
    · exact hα_le'
    · have hq_exp : 1 - captureRate ≤ Real.exp (-captureRate) := by
        have := Real.add_one_le_exp (-captureRate); linarith
      have hq_nn : 0 ≤ 1 - captureRate := by linarith only [captureRate_le_half]
      have ht_ge : Real.log 1000 / captureRate ≤ (captureLimit : ℝ) := by
        have := Nat.le_ceil (Real.log 1000 / captureRate); dsimp only
          [captureLimit]; push_cast; linarith
      have hpow_le : (1 - captureRate) ^ captureLimit ≤ 0.001 := by
        calc (1 - captureRate) ^ captureLimit ≤ (Real.exp (-captureRate)) ^ captureLimit :=
              pow_le_pow_left₀ hq_nn hq_exp captureLimit
          _ = Real.exp (-((captureLimit : ℝ) * captureRate)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
          _ ≤ Real.exp (-Real.log 1000) := Real.exp_le_exp.mpr (by
              have := (div_le_iff₀ captureRate_pos).mp ht_ge; linarith only [this])
          _ = 0.001 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      exact hα_eq.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
  let X : Finset G := R_S \ rest
  have hX_ge : (0.999 : ℝ) * (R_S.card : ℝ) ≤ (X.card : ℝ) := by
    have hsd : (X.card : ℝ) + (rest.card : ℝ) = (R_S.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hRbad_sub
    linarith only [hsd, hcrowded_le]
  have hFE_card : (F_E.card : ℝ) ≤ (1 / 4 : ℝ) * s ^ (2 : ℝ) := by
    have hcardF_eq : (F_E.card : ℝ) = (F_S.card : ℝ) + ((F_E \ F_S).card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hFE_sub] : F_E.card = F_S.card + (F_E \ F_S).card)
    linarith only [hcardF_eq, hFS_le, hFE_diff, ht_s98_s2]
  have hFE_bud : ((F_E \ F₀).card : ℝ) ≤ (1 / 8 : ℝ) * (M_mark : ℝ) := by
    have hsub : F_E \ F₀ ⊆ (F_S \ F₀) ∪ (F_E \ F_S) := fun x hx => by
      obtain ⟨hE, hzero⟩ := Finset.mem_sdiff.mp hx
      by_cases hS : x ∈ F_S
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hS, hzero⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hE, hS⟩)
    have hcardF_le : ((F_E \ F₀).card : ℝ) ≤ ((F_S \ F₀).card : ℝ) +
      ((F_E \ F_S).card : ℝ) :=
        by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith only [hcardF_le, hFS_bud, hFE_diff, ht_s98_M, Nat.cast_nonneg (α := ℝ) M_mark]
  have hMrad_E : Real.exp ((Real.log s) ^ 2 / 5) * (r_E : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) :=
      by
    calc Real.exp ((Real.log s) ^ 2 / 5) * (r_E : ℝ)
        ≤ Real.exp ((Real.log s) ^ 2 / 5) * (s ^ C_2A * (r_cl : ℝ)) :=
          mul_le_mul_of_nonneg_left hrE_ub (Real.exp_pos _).le
      _ ≤ Real.exp ((Real.log s) ^ 2 / 5) * (Real.exp ((Real.log s) ^ 2 / 100) * (r_cl : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsC2A_exp (Nat.cast_nonneg _))
            (Real.exp_pos _).le
      _ = Real.exp ((Real.log s) ^ 2 / 5 + (Real.log s) ^ 2 / 100) * (r_cl : ℝ) := by
          rw [← mul_assoc, ← Real.exp_add]
      _ ≤ Real.exp ((Real.log s) ^ 2 / 3) * (r_cl : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log s)]))
            (Nat.cast_nonneg _)
      _ ≤ ((M_rad * r₀ : ℕ) : ℝ) := hMrad
  have hV'_10000001 : (V'_raw.card : ℝ) ≤ s ^ (1.0000001 : ℝ) := by
    refine hV'_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
  exact ⟨V'_raw, F_E, X, r_E, hVsub, hV'_10000001, hFE_sub, hrE_ge, hFE_card, hFE_bud,
    hrE_ub, hMrad_E, Finset.sdiff_subset, hX_ge, hRbad_cov⟩

end

end TripleSums
