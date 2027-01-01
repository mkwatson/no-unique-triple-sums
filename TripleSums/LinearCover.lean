/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Rectangles

/-!
We prove Theorem 3 by reducing a linear cover to the rectangle alternatives of Sections 9 and
10 and applying the selection argument of Section 11.
-/

@[expose] public section

namespace TripleSums

open Filter Finset
open scoped Pointwise

attribute [local irreducible] Cost2 cost2Ball

/-- Asymptotic linear cover bound in the binary and ternary cases. Both pools have a factor of
two available for enlargements. -/
theorem linear_cover_lower_of_moves (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ (P₀ t : ℕ) (δ : ℝ), 0 < t ∧ 0 < δ ∧
    ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      P₀ ≤ (Nat.card G).minFac →
      let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
      ∀ (A V D₀ S₁ : Finset G) (R₀ R₁ : ℕ),
        A.Nonempty → Uniform A 3 2 →
        let s : ℝ := Real.sqrt (A.card : ℝ)
        let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
        let F := signedBall R₀ D₀ + signedBall R₁ S₁
        A ⊆ V + V + F →
        (V.card : ℝ) ≤ C * s →
        (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
        Real.log (2 + (R₀ : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
        (S₁.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
        Real.log (2 + (R₁ : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
        0 ∈ V →
        ∀ R : Finset G, 0 ∈ R → (R.card : ℝ) ≤ δ * s →
        Apart V R F t →
        (BinaryMoves V R F ∧ SmallExpansion V F s ∨
          TernaryMoves V R F ∧ ∃ B ⊆ V, (B.card : ℝ) ≤ 1.03 * s ∧
            V ⊆ (3 : ℕ) • B + F) →
        (1 / 2 - ε) * T ^ 2 ≤ (A.card : ℝ) := by
  obtain ⟨t, δ, ht, hδ, h⟩ := eventual_charge hC hε
  obtain ⟨S, hS⟩ := eventually_atTop.mp h
  obtain ⟨P₀, hP₀⟩ := large_scale (s₀ := S)
  refine ⟨P₀, t, δ, ht, hδ, ?_⟩
  intro G _ _ _ hP T A V D₀ D₁ r₀ r₁ ha hu s s₀ u₀ F hcov hv hd₀ hr₀ hd₁ hr₁ zV
    R zR hr hap hm
  have hzero : 0 ∈ F := by
    exact mem_add.mpr ⟨0, zero_mem_signedBall r₀ D₀, 0,
      zero_mem_signedBall r₁ D₁, zero_add _⟩
  have hs : ∀ x ∈ F, -x ∈ F := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    rw [neg_add]
    exact add_mem_add (neg_mem_signedBall ha) (neg_mem_signedBall hb)
  have hc := hS s (hP₀ G hP A ha hu) V.card R.card D₀.card D₁.card r₀ r₁ hv hr hd₀ hr₀
    (by rw [show -1 / 4 * u₀ = -u₀ / 4 by ring]; exact hd₁)
    (by rw [show 1 / 8 * u₀ = u₀ / 8 by ring]; exact hr₁)
  rcases hm with ⟨hm, hsize⟩ | ⟨hm, B, hB, hsize, hexp⟩
  · exact sharp_of_binary ha hu hzero hs zV zR ht hm hap (Subset.refl F) hcov hε hsize hc
  exact sharp_of_ternary ha hu hzero hs zV zR ht hm hap (Subset.refl F) hcov hε hB hsize hexp hc

lemma log_three_rate : (2.07 : ℝ) ≤ Real.sqrt 2 * Real.log 5 / Real.log 3 := by
  have h := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (101 : ℕ) < 5 ^ (69 : ℕ))
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  have hsq : (1.4142 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  apply (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
  linarith only [h, mul_lt_mul_of_pos_right hsq hlog, hlog]

lemma SmallExpansion.mono {G : Type*} [AddCommGroup G] [DecidableEq G]
    {V E F : Finset G} {s : ℝ} (h : SmallExpansion V E s) (he : E ⊆ F) :
    SmallExpansion V F s := by
  rcases h with h | ⟨B, hb, hc, hx⟩ | ⟨X, J, hd, hb, hx, hc⟩ | ⟨W, B, hd, hb, hx, hc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨B, hb, hc, hx.trans (add_subset_add_left he)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨X, J, hd, hb, hx.trans
      (union_subset_union Subset.rfl (add_subset_add_left he)), hc⟩))
  exact Or.inr (Or.inr (Or.inr ⟨W, B, hd, hb, hx.trans
    (union_subset_union Subset.rfl (add_subset_add_left he)), hc⟩))

/-- A counterexample has a separated residual cover for every admissible choice of marks. Even
after setting aside a second small set, the four expansion cases cannot coexist with binary
moves on all remaining letters. -/
theorem linear_cover_binary_alternative (C ε η : ℝ)
    (hC : 0 < C) (hε : 0 < ε) (hη : 0 < η) (D : ℕ) :
    ∃ (P₀ N t : ℕ) (ζ θ : ℝ), 0 < t ∧ 0 < ζ ∧ 1000 * ζ ≤ θ ∧
    θ ≤ η ∧ ζ ≤ θ ^ 6 / 10 ^ 12 ∧
    ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P₀ ≤ (Nat.card G).minFac →
      let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
      ∀ (A V D₀ S₁ : Finset G) (R₀ R₁ : ℕ),
        A.Nonempty → Uniform A 3 2 →
        let s : ℝ := Real.sqrt (A.card : ℝ)
        let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
        A ⊆ V + V + signedBall R₀ D₀ + signedBall R₁ S₁ →
        (V.card : ℝ) ≤ C * s →
        (D₀.card : ℝ) ≤ s * Real.exp (-9 * s₀) →
        Real.log (2 + (R₀ : ℝ)) ≤ Real.exp (4 * s₀) →
        (S₁.card : ℝ) ≤ s * Real.exp (-u₀ / 4) →
        Real.log (2 + (R₁ : ℝ)) ≤ Real.exp (u₀ / 8) →
        (1 / 2 - ε) * T ^ 2 ≤ (A.card : ℝ) ∨
          ∃ U E : Finset G, 0 ∈ U ∧ (U.card : ℝ) ≤ (C + 1) * s ∧ 0 ∈ E ∧ -E = E ∧
            A ⊆ U + U + E ∧
            (∃ l : ℕ, 0 < l ∧ 2 ^ l * (l • E).card ^ 2 < 3 ^ l ∧
              ((3 * l) • E).card < (Nat.card G).minFac) ∧
            ∀ P : Finset G, (P.card : ℝ) ≤ s * Real.exp (-u₀ / 4) / (N + 1 : ℝ) →
              (∀ r : ℕ, 12 * (r : ℝ) ≤ s → HasScore A (cost2Ball E P r)) ∧
              let F := cost2Ball E P (testRadius s D)
              (∀ H : Finset G, 0 ∈ H → H ⊆ F →
                ∃ l : ℕ, 0 < l ∧ 2 ^ l * (l • H).card ^ 2 < 3 ^ l ∧
                ((3 * l) • H).card < (Nat.card G).minFac) ∧
              ∃ R : Finset G, 0 ∈ R ∧ (R.card : ℝ) ≤ ζ * s ∧
                Apart U R F t ∧
                (∀ ξ : ℝ, ζ ≤ ξ → ξ ≤ θ → ProjectionExcluded A U F R s ε ξ) ∧
                CliqueExcluded A U F R s ζ ∧
                (∀ X ⊆ U, A ⊆ X + X + F → 2.07 * s < X.card) ∧
                ∀ X : Finset G, X ⊆ U → 0 ∈ X →
                ∀ T : Finset G, (T.card : ℝ) ≤ 128 * (θ * s) →
                  (BinaryMoves X (R ∪ T) F →
                    (A ⊆ X + X + F → ¬SmallExpansion X F s) ∧
                    (A ⊆ X + U + F → 3.2 * s < X.card)) ∧
                  (TernaryMoves X (R ∪ T) F →
                    (A ⊆ X + U + F → 2.07 * s < X.card) ∧
                    (A ⊆ X + X + F → ∀ B ⊆ X, X ⊆ (3 : ℕ) • B + F →
                      1.03 * s < B.card)) := by
  obtain ⟨P₁, t₀, δ₀, ht₀, hδ₀, lower⟩ :=
    linear_cover_lower_of_moves (C + 1) ε (by positivity) hε
  obtain ⟨P₄, wide⟩ := linear_cover_sharp_triple_lower_wide 2.07 ε
    (by norm_num) log_three_rate hε
  obtain ⟨t₁, δ₁, ht₁, hδ₁, rel⟩ := relative_binary (show 0 < C + 1 by positivity) hε
  obtain ⟨t₂, δ₂, ht₂, hδ₂, tern⟩ :=
    relative_ternary (show 0 < C + 1 by positivity) hε
  obtain ⟨P₃, t₃, σ, hσ, proj⟩ := eventual_exclusion (show 0 < C + 1 by positivity) hε
  obtain ⟨t₄, σ', hσ', clique⟩ := eventual_clique_exclusion (show 0 <
    C + 1 by positivity) hε
  let t := max t₀ (max t₁ (max t₂ (max t₃ t₄)))
  have ht : 0 < t := lt_of_lt_of_le ht₀ (le_max_left _ _)
  let δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  let θ := min η (min (δ / 129) (min σ σ'))
  have hθ : 0 < θ := lt_min hη (lt_min (by positivity) (lt_min hσ hσ'))
  let ζ := min (θ / 1000) (θ ^ 6 / 10 ^ 12)
  have hz : 0 < ζ := lt_min (by positivity) (by positivity)
  have hsep : 1000 * ζ ≤ θ := by linarith only [show ζ ≤ θ / 1000 from min_le_left _ _]
  have hle : ζ ≤ θ := by linarith only [hz, hsep]
  obtain ⟨N, hp⟩ := stabilize_cover C ζ hz t D
  have hc := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)
  have hvol := small_dilates (show 0 < Real.log (3 / 2) / 4 by positivity)
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    (((rel.and tern).and (proj.and clique)).and
      ((hp.and hvol).and ((eventually_ge_atTop 1).and (coordinate_budget hc))))
  obtain ⟨P₂, hP₂⟩ := large_scale (s₀ := S)
  refine ⟨max (max P₁ (max P₂ P₃)) (max P₄ (6 ^ t + 1)), N, t, ζ, θ, ht, hz,
    hsep, min_le_left _ _, min_le_right _ _, ?_⟩
  intro G _ _ _ hG hP T A V D₀ D₁ r₀ r₁ hA hu s s₀ u₀ hcov hv hd₀ hr₀ hd₁ hr₁
  obtain ⟨⟨hP₁, hP₂₃⟩, hP₄₅⟩ := (max_le_iff.mp hP).imp_left max_le_iff.mp
  obtain ⟨hP₂', hP₃⟩ := max_le_iff.mp hP₂₃
  obtain ⟨hP₄, hP₅⟩ := max_le_iff.mp hP₄₅
  obtain ⟨⟨⟨rel', tern'⟩, pay, cq⟩, ⟨pack, vol⟩, hs, budget⟩ :=
    hS s (hP₂ G hP₂' A hA hu)
  have hs0 : 0 < s := by linarith only [hs]
  by_cases hgood : (1 / 2 - ε) * T ^ 2 ≤ (A.card : ℝ)
  · exact Or.inl hgood
  obtain ⟨U, E, zU, hU, zE, hE, hcov', hpack⟩ := pack G hP₅ A V D₀ D₁ r₀ r₁ hcov
    hv hd₀ hr₀ hd₁ hr₁
  have hRadiusLower := testRadius_ge hs D
  have hB := lt_of_lt_of_le (by decide : 0 < 500) hRadiusLower
  have hp' := Nat.minFac_pos (Nat.card G)
  have hhigh : Real.log (3 / 2) * s < Real.log ((Nat.card G).minFac : ℝ) := by
    by_contra! hle
    have hsqrtε_one : 1 ≤ Real.sqrt 2 + ε := by
      nlinarith only [hε, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hlog' := (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) / 2 ≤ 5)).trans
      (le_mul_of_one_le_left (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) hsqrtε_one)
    exact hgood ((triple_lower_of_log hp' hε
      (hle.trans (mul_le_mul_of_nonneg_right hlog' hs0.le))).trans_eq (Real.sq_sqrt (by
        positivity)))
  refine Or.inr ⟨U, E, zU, hU, zE, hE, hcov', ?_, ?_⟩
  · obtain ⟨X, Y, _, a, b, _, _, hx, ha, hy, hb, he, _⟩ :=
      hpack ∅ (by simp only [card_empty, Nat.cast_zero]; positivity)
    have hsub := (subset_cost_of_pos ∅ zE hB).trans he
    exact box_of_volume hs _ hhigh hp' E zE (vol G E X Y a b hx ha hy hb zE hsub)
  intro P hP'
  obtain ⟨X, Y, R, a, b, zR, hR, hx, ha, hy, hb, he, hap⟩ := hpack P hP'
  have hsub := (subset_cost_of_pos P zE hB).trans he
  obtain ⟨hdim, hcost⟩ := budget G X Y a b hx ha hy hb
  have hscore := (cost_increase zE (Subset.rfl (s := P)) hRadiusLower).trans he
  refine ⟨score_of_marks zE hs0.le hhigh hscore hdim hcost, ?_, R,
    zR, hR, ?_, ?_, ?_, ?_, ?_⟩
  · intro H zh hH
    exact box_of_volume hs _ hhigh hp' H zh (vol G H X Y a b hx ha hy hb zh (hH.trans he))
  · intro x hxx y hyy hne j hj hj' hxy
    exact hap x hxx y hyy hne j hj hj' (nsmul_subset_nsmul he (hsub zE) le_rfl hxy)
  · intro ξ hξ hθξ
    exact pay G hP₃ A U R X Y _ a b t ξ hA hu hU zR
      (hR.trans (mul_le_mul_of_nonneg_right hξ hs0.le))
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      (hz.trans_le hξ)
      (hθξ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      hx ha hy hb
      (zero_mem_cost2Ball zE _ _) he hap
      (fun h => hgood ((triple_lower_of_log hp' hε h).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))))
  · exact cq G A U R X Y _ a b t ζ hA hu hU zR hR
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) hz
      (hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      hx ha hy hb
      (zero_mem_cost2Ball zE _ _) he hap
      (fun h => hgood ((triple_lower_of_log hp' hε h).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))))
  · intro W _ hcovW
    apply lt_of_not_ge
    intro hsize
    have hcov' := hcovW.trans (add_subset_add_left he)
    rw [← add_assoc] at hcov'
    exact hgood (wide G hG hP₄ A W X Y a b hA hu hcov' hsize hx ha hy hb)
  intro W hw zw T' ht'
  have hcard : ((R ∪ T').card : ℝ) ≤ δ * s := by
    have hrt : ((R ∪ T').card : ℝ) ≤ (R.card : ℝ) +
      T'.card := by exact_mod_cast card_union_le R T'
    have hζ : θ ≤ δ / 129 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hrt, hR, ht', mul_le_mul_of_nonneg_right hζ hs0.le,
      mul_le_mul_of_nonneg_right hle hs0.le]
  have hr := hap.restrict hw (subset_union_left (s₂ := T'))
  have hw' := (Nat.cast_le.mpr (card_le_card hw)).trans hU
  have hc := hcard.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hs0.le)
  have hc' := hcard.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hs0.le)
  have applyLower := lower G hP₁ A W X Y a b hA hu
  have ap := hr.shorten (hsub zE) (show t₀ ≤ t from le_max_left _ _)
  have cutlog : ¬ Real.log ((Nat.card G).minFac : ℝ) ≤ (Real.sqrt 2 + ε) * Real.log 5 * s :=
    fun h => hgood ((triple_lower_of_log hp' hε h).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _)))
  constructor
  · intro hmove
    have hmove' : BinaryMoves W (R ∪ T') (signedBall a X + signedBall b Y) := by
      intro x hxx
      obtain ⟨y, hyy, z, hzz, hrel, hne⟩ := hmove x hxx
      exact ⟨y, hyy, z, hzz, he hrel, hne⟩
    constructor
    · intro hcW hsize
      exact hgood (applyLower (hcW.trans (add_subset_add_left he))
        hw' hx ha hy hb zw (R ∪ T') (mem_union_left _ zR) hc ap
        (Or.inl ⟨hmove', hsize.mono he⟩))
    intro hcW
    apply lt_of_not_ge
    intro hsize
    have hlog := rel' G A U W (R ∪ T') X Y a b hA hu (hcW.trans (add_subset_add_left he))
      hU hsize (hc'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hs0.le))
      hx ha hy hb zw (mem_union_left _ zR) hmove'
      (hr.shorten (hsub zE) (le_max_of_le_right (le_max_left _ _)))
    exact cutlog hlog
  intro hmove
  have hmove' : TernaryMoves W (R ∪ T') (signedBall a X + signedBall b Y) := by
    intro x hxx
    obtain ⟨y, hyy, hn, z, hzz, hrel⟩ := hmove x hxx
    exact ⟨y, hyy, hn, z, hzz, he hrel⟩
  constructor
  · intro hcW
    apply lt_of_not_ge
    intro hsize
    have hlog := tern' G A U W (R ∪ T') X Y a b hA hu (hcW.trans (add_subset_add_left he))
      hU hsize (hc'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hs0.le))
      hx ha hy hb zw (mem_union_left _ zR) hmove'
      (hr.shorten (hsub zE) (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    exact cutlog hlog
  intro hcW B hB hexp
  apply lt_of_not_ge
  intro hsize
  exact hgood (applyLower (hcW.trans (add_subset_add_left he))
    hw' hx ha hy hb zw (R ∪ T') (mem_union_left _ zR) hc ap
    (Or.inr ⟨hmove', B, hB, hsize, hexp.trans (add_subset_add_left he)⟩))

section Hard

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]
  {A E U W K I J X : Finset G} {s ζ : ℝ} {Δ D t c q : ℕ}

/-- If both independent parts have many letters outside twice the core, the core supports its
own binary rules. -/
theorem binary_moves_of_distant_wings {A E V W K I J : Finset G} {r : ℝ} {D : ℕ}
    (hu : Uniform A 3 2) (hzero : 0 ∈ E) (hsym : -E = E)
    (h : RectParts V W K I J) (hcov : A ⊆ ((W + V) ∪ (K + (K ∪ J))) + E)
    (hw : 8 * r < W.card) (hk : 8 * r < K.card) (hd' : 4 * (D : ℝ) ≤ r)
    (hi : NearFull A E W I D) (hj : NearFull A E K J D)
    {l : ℕ} (hl : 0 < l) (hdom : 2 ^ l * (l • E).card ^ 2 < 3 ^ l)
    (hsmall : ((3 * l) • E).card < (Nat.card G).minFac)
    {c d q : ℕ} (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q)
    (hm : ((7 * (2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ r) :
    ∃ P : Finset G, P.card ≤ 56 * q * c ∧
      let X := W ∪ K
      let H := cost2Ball E P 500
      let B := X + X + H
      8 * r < (I \ B).card → 8 * r < (J \ B).card →
      ∀ (R F : Finset G) (t : ℕ), 0 ∈ R → (R.card : ℝ) ≤ r → 0 ∈ F → H ⊆ F →
        Apart V R F t → ∃ T : Finset G, (T.card : ℝ) ≤ r ∧ BinaryMoves X (R ∪ T) F := by
  obtain ⟨P, hP, hp⟩ := two_rectangle_rules hu hzero hsym h.cover h.zero h.wk h.ij h.cross
    hcov hl hdom hsmall hc hd hcd hq
  refine ⟨P, hP, ?_⟩
  intro X H B hi' hj' R F t zr hr zf hF hap
  have hdiff : NearFull A E W (I \ B) D := fun _ hx => hi _ (mem_sdiff.mp hx).1
  have hdiff' : NearFull A E K (J \ B) D := fun _ hx => hj _ (mem_sdiff.mp hx).1
  obtain ⟨S, hs, hs', _⟩ := hdiff.many_neighbours hd' hw hi'
  obtain ⟨T, ht, ht', _⟩ := hdiff'.many_neighbours hd' hk hj'
  let Z := S ∪ T
  let L := R ∪ Z
  have hz : (Z.card : ℝ) ≤ r := by
    have hst : Z.card ≤ 4 * D := (card_union_le _ _).trans (by omega)
    exact le_trans (by exact_mod_cast hst) hd'
  refine ⟨Z, hz, ?_⟩
  have more {U Y Q : Finset G} {adj : G → G → Prop} [DecidableRel adj]
      (hm : ManyNeighbours adj r Q U Y) (hq : Q ⊆ Z) : ManyNeighbours adj r Z U Y :=
    ⟨hm.1, fun x hx => hm.2 x (sdiff_subset_sdiff Subset.rfl hq hx)⟩
  obtain ⟨dw, nw⟩ := enough_after_deletion (more hs' subset_union_left) hr hz hm
  obtain ⟨dk, nk⟩ := enough_after_deletion (more ht' subset_union_right) hr hz hm
  let I' := (I \ B) \ L
  let J' := (J \ B) \ L
  have iI : I' ⊆ I := sdiff_subset.trans sdiff_subset
  have jJ : J' ⊆ J := sdiff_subset.trans sdiff_subset
  have sep (y) (hy : y ∈ ((W \ L) ∪ (K \ L)) ∪ (I' ∪ J'))
      (z) (hz : z ∈ V) (he : y - z ∈ H) : y = z := by
    have hy' : y ∈ V \ R := by
      rw [h.cover]
      simp only [I', J', L, Finset.mem_union, Finset.mem_sdiff] at hy ⊢
      tauto
    by_contra hne
    apply hap y hy' z hz hne 1 one_pos (Nat.one_le_pow _ _ (by decide))
    rw [one_smul]
    apply nsmul_subset_nsmul_of_zero zf (r := 1) (Nat.one_le_iff_ne_zero.mpr (by positivity))
    simpa using hF he
  obtain ⟨w, k, _, _⟩ := hp (W \ L) sdiff_subset (K \ L) sdiff_subset I' iI J' jJ sep
  have no (u) (hu : u ∈ V) (hloss : u ∈ I ∪ J → ∃ y ∈ I' ∪ J',
    y ∈ B) : u ∈ X := by
    rw [h.cover] at hu
    rcases mem_union.mp hu with h | h
    · exact h
    obtain ⟨y, hy, hB⟩ := hloss h
    rcases mem_union.mp hy with hy | hy <;>
      exact ((Finset.mem_sdiff.mp (mem_sdiff.mp hy).1).2 hB).elim
  have zv : 0 ∈ X := mem_union_left _ h.zero
  intro x hx
  obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
  rcases mem_union.mp hx with hx | hx
  · have hx0 : x ≠ 0 := by rintro rfl; exact hx' (mem_union_left _ zr)
    obtain ⟨u, hu, v, _, ⟨he, hn⟩, hv, hloss⟩ :=
      w x hx hx0 ⟨dw x (mem_sdiff.mpr ⟨hx, hx'⟩), nk⟩
    refine ⟨u, no u hu hloss, v, ?_, hF he, hn⟩
    rcases hv with hv | rfl
    · exact mem_union_left _ hv.2
    exact zv
  obtain ⟨u, hu, v, _, ⟨he, hn⟩, hv, hloss⟩ :=
    k x hx ⟨dk x (mem_sdiff.mpr ⟨hx, hx'⟩), nw⟩
  refine ⟨u, no u hu hloss, v, ?_, hF he, hn⟩
  rcases hv with hv | rfl
  · exact hv.2
  exact zv

lemma test_frame {ε : ℝ} {b e : ℕ} {M P₀ : Finset G}
    (hu : Uniform A 3 2) (ze : 0 ∈ E) (he : -E = E)
    (hs' : 1000000 ≤ s) (hD : 363 ≤ D)
    (hc : 0 < c) (hd : 0 < q ^ 3) (hcd : U.card ≤ c * q ^ 3)
    (hq : U.card ^ 12 * (q ^ 3) ^ 7 < 4 ^ q)
    (hm : ((7 * (2 * (7 * (q ^ 3) ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ ζ * s)
    (bad : Obstruction A U E s ε ζ t (3000 * q * c) D)
    (hP₀ : P₀.card ≤ 1200 * q * c) (hM : M.card ≤ 900 * q * c)
    (hb : 1 ≤ b) (hb' : b ≤ Nat.floor s ^ 362)
    (hx : X ⊆ U) (hpart : RectParts X W K I J)
    (hsmall : ((W ∪ K).card : ℝ) ≤ 3.2 * s)
    (hδ : 4 * (e : ℝ) ≤ ζ * s) (hw : 8 * (ζ * s) < W.card) (hk : 8 * (ζ * s) < K.card)
    (hcov : A ⊆ ((W + X) ∪ (K + (K ∪ J))) + cost2Ball E M b)
    (hi : NearFull A (cost2Ball E M b) W I e) (hj : NearFull A (cost2Ball E M b) K J e) :
    ∃ L : Finset G, P₀ ⊆ L ∧ M ⊆ L ∧ L.card ≤ P₀.card + 1200 * q * c ∧
      Tested A X W K I J U (cost2Ball E M b) E L s ε ζ (3000 * q * c) D := by
  let H := cost2Ball E M b
  have hM' : M.card ≤ 3000 * q * c := by linarith only [hM, Nat.zero_le (q * c)]
  have hrad : 500 * b + 500 ≤ testRadius s D := by
    have h := doubled_radius hD hs' hb hb'
    exact (Nat.le_add_right _ _).trans h
  have hsub : H ⊆ cost2Ball E M (testRadius s D) := cost_increase ze Subset.rfl (by omega)
  have hz : 0 ∈ H := zero_mem_cost2Ball ze M b
  have hn : -H = H := neg_cost2Ball (fun x h => by rw [← he]; exact neg_mem_neg h) b
  obtain ⟨l, hl, hdom, hsmall'⟩ := (bad M hM').1 H hz hsub
  have hcu := card_le_card hx
  have hq' := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcu 12)) hq
  obtain ⟨P, hp, hard⟩ := binary_moves_of_distant_wings hu hz hn hpart hcov hw hk
    hδ hi hj hl hdom hsmall'
    hc hd (hcu.trans hcd) hq' hm
  obtain ⟨Q, hQ, moves⟩ := rectangle_moves hu hz hn hpart.cover hpart.zero hpart.wk
    hpart.ij hpart.cross hcov hl hdom hsmall' hc hd (hcu.trans hcd) hq'
  obtain ⟨Y, hY, remote⟩ := distant_rules hu hz hn hpart.cover hpart.zero hpart.wk
    hpart.ij hpart.cross hcov hl hdom hsmall' hc hd (hcu.trans hcd) hq'
  have hWX : W ∪ K ⊆ X := by rw [hpart.cover]; exact subset_union_left
  have hJX : J ⊆ X := by rw [hpart.cover]; exact subset_union_right.trans subset_union_right
  have hkX : K ⊆ X := subset_union_right.trans hWX
  have hcW : A ⊆ (W ∪ K) + X + H :=
    hcov.trans (add_subset_add (union_subset (add_subset_add subset_union_left Subset.rfl)
      (add_subset_add subset_union_right (union_subset hkX hJX))) Subset.rfl)
  have zw : 0 ∈ W ∪ K := mem_union_left _ hpart.zero
  obtain ⟨U', hU', centre⟩ := single_rules hu hz hn hpart.cover zw hpart.cross hcW
    hl hdom hsmall' hc hd (hcu.trans hcd) hq'
  let T₀ := P₀ ∪ (Y ∪ U')
  let L := M ∪ (P ∪ (Q ∪ T₀))
  let H' := cost2Ball E L (500 * b + 500)
  let F := cost2Ball E L (testRadius s D)
  have hL : L.card ≤ P₀.card + 1200 * q * c := by
    unfold L
    have hT₀ := (card_union_le P₀ (Y ∪ U')).trans
      (Nat.add_le_add_left (card_union_le Y U') _)
    linarith only [card_union_le M (P ∪ (Q ∪ T₀)), card_union_le P (Q ∪ T₀),
      card_union_le Q T₀, hM, hp, hQ, hY, hU', hT₀, Nat.zero_le (q * c)]
  have cap : L.card ≤ 3000 * q * c := by linarith only [hL, hP₀, Nat.zero_le (q * c)]
  have hTL : T₀ ⊆ L := subset_union_right.trans (subset_union_right.trans subset_union_right)
  have hHF : H ⊆ F := hsub.trans (cost_increase ze subset_union_left le_rfl)
  have hHF' : H' ⊆ F := cost_increase ze Subset.rfl hrad
  have nested {S : Finset G} (hS : S ⊆ L) : cost2Ball H S 500 ⊆ H' :=
    (cost_nested ze (Subset.refl H) le_rfl).trans
      (cost_increase ze (union_subset subset_union_left hS) le_rfl)
  have hYF := nested (show Y ⊆ L from
    subset_union_left.trans (subset_union_right.trans hTL))
  have hQF := nested (show Q ⊆ L from
    subset_union_left.trans (subset_union_right.trans subset_union_right))
  have hPF := nested (show P ⊆ L from subset_union_left.trans subset_union_right)
  have hUF := nested (show U' ⊆ L from
    subset_union_right.trans (subset_union_right.trans hTL))
  have hzF : 0 ∈ F := zero_mem_cost2Ball ze L _
  have hs₀ : 0 ≤ ζ * s := le_trans (by positivity) hδ
  obtain ⟨R, zr, hr, hap, project, no⟩ := (bad L cap).2
  refine ⟨L, subset_union_left.trans hTL, subset_union_left, hL, ?_, ?_, ?_⟩
  · intro hi' hj' M' hM' hcap
    obtain ⟨R, zr, hr, hap, _, no⟩ := (bad M' hcap).2
    let F' := cost2Ball E M' (testRadius s D)
    have zf' : 0 ∈ F' := zero_mem_cost2Ball ze M' _
    have inc : F ⊆ F' := cost_increase ze hM' le_rfl
    obtain ⟨S, hs, hw', hi''⟩ := hi.many_neighbours hδ hw hi'
    obtain ⟨T, ht, hk', hj''⟩ := hj.many_neighbours hδ hk hj'
    let Z := S ∪ T
    have hz' : (Z.card : ℝ) ≤ ζ * s := by
      have hst : Z.card ≤ 4 * e := (card_union_le _ _).trans (by omega)
      exact le_trans (by exact_mod_cast hst) hδ
    have more {B U Y : Finset G} {adj : G → G → Prop} [DecidableRel adj]
        (hm : ManyNeighbours adj (ζ * s) B U Y) (hb : B ⊆ Z) :
          ManyNeighbours adj (ζ * s) Z U Y :=
      ⟨hm.1, fun x hx => hm.2 x (sdiff_subset_sdiff Subset.rfl hb hx)⟩
    obtain ⟨dw, nw⟩ := enough_after_deletion (more hw' subset_union_left) hr hz' hm
    obtain ⟨di, _⟩ := enough_after_deletion (more hi'' subset_union_left) hr hz' hm
    obtain ⟨dk, nk⟩ := enough_after_deletion (more hk' subset_union_right) hr hz' hm
    obtain ⟨dj, _⟩ := enough_after_deletion (more hj'' subset_union_right) hr hz' hm
    have mv := moves (R ∪ Z) F' t zf' (mem_union_left _ zr) (hQF.trans (hHF'.trans inc))
      (hap.restrict hx subset_union_left)
      (fun x h => ⟨dw x h, nk⟩) (fun x h => ⟨dk x h, nw⟩)
      (fun x h => ⟨di x h, nk⟩) (fun x h => ⟨dj x h, nw⟩)
    exact ((no X hx (hWX zw) Z (by linarith only [hz', hs₀])).1 mv).1
      (hcW.trans (add_subset_add (add_subset_add hWX Subset.rfl) (hHF.trans inc)))
  · intro hc Y hy hd
    refine few_neighbours hr hm (hy.trans subset_union_right) ?_ hpart.cross
    intro Z hz' htest
    have sub : (3 : ℕ) • (W ∪ K) + F ⊆ (4 : ℕ) • (W ∪ K) + F :=
      add_subset_add (nsmul_subset_nsmul Subset.rfl zw (by decide)) Subset.rfl
    have tern := (centre (R ∪ Z) F t hzF (mem_union_left _ zr) (hUF.trans hHF')
      (hap.restrict hx subset_union_left)).2 Y (hy.trans subset_union_right)
        (hd.mono_right sub) htest
    have large := (no _ (hWX.trans hx) zw Z hz').2 tern
      (hcW.trans (add_subset_add (add_subset_add_left hx) hHF))
    linarith only [hc, large, hs']
  have one : (((I \ ((W ∪ K) + (W ∪ K) + H')).card : ℝ) ≤ 8 * (ζ * s) ∨
      ((J \ ((W ∪ K) + (W ∪ K) + H')).card : ℝ) ≤ 8 * (ζ * s)) := by
    by_contra! hall
    have sub (Y : Finset G) : Y \ ((W ∪ K) + (W ∪ K) + H') ⊆
        Y \ ((W ∪ K) + (W ∪ K) + cost2Ball H P 500) :=
      sdiff_subset_sdiff Subset.rfl (add_subset_add_left hPF)
    obtain ⟨T, ht, ht'⟩ := hard
      (hall.1.trans_le (Nat.cast_le.mpr (card_le_card (sub I))))
      (hall.2.trans_le (Nat.cast_le.mpr (card_le_card (sub J))))
      R F t zr hr hzF (hPF.trans hHF') (hap.restrict hx Subset.rfl)
    exact hsmall.not_gt (((no _ (hWX.trans hx) zw T (by linarith only [ht, hs₀])).1 ht').2
      (hcW.trans (add_subset_add (add_subset_add_left hx) hHF)))
  have zh' : 0 ∈ H' := zero_mem_cost2Ball ze L (500 * b + 500)
  have twice : H' + H' ⊆ F := by
    intro x hx
    obtain ⟨a, ha, b', hb'', rfl⟩ := mem_add.mp hx
    exact mem_cost2Ball_iff.mpr (((mem_cost2Ball_iff.mp ha).plus
      (mem_cost2Ball_iff.mp hb'')).up ze Subset.rfl (doubled_radius hD hs' hb hb'))
  refine ⟨H', zh', twice, one, fun pr => ?_⟩
  exact project.few_distant hpart hx pr hi hw hδ hr hm zr hzF zh' hHF' hap
    (fun R F t zf zr hsub => remote R F t zf zr (hYF.trans hsub))

/-- A residual cover subject to the obstruction and clique bounds admits a reduction. -/
theorem Residual.reduce {ε : ℝ} (h : Residual A U E s ζ c q) (hu : Uniform A 3 2)
    (ze : 0 ∈ E) (he : -E = E) (hs : 2 ≤ s) (ha : (A.card : ℝ) = s ^ 2)
    (hζ : ζ ≤ 1 / 1000000) (hU : ζ * U.card ≤ s / 1000000) (hD : 363 ≤ D)
    (hc : 0 < c) (hd : 0 < q ^ 3) (hcd : U.card ≤ c * q ^ 3)
    (hq : U.card ^ 12 * (q ^ 3) ^ 7 < 4 ^ q)
    (hm : ((7 * (2 * (7 * (q ^ 3) ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ ζ * s)
    (hq4 : 4 ≤ q) (habs : Absorbs A E (Nat.floor s) (U.card + Nat.floor s) c q)
    (hζ₀ : 0 < ζ) (hqζ : 1 / ζ ≤ q) (hqs : (q : ℝ) ^ 50000 ≤ s)
    (hfirst : 8 * ζ ≤ min (ε / 40) (1 / 10000))
    (hwide : ζ * U.card ≤ min (ε / 40) (1 / 10000) * s)
    (bad : Obstruction A U E s ε ζ t (3000 * q * c) D)
    (block : CliqueBlock A U E s ζ t (3000 * q * c) D) :
    Reduced A U E s ζ ε c q D := by
  obtain ⟨M, X, W, K, I, J, b, Δ, hM, hb, hb', hΔ, hd₀, hδ, hx, hpart, hcnt, hcov,
    hi, hj, inn, src, _⟩ := h
  have hd' : 100 * Δ ≤ q ^ 850 := by
    have lift (i j : ℕ) (h : i ≤ j) : q ^ i ≤ q ^ j :=
      Nat.pow_le_pow_right (by omega) h
    exact le_trans hd₀ (lift 824 850 (by decide))
  let H := cost2Ball E M b
  have hs₀ : 0 < s := by linarith
  have hsmall := hcnt.core_bound hs ha hδ (by linarith)
  have hM' : M.card ≤ 3000 * q * c := by linarith only [hM, Nat.zero_le (q * c)]
  have hm' : 2 ≤ Nat.floor s := Nat.le_floor (by simpa)
  have hrad : 500 * b + 500 ≤ testRadius s D :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 500 hb') _) (absorption_radius hD hm')
  have hsub : H ⊆ cost2Ball E M (testRadius s D) := cost_increase ze Subset.rfl (by omega)
  obtain ⟨R₀, _, _, _, excluded, _⟩ := (bad M hM').2
  have hw := excluded.large_first_core hpart hx hcnt hcov hj inn hsub hδ hs₀ ha hfirst hwide
  have hr₄ : 4 ≤ ζ * s := by
    push_cast at hδ
    linarith only [hδ, Nat.cast_nonneg (α := ℝ) Δ]
  have budget := small_incidence_budget hζ₀ hqζ (Nat.pos_of_ne_zero (by
    intro hq₀
    simp [hq₀] at hd)) hqs hU hd' hr₄
  have hwx : W ⊆ X := by rw [hpart.cover]; exact subset_union_left.trans subset_union_left
  have hk := excluded.large_second_core src hx (hx (hwx hpart.zero)) hcov hsub ha hs₀ hδ
    hζ hfirst budget
  have hζ_one : 1 ≤ ζ * s := by linarith only [hr₄]
  have hzs : ζ * s ≤ s / 1000000 := by
    linarith only [mul_le_mul_of_nonneg_right hζ hs₀.le]
  have hs' : 1000000 ≤ s := by linarith only [hζ_one, hzs]
  obtain ⟨L, _, hML, hL, tests⟩ :=
    test_frame hu ze he hs' hD hc hd hcd hq hm bad
      (P₀ := ∅) (by simp) hM hb hb' hx hpart hsmall hδ hw hk hcov hi hj
  rw [card_empty, zero_add] at hL
  refine ⟨M, L, X, W, K, I, J, b, Δ, hML, hL, hb, hb', hΔ, hd₀, hδ, hx, hpart, hcnt,
    hsmall, hcov, hi, hj, inn, src, hw, hk, tests, ?_⟩
  by_contra! largeI
  have largeJ : 8 * (ζ * s) < J.card := by
    by_contra! smallJ
    exact tests.exclude_clique hu ze he hs' ha hD hc hd hcd hq hm bad block hML hL hb hb'
      hx hpart hcnt hΔ hδ hzs hU hfirst hwide hw hk largeI smallJ ⟨hcov, hi, hj, inn, src⟩
  have persist := tests.persist largeI largeJ
  have fail := persist L Subset.rfl (by linarith only [hL, Nat.zero_le (q * c)])
  have hHF := hsub.trans (cost_increase ze hML le_rfl)
  obtain ⟨w, k, i, j, hdeg⟩ := hcnt.normalized hs₀ ha hδ hU
  have long := lt_of_not_ge (fun h => fail (Or.inl h))
  have price := fun hn hx => two_rectangle_prices hdeg.nw hdeg.nk hdeg.ni hdeg.nj hn hx
    hdeg.degree hdeg.inner hdeg.independent
  have pr := hpart.projectable_of_price hx hcnt hcov hj inn hHF hδ hs' ha
    (show 8 * (ζ * s) ≤ min (ε / 40) (1 / 10000) * s by
      linarith only [mul_le_mul_of_nonneg_right hfirst hs₀.le])
    (by linarith only [mul_le_mul_of_nonneg_right hwide hs₀.le]) hdeg long
    (fun a b => ⟨(price a b).1, (price a b).2.1⟩)
  obtain ⟨small, low, short, deep, T, hT, large, holes⟩ :=
    tests.omissions hpart hs₀ hzs hζ_one hj hδ hk fail pr hdeg (fun hn hx => by
      obtain ⟨a, b, c, d, e, _⟩ := price hn hx
      exact ⟨a, b, c, d, e⟩)
  have hd₂ := switched_errors hd' hΔ hζ₀ hqζ hqs hq4
  have hi₀ : I.Nonempty := card_pos.mp (by
    exact_mod_cast (show 0 < (I.card : ℝ) by linarith only [largeI, hζ_one]))
  obtain ⟨W', K', I', J', M', b', hm', hfst, hsnd, p, cov, rows, cols,
    kw, k'w, width, sub, size, subJ, count⟩ :=
    src.turn ze hΔ hd' habs hi₀ hd₂ hT sdiff_subset large deep holes
  have small' : ((W' ∪ K').card : ℝ) ≤ 1.0906 * s := by
    linarith only [size, small, hzs, hs₀]
  have hw' := hk.trans_le (Nat.cast_le.mpr (card_le_card kw))
  have hk' : (K'.card : ℝ) ≤ 0.7 * s := (Nat.cast_le.mpr (card_le_card k'w)).trans low
  obtain ⟨P, hLP, hMP, hP, alt⟩ :=
    test_frame hu ze he hs' hD hc hd hcd hq hm bad hL hm' hfst hsnd hx p
      (by linarith only [small', hs₀]) hd₂ hw' width cov rows cols
  have hb₂ : b' ≤ testRadius s D := by
    have h := doubled_radius hD hs' hfst hsnd
    omega
  exact alt.after_turn p ze hx cov cols hd₂ (cost_increase ze hMP hb₂) hζ_one hzs small'
    (Or.inl hk')
    persist hLP (by linarith only [hL, hP, Nat.zero_le (q * c)]) subJ sub short count

end Hard

/-- A counterexample yields an initial partition with a small first wing, together with tests
valid for later choices of pivot. -/
theorem linear_cover_rectangle_alternative (C ε η : ℝ)
    (hC : 0 < C) (hε : 0 < ε) (hη : 0 < η) (D : ℕ) (hD : 363 ≤ D) :
    ∃ (P₀ t : ℕ) (ζ θ : ℝ), 0 < t ∧ 0 < ζ ∧ θ ≤ η ∧
    ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P₀ ≤ (Nat.card G).minFac →
      let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
      ∀ (A V D₀ S₁ : Finset G) (R₀ R₁ : ℕ),
        A.Nonempty → Uniform A 3 2 →
        let s : ℝ := Real.sqrt (A.card : ℝ)
        let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
        A ⊆ V + V + signedBall R₀ D₀ + signedBall R₁ S₁ →
        (V.card : ℝ) ≤ C * s →
        (D₀.card : ℝ) ≤ s * Real.exp (-9 * s₀) →
        Real.log (2 + (R₀ : ℝ)) ≤ Real.exp (4 * s₀) →
        (S₁.card : ℝ) ≤ s * Real.exp (-u₀ / 4) →
        Real.log (2 + (R₁ : ℝ)) ≤ Real.exp (u₀ / 8) →
        (1 / 2 - ε) * T ^ 2 ≤ (A.card : ℝ) ∨
          ∃ (U E : Finset G) (c q : ℕ), PivotTests A U E s ε ζ θ c q t D ∧
            Reduced A U E s ζ ε c q D := by
  have hη₀ : 0 < min η (min (1 / 1000000 / (C + 1)) (1 / 1000000)) := lt_min hη
    (lt_min (by positivity) (by norm_num))
  let ρ := min (ε / 40) (1 / 10000)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  obtain ⟨P₁, N, t, ζ, θ, ht, hζ, hsep, hcap, hratio, alt⟩ :=
    linear_cover_binary_alternative C ε _ hC hε
    (lt_min hη₀ (lt_min (show 0 < ρ / 8 by positivity) (show 0 < ρ / (C + 1) by positivity))) D
  obtain ⟨hη', hfirst, hwide⟩ := le_min_iff.mp hcap |>.imp_right le_min_iff.mp
  have hθ' : θ ≤ 1 / 1000000 := (hη'.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hle : ζ ≤ θ := by linarith only [hζ, hsep]
  have hζ' := hle.trans hθ'
  obtain ⟨S, hS⟩ := eventually_atTop.mp (matching_parameters (C + 1) ζ hζ N)
  obtain ⟨P₂, hP₂⟩ := large_scale (s₀ := S)
  refine ⟨max P₁ P₂, t, ζ, θ, ht, hζ, hη'.trans (min_le_left _ _), ?_⟩
  intro G _ _ _ hG hP T A V D₀ D₁ r₀ r₁ hA hu s s₀ u₀ hcov hv hd₀ hr₀ hd₁ hr₁
  rcases alt G hG (le_of_max_le_left hP) A V D₀ D₁ r₀ r₁ hA hu hcov
    hv hd₀ hr₀ hd₁ hr₁ with
    h | ⟨U, E, zu, hu', ze, he, ha, box, bad⟩
  · exact Or.inl h
  have hV : ((U.card + Nat.floor s : ℕ) : ℝ) ≤ (C + 1 + 1) * s := by
    rw [Nat.cast_add]
    linarith only [hu', Nat.floor_le (show 0 ≤ s by unfold s; positivity)]
  obtain ⟨c, d, q, hc, hd, hv', hv₂, hpow, rfl, hq0, hζq, hqs, hmark, hm⟩ :=
    hS s (hP₂ G (le_of_max_le_right hP) A hA hu) _ hV
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hzs := mul_le_mul_of_nonneg_right hle hs₀
  have hpos : 0 ≤ ζ * s := mul_nonneg hζ.le hs₀
  have hmove {y : ℝ} (h : y ≤ θ * s) : y ≤ 128 * (θ * s) := by
    linarith only [h, hpos, hzs]
  have hcd : U.card ≤ c * q ^ 3 := by omega
  have hq1 : 0 < q := (by decide : 0 < 7 * 15 ^ 6).trans_le hq0
  have hq : (2 * U.card + 1) ^ 12 * (q ^ 3) ^ 12 < 4 ^ q :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right hq1 (by decide)) _)) hpow
  have hqs' := (pow_le_pow_right₀ (show (1 : ℝ) ≤ q by exact_mod_cast hq1)
    (by decide : 2000 ≤ 50000)).trans hqs
  have hq' : U.card ^ 12 * (q ^ 3) ^ 7 < 4 ^ q := by
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_right hd (by decide : 7 ≤ 12))) hq
  have habs : Absorbs A E (Nat.floor s) (U.card + Nat.floor s) c q := by
    apply absorbs_of_scale hu ze he hq0 hqs (Nat.le_add_left _ _) hv' hv₂ hpow hD
    intro P hp
    have hcap : P.card ≤ 3000 * q * c := by
      linarith only [hp, Nat.zero_le (q * c)]
    exact (bad P ((Nat.cast_le.mpr hcap).trans hmark)).2.1
  have hg : MarkedGraph A U E c (q ^ 3) q (q ^ 3) := by
    have hs (x) (hx : x ∈ E) : -x ∈ E := by rw [← he]; exact neg_mem_neg hx
    apply marked_graph A U E c (q ^ 3) q (q ^ 3) ze hs hu ha hcd hc hd hq
    intro r₀ r₁ r cap P hp
    obtain ⟨hcap, hr⟩ := graph_thresholds hcd hq0 hqs'
    have hcap' : P.card ≤ 3000 * q * c := by
      linarith only [hp.trans hcap, Nat.zero_le (q * c)]
    exact (bad P ((Nat.cast_le.mpr hcap').trans hmark)).1 r hr
  have H : ∀ (X H P : Finset G) (r : ℕ), X ⊆ U → 0 ∈ H → -H = H →
      P.card ≤ 900 * q * c → 500 * r + 500 ≤ testRadius s D →
      H ⊆ cost2Ball E P r → ¬Expandable A X H s (ζ * s) := by
    intro X H M r hX hH hn hM hrad hi
    have hM' : M.card ≤ 3000 * q * c := by linarith only [hM, Nat.zero_le (q * c)]
    have hir : H ⊆ cost2Ball E M (testRadius s D) :=
      hi.trans (cost_increase ze Subset.rfl (by omega))
    obtain ⟨l, hl, hdom, hsmall⟩ :=
      (bad M ((Nat.cast_le.mpr hM').trans hmark)).2.1 H hH hir
    rintro ⟨hx, W, K, I, J, Z, hU, zw, hwk, hij, hxy, hpat, hz, hw, hi', hk, hj⟩
    have hcard := card_le_card hX
    have hqX := lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard 12)) hq'
    obtain ⟨P, hp, rules⟩ := rectangle_moves hu hH hn hU zw hwk hij hxy hpat
      hl hdom hsmall hc hd (hcard.trans hcd) hqX
    have hp' : (M ∪ P).card ≤ 3000 * q * c := by
      linarith only [card_union_le M P, hp, hM, Nat.zero_le (q * c)]
    obtain ⟨R, zR, hr, hap, _, _, _, hbad⟩ :=
      (bad (M ∪ P) ((Nat.cast_le.mpr hp').trans hmark)).2.2
    obtain ⟨dw, nw⟩ := enough_after_deletion hw hr hz hm
    obtain ⟨di, _⟩ := enough_after_deletion hi' hr hz hm
    obtain ⟨dk, nk⟩ := enough_after_deletion hk hr hz hm
    obtain ⟨dj, _⟩ := enough_after_deletion hj hr hz hm
    have hs := hap.restrict hX (subset_union_left (s₂ := Z))
    have hin := hir.trans (cost_increase ze (subset_union_left (s₂ := P)) le_rfl)
    have zw' : 0 ∈ X := by rw [hU]; simp [zw]
    have hwX : W ⊆ X := by rw [hU]; exact subset_union_left.trans subset_union_left
    have hkX : K ⊆ X := by rw [hU]; exact subset_union_right.trans subset_union_left
    have hjX : J ⊆ X := by rw [hU]; exact subset_union_right.trans subset_union_right
    have hcovX := hpat.trans (add_subset_add (union_subset (add_subset_add hwX Subset.rfl)
      (add_subset_add hkX (union_subset hkX hjX))) hin)
    apply ((hbad X hX zw' Z (hmove (hz.trans hzs))).1 ?_).1 hcovX (hx.mono hin)
    exact rules _ _ t (zero_mem_cost2Ball ze _ _) (mem_union_left _ zR)
      (cost_nested ze hi hrad) hs
      (fun x h => ⟨dw x h, nk⟩) (fun x h => ⟨dk x h, nw⟩)
      (fun x h => ⟨di x h, nk⟩) (fun x h => ⟨dj x h, nw⟩)
  have hres := hg.residual zu ze hcd hq0 hqs habs he hD hζ hζq H
  have hs : 2 ≤ s := le_trans (by exact_mod_cast (show 2 ≤ q by omega))
    ((le_self_pow₀ (show (1 : ℝ) ≤ q by exact_mod_cast hq1) (by decide)).trans hqs)
  have hU : θ * U.card ≤ s / 1000000 := by
    have hηcap := (le_div_iff₀ (by positivity : 0 < C + 1)).mp
      ((hη'.trans (min_le_right _ _)).trans (min_le_left _ _))
    linarith only [mul_le_mul_of_nonneg_left hu' (hζ.le.trans hle),
      mul_le_mul_of_nonneg_right hηcap hs₀]
  have hwide' : θ * U.card ≤ ρ * s := by
    have hc := (le_div_iff₀ (show 0 < C + 1 by positivity)).mp hwide
    linarith only [mul_le_mul_of_nonneg_left hu' (hζ.le.trans hle),
      mul_le_mul_of_nonneg_right hc hs₀]
  have block : CliqueBlock A U E s ζ t (3000 * q * c) D := by
    intro P hp
    obtain ⟨R, zr, hr, ap, _, cli, _⟩ := (bad P ((Nat.cast_le.mpr hp).trans hmark)).2.2
    exact ⟨R, zr, hr, ap, cli⟩
  have obs (ξ : ℝ) (hξ : ζ ≤ ξ) (hξ' : ξ ≤ θ) :
      Obstruction A U E s ε ξ t (3000 * q * c) D := by
    intro P hp
    obtain ⟨a, R, zr, hr, ap, proj, _, _, no⟩ := (bad P ((Nat.cast_le.mpr hp).trans hmark)).2
    refine ⟨a, R, zr, hr.trans (mul_le_mul_of_nonneg_right hξ hs₀), ap, proj ξ hξ hξ', ?_⟩
    intro X hx zx T ht
    have bound := ht.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hξ' hs₀) (by norm_num))
    exact ⟨(no X hx zx T bound).1, fun h => (no X hx zx T bound).2 h |>.1⟩
  have hleU := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) U.card)
  have hθ : 8 * θ ≤ ρ := by linarith only [hfirst]
  have hs' : 1000000 ≤ s := le_trans
    (by exact_mod_cast (show 1000000 ≤ q by omega))
    ((le_self_pow₀ (show (1 : ℝ) ≤ q by exact_mod_cast hq1) (by decide)).trans hqs)
  have hA' : (A.card : ℝ) = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
  refine Or.inr ⟨U, E, c, q, ⟨hu, ze, he, hs', hA', hD, hc, hcd, hq0, hq', hqs, hζ, hsep,
    hratio, hθ', hU, hθ, hwide', hζq, hm, habs, block, obs, ?_, ?_, ?_⟩,
    hres.reduce hu ze he hs hA' hζ' (hleU.trans hU) hD hc hd hcd hq' hm (by omega) habs
      hζ hζq hqs (by linarith only [hle, hθ]) (hleU.trans hwide') (obs ζ le_rfl hle) block⟩
  · intro M X hM hx
    obtain ⟨R, _, _, _, _, _, width, _⟩ := (bad M ((Nat.cast_le.mpr hM).trans hmark)).2.2
    exact width X hx
  · intro X H M W I r Δ hX hH hn hM hrad hi hv zw hwi hcov' hne hδ hw hi'
    have hir : H ⊆ cost2Ball E M (testRadius s D) :=
      hi.trans (cost_increase ze Subset.rfl (by omega))
    have hM' : M.card ≤ 3000 * q * c := by linarith only [hM, Nat.zero_le (q * c)]
    obtain ⟨l, hl, hdom, hsmall⟩ :=
      (bad M ((Nat.cast_le.mpr hM').trans hmark)).2.1 H hH hir
    have hcard := card_le_card hX
    have hqX := lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard 12)) hq'
    have limit : 800 * (θ * s) ≤ s := by
      have hz' : θ ≤ 1 / 800 := by linarith only [hθ']
      rw [← mul_assoc]
      exact mul_le_of_le_one_left hs₀ (by linarith only [hz'])
    have hhalf : ζ * s ≤ θ * s / 2 := by
      linarith only [hpos, mul_le_mul_of_nonneg_right hsep hs₀]
    obtain ⟨P, hp, rules⟩ :=
      single_rectangle (s := s) hu hH hn hv zw hwi hcov' hX hw hi' hδ hne
      (by linarith only [limit, hpos, hzs])
      hl hdom hsmall hc hd (hcard.trans hcd) hqX (hm.trans hhalf)
    have hp' : (M ∪ P).card ≤ 3000 * q * c := by
      linarith only [card_union_le M P, hp, hM, Nat.zero_le (q * c)]
    obtain ⟨R, zR, hr, hap, _, _, _, hbad⟩ :=
      (bad (M ∪ P) ((Nat.cast_le.mpr hp').trans hmark)).2.2
    exact rules R _ t zR (hr.trans hhalf) (zero_mem_cost2Ball ze _ _) (cost_nested ze hi hrad)
      (hap.restrict hX Subset.rfl) (fun X hx zx T ht =>
        (hbad X hx zx T (hmove (ht.trans (by linarith only [hpos, hzs])))).2)
  intro X W K I J P₀ M b e ξ hξ hξ'
  exact test_frame hu ze he hs' hD hc hd hcd hq'
    (hm.trans (mul_le_mul_of_nonneg_right hξ hs₀)) (obs ξ hξ hξ')

/-! ## From a linear cover to the unrestricted minimum -/

/-- The sharp lower bound for a linear alphabet with the two prescribed exceptional sets. -/
theorem linear_cover_sharp_triple_lower (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ P₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P₀ ≤ (Nat.card G).minFac →
      let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
      ∀ (A V D₀ S₁ : Finset G) (R₀ R₁ : ℕ),
        A.Nonempty → Uniform A 3 2 →
        let s : ℝ := Real.sqrt (A.card : ℝ)
        let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
        A ⊆ V + V + signedBall R₀ D₀ + signedBall R₁ S₁ →
        (V.card : ℝ) ≤ C * s →
        (D₀.card : ℝ) ≤ s * Real.exp (-9 * s₀) →
        Real.log (2 + (R₀ : ℝ)) ≤ Real.exp (4 * s₀) →
        (S₁.card : ℝ) ≤ s * Real.exp (-u₀ / 4) →
        Real.log (2 + (R₁ : ℝ)) ≤ Real.exp (u₀ / 8) →
        (1 / 2 - ε) * T ^ 2 ≤ (A.card : ℝ) := by
  obtain ⟨P₀, t, ζ, θ, _, _, _, alt⟩ :=
    linear_cover_rectangle_alternative C ε 1 hC hε zero_lt_one 363 le_rfl
  refine ⟨P₀, ?_⟩
  intro G _ _ _ hG hP T A V D₀ S₁ R₀ R₁ hA hu s s₀ u₀ hcov hv hd hr hs hr'
  rcases alt G hG hP A V D₀ S₁ R₀ R₁ hA hu hcov hv hd hr hs hr' with
    h | ⟨U, E, c, q, tests, red⟩
  · exact h
  exact (tests.price_contradiction red).elim

end TripleSums
