/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.LinearCover

/-!
The upper bound of Section 2 and the lower bound from Theorems 2 and 3 give Theorem 1 of
Section 1, with a common threshold for both inequalities.
-/

@[expose] public section

namespace TripleSums

open Filter Finset
open scoped Pointwise

/-- For sufficiently large least prime factor `P`, every nonempty `(3, 2)`-uniform set has size
at least `(1 / 2 - ε) * (log₅ P)²`, and one has size at most `(1 / 2 + ε) * (log₅ P)²`. -/
theorem sharp_triple_minimum (ε : ℝ) (hε : 0 < ε) :
    ∃ P₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P₀ ≤ (Nat.card G).minFac →
      let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
      (∀ A : Finset G, A.Nonempty → Uniform A 3 2 →
        (1 / 2 - ε) * T ^ 2 ≤ (A.card : ℝ)) ∧
      (∃ A : Finset G, A.Nonempty ∧ Uniform A 3 2 ∧
        (A.card : ℝ) ≤ (1 / 2 + ε) * T ^ 2) := by
  obtain ⟨γ, C, hγ, hC, P₁, comp⟩ := exists_linear_cover
  obtain ⟨P₂, seed⟩ :=
    Filter.eventually_atTop.mp (triple_square_cover γ hγ)
  obtain ⟨P₃, lower⟩ := linear_cover_sharp_triple_lower C ε hC hε
  obtain ⟨P₄, upper⟩ := Filter.eventually_atTop.mp
    (triple_square_upper ε hε)
  refine ⟨max (max P₁ P₂) (max P₃ P₄), ?_⟩
  intro G _ _ _ hG hp T
  simp only [max_le_iff] at hp
  obtain ⟨⟨hcomp, hseed⟩, hlower, hupper⟩ := hp
  constructor
  · -- Only sets strictly below the half-square threshold need compression.
    intro A ha hu
    rcases lt_or_ge (A.card : ℝ) (1 / 2 * T ^ 2) with h | h
    · have ht : (A.card : ℝ) ≤ T ^ 2 := by linarith only [h, sq_nonneg T]
      obtain ⟨X, D, t, ht', hx, hd, hl, hc⟩ := seed _ hseed G hG rfl A ha hu ht
      obtain ⟨V, F, S, r, m, cov, hv, hf, hr, hs, hm⟩ :=
        comp G hG hcomp A X D t ha hu h ht' hx hd hl hc
      exact lower G hG hlower A V F S r m ha hu cov hv hf hr hs hm
    · exact (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) (sq_nonneg T)).trans h
  · -- The quinary construction gives an admissible sumset.
    obtain ⟨V, hv, hu, hc⟩ := upper _ hupper G hG rfl
    exact ⟨V + V, hv, hu, hc⟩

end TripleSums
