/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Balls

/-!
We control the prime divisors of a common denominator so that multiplication by it is
injective. (Section 4 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

section SignedBallBridge

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `signedBall` agrees with `ballOn` (with arguments swapped). -/
lemma signedBall_eq_ballOn (r : ℕ) (F : Finset G) :
    signedBall r F = ballOn F r := rfl

/-- `0` belongs to every `signedBall`. -/
lemma zero_mem_radius_ball (r : ℕ) (F : Finset G) : (0 : G) ∈ signedBall r F := by
  rw [signedBall_eq_ballOn]
  exact zero_mem_ballOn F r

/-- Every element of `F` belongs to `signedBall 1 F`. -/
lemma mem_radius_ball_one {F : Finset G} {x : G} (hx : x ∈ F) : x ∈ signedBall 1 F := by
  rw [signedBall_eq_ballOn]
  exact mem_ballOn_one hx

/-- Negation preserves `signedBall`. -/
lemma neg_mem_radius_ball {r : ℕ} {F : Finset G} {x : G} (hx : x ∈ signedBall r F) :
    -x ∈ signedBall r F := by
  rw [signedBall_eq_ballOn] at hx ⊢
  exact neg_mem_ballOn hx

/-- Monotonicity of `signedBall`. -/
lemma signedBall_mono {r s : ℕ} {F Q : Finset G} (hrs : r ≤ s) (hFQ : F ⊆ Q) :
    signedBall r F ⊆ signedBall s Q := by
  rw [signedBall_eq_ballOn, signedBall_eq_ballOn]
  exact ballOn_mono hFQ hrs

/-- Additivity of `signedBall` in radius. -/
lemma add_mem_signedBall {r s : ℕ} {F : Finset G} {x y : G}
    (hx : x ∈ signedBall r F) (hy : y ∈ signedBall s F) :
    x + y ∈ signedBall (r + s) F := by
  rw [signedBall_eq_ballOn] at hx hy ⊢
  exact add_mem_ballOn hx hy

end SignedBallBridge

/-! ### Prime divisors of `lcmUpTo` and scalar injectivity -/

/-- Any prime dividing a finite `Finset.lcm` divides some member of the finset. -/
lemma prime_dvd_finset_lcm {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hd : p ∣ s.lcm id) : ∃ j ∈ s, p ∣ j := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hd
    exact (hp.not_dvd_one hd).elim
  | @insert a s ha ih =>
    rw [Finset.lcm_insert] at hd
    have hlcm_dvd : Nat.lcm a (s.lcm id) ∣ a * s.lcm id :=
      ⟨Nat.gcd a (s.lcm id), by rw [mul_comm (Nat.lcm _ _), Nat.gcd_mul_lcm]⟩
    rcases hp.dvd_mul.mp (hd.trans hlcm_dvd) with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨j, hj, hpj⟩ := ih hps
      exact ⟨j, Finset.mem_insert_of_mem hj, hpj⟩

/-- `lcmUpTo D` is positive for every `D : ℕ`. -/
lemma lcmUpTo_pos (D : ℕ) : 0 < lcmUpTo D := by
  unfold lcmUpTo
  refine Nat.pos_of_ne_zero ?_
  intro hzero
  rw [Finset.lcm_eq_zero_iff] at hzero
  obtain ⟨j, hj, hj0⟩ := hzero
  have hj_one : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  change j = 0 at hj0
  omega

/-- Every integer `j ∈ [1, D]` divides `lcmUpTo D`. -/
lemma dvd_lcmUpTo {D j : ℕ} (hj : j ∈ Finset.Icc 1 D) : j ∣ lcmUpTo D :=
  Finset.dvd_lcm (f := id) hj

/-- Every prime divisor of `lcmUpTo D` is at most `D`. -/
lemma prime_dvd_lcmUpTo_le {D p : ℕ} (hp : p.Prime) (hd :
    p ∣ lcmUpTo D) : p ≤ D := by
  obtain ⟨j, hj, hpj⟩ := prime_dvd_finset_lcm hp hd
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjD : j ≤ D := (Finset.mem_Icc.mp hj).2
  exact (Nat.le_of_dvd (by omega) hpj).trans hjD

/-- Multiplication by `M` is injective on a finite abelian group `G` whenever `1 ≤ M` and every
prime divisor of `M` is strictly less than `(Nat.card G).minFac`. -/
lemma nsmul_injective_of_prime_lt_minFac
    {G : Type*} [AddCommGroup G] [Finite G] {M : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ M → p < (Nat.card G).minFac) :
    Function.Injective (fun x : G => M • x) := by
  intro x y hxy
  have hdiff : M • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hxy
  by_contra hne
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hfin : IsOfFinAddOrder (x - y) := isOfFinAddOrder_of_finite (x - y)
  have hord_pos : 0 < addOrderOf (x - y) := addOrderOf_pos_iff.mpr hfin
  have hord_ne1 : addOrderOf (x - y) ≠ 1 := by
    intro hleft
    apply hsub_ne
    rw [← one_nsmul (x - y), ← hleft]
    exact addOrderOf_nsmul_eq_zero (x - y)
  set o := addOrderOf (x - y)
  have hp_prime : o.minFac.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_o : o.minFac ∣ o := Nat.minFac_dvd o
  have hp_dvd_M : o.minFac ∣ M := hp_dvd_o.trans (addOrderOf_dvd_of_nsmul_eq_zero hdiff)
  have hp_dvd_card : o.minFac ∣ Nat.card G := hp_dvd_o.trans (addOrderOf_dvd_natCard (x - y))
  have hlt : o.minFac < (Nat.card G).minFac := hprime o.minFac hp_prime hp_dvd_M
  have hle : (Nat.card G).minFac ≤ o.minFac := Nat.minFac_le_of_dvd hp_prime.two_le hp_dvd_card
  omega

end TripleSums
