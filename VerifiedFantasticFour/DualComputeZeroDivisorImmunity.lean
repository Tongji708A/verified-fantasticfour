import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic

namespace VerifiedFantasticFour.DualComputeZeroDivisorImmunity

/-!
Zero-divisor-immune redundant equality verification over an arbitrary additive group.

Honest party `A` computes `v`. Corrupt party `B` reports `v + delta`. Equality of
the two reports holds if and only if the additive tampering is zero. The argument
uses only cancellation in an additive group: no multiplication and no field.
-/

/-- Right cancellation in an additive group: `a + b = a` only when `b = 0`. -/
theorem add_right_eq_self {G : Type*} [AddGroup G] {a b : G} : a + b = a ↔ b = 0 :=
  add_eq_left

/-- Comparing an honest value with an additively tampered report detects every
nonzero tampering. -/
theorem dual_honest_corrupt_comparison_detects_every_nonzero_additive_tampering
    {G : Type*} [AddGroup G] (v delta : G) : v + delta = v ↔ delta = 0 := by
  exact add_right_eq_self

/-- A nonzero additive tamper makes the two reports unequal. -/
theorem nonzero_additive_tampering_makes_reports_unequal
    {G : Type*} [AddGroup G] (v delta : G) (h : delta ≠ 0) : v + delta ≠ v := by
  intro eq
  exact h ((dual_honest_corrupt_comparison_detects_every_nonzero_additive_tampering v delta).mp eq)

/-- At most one corrupt party among two assigned parties leaves at least one honest.
`cA` and `cB` are corruption flags in `{0, 1}`. -/
theorem at_most_one_corrupt_of_two_assigned_parties_guarantees_at_least_one_honest
    (cA cB : Nat) (hA : cA = 0 ∨ cA = 1) (hB : cB = 0 ∨ cB = 1) (h : cA + cB ≤ 1) :
    cA = 0 ∨ cB = 0 := by
  rcases hA with hA | hA
  · exact Or.inl hA
  · rcases hB with hB | hB
    · exact Or.inr hB
    · rw [hA, hB] at h
      omega

end VerifiedFantasticFour.DualComputeZeroDivisorImmunity
