import Mathlib.Data.ZMod.Basic

namespace VerifiedFantasticFour.FantasticFourSoundnessExtractor

/-!
NDSS'21 counterexamples for an unextended 64-bit linear MAC.

Over `ZMod (2 ^ 64)`, the residue `2 ^ 63` is a nonzero zero-divisor: it
annihilates every even MAC key. Two colluding parties that report the same
tampered integer also pass a bare equality check.
-/

/-- `2 ^ 63` is strictly below the modulus `2 ^ 64`, hence nonzero in `ZMod (2 ^ 64)`. -/
theorem two_pow_63_mod_two_pow_64_ne_zero : (2 ^ 63 : ℕ) % (2 ^ 64) ≠ 0 := by
  have hlt : 2 ^ 63 < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 63 < 64)
  rw [Nat.mod_eq_of_lt hlt]
  exact Nat.ne_of_gt (Nat.two_pow_pos 63)

/-- Twice `2 ^ 63` is exactly the modulus, so the product vanishes in `ZMod (2 ^ 64)`. -/
theorem two_mul_two_pow_63_eq_two_pow_64 : (2 : ℕ) * 2 ^ 63 = 2 ^ 64 := by
  rw [← Nat.pow_succ']

/-- Nonzero `delta = 2 ^ 63` in `ZMod (2 ^ 64)` kills every even MAC key `2 * m`. -/
theorem zero_divisor_2_pow_63_annihilates_every_even_mac_key_in_z_2_64
    (m : ZMod (2 ^ 64)) :
    let delta : ZMod (2 ^ 64) := ((2 ^ 63 : ℕ) : ZMod (2 ^ 64))
    delta ≠ 0 ∧ (2 * m) * delta = 0 := by
  dsimp only
  constructor
  · intro hzero
    have hdvd : 2 ^ 64 ∣ 2 ^ 63 :=
      (ZMod.natCast_eq_zero_iff (2 ^ 63) (2 ^ 64)).mp hzero
    exact two_pow_63_mod_two_pow_64_ne_zero (Nat.mod_eq_zero_of_dvd hdvd)
  · have hmul :
        (2 : ZMod (2 ^ 64)) * ((2 ^ 63 : ℕ) : ZMod (2 ^ 64)) = 0 := by
      have htwo : (2 : ZMod (2 ^ 64)) = ((2 : ℕ) : ZMod (2 ^ 64)) := Nat.cast_ofNat
      calc
        (2 : ZMod (2 ^ 64)) * ((2 ^ 63 : ℕ) : ZMod (2 ^ 64))
            = (((2 : ℕ) : ZMod (2 ^ 64)) * ((2 ^ 63 : ℕ) : ZMod (2 ^ 64))) := by
              rw [htwo]
        _ = (((2 : ℕ) * 2 ^ 63 : ℕ) : ZMod (2 ^ 64)) := by
              rw [← Nat.cast_mul]
        _ = ((2 ^ 64 : ℕ) : ZMod (2 ^ 64)) := by
              rw [two_mul_two_pow_63_eq_two_pow_64]
        _ = 0 := ZMod.natCast_self (2 ^ 64)
    calc
      (2 * m) * ((2 ^ 63 : ℕ) : ZMod (2 ^ 64))
          = (m * 2) * ((2 ^ 63 : ℕ) : ZMod (2 ^ 64)) := by
            rw [mul_comm 2 m]
      _ = m * (2 * ((2 ^ 63 : ℕ) : ZMod (2 ^ 64))) := mul_assoc m 2 _
      _ = m * 0 := by rw [hmul]
      _ = 0 := mul_zero m

/-- Identical tampered reports from two colluding parties satisfy equality. -/
theorem two_colluding_parties_reporting_identical_tampered_value_pass_equality_check :
    ∀ v delta : Int, v + delta = v + delta := by
  intros
  rfl

end VerifiedFantasticFour.FantasticFourSoundnessExtractor
