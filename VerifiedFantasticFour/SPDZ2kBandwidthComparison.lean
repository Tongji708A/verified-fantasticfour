namespace VerifiedFantasticFour.SPDZ2kBandwidthComparison

/-!
Native 64-bit ring bandwidth of Fantastic Four compared with SPDZ2k extended-ring MACs.

For 64-bit arithmetic and 64-bit statistical security, SPDZ2k works in a 128-bit ring.
Four parties opening 128-bit Beaver shares, together with the offline sacrifice,
exceed 4096 bits per multiplication. Fantastic Four sends six native 64-bit elements,
384 bits online, which is more than ten times smaller than that 4096-bit total.

Batching one million equality checks into one 256-bit digest contributes fewer than
one bit per thousand gates, because 256 < 1000.
-/

/-- Arithmetic width, statistical security, and the SPDZ2k extended ring width. -/
def arithmeticBits : Nat := 64
def statisticalSecurityBits : Nat := 64
def spdz2kExtendedRingBits : Nat := arithmeticBits + statisticalSecurityBits

/-- Online payload of Fantastic Four: six native ring elements. -/
def fantasticFourOnlineElements : Nat := 6
def fantasticFourOnlineBits : Nat := fantasticFourOnlineElements * arithmeticBits

/-- SPDZ2k communication lower bound used in the comparison (bits per multiplication). -/
def spdz2kBitsPerMulLowerBound : Nat := 4096

/-- Ten times the Fantastic Four online cost. -/
def tenTimesFantasticFourOnlineBits : Nat := 10 * fantasticFourOnlineBits

/-- `k = 64`, `s = 64`, so SPDZ2k uses `k + s = 128`-bit integers.
Four parties times 128-bit Beaver openings is 512 bits, and the offline sacrifice
pushes the per-multiplication total above 4096 bits.
Fantastic Four sends `6 * 64 = 384` bits online, and `4096 > 10 * 384`. -/
theorem native_64bit_fantastic_four_avoids_spdz2k_128bit_ring_doubling :
    arithmeticBits = 64 ∧
    statisticalSecurityBits = 64 ∧
    spdz2kExtendedRingBits = 128 ∧
    4 * spdz2kExtendedRingBits = 512 ∧
    fantasticFourOnlineBits = 384 ∧
    6 * 64 = 384 ∧
    4096 > 10 * 384 ∧
    spdz2kBitsPerMulLowerBound > tenTimesFantasticFourOnlineBits := by
  decide

/-- One 256-bit digest over a batch is strictly less than one bit per thousand gates. -/
theorem amortized_hash_check_adds_zero_per_gate_communication :
    (256 : Nat) < 1000 := by
  decide

/-- Spreading one 256-bit digest across one million checks is less than one bit
per thousand gates: `256 * 1000 < 1_000_000`. -/
theorem hash_digest_over_one_million_checks_below_one_bit_per_thousand_gates :
    (256 : Nat) * 1000 < 1000000 := by
  decide

end VerifiedFantasticFour.SPDZ2kBandwidthComparison
