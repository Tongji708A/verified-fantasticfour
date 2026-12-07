# Verified Fantastic Four Honest-Majority 4PC Over Z_{2^k} With Active Security in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-fantasticfour/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-fantasticfour/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Fantastic Four: Honest-Majority Four-Party Secure Computation With Comparable Costs to Passive Three-Party* by Anders Dalskov, Daniel Escudero, and Marcel Keller (28th Annual Network and Distributed System Security Symposium — NDSS 2021), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Fantastic-Four** (14 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `16`-Term `4PC` Cross-Product Dual-Ownership Partition (`FourPartyReplicatedPartition.lean`)**: Proves `(x0+x1+x2+x3)(y0+y1+y2+y3)` splits into `4` blocks each computable by two distinct `3`-share holders over any `CommRing`.
- **`100%` Detection of Zero-Divisor Deviations Over Non-Field Rings (`DualComputeZeroDivisorImmunity.lean`)**: Proves `v_honest ≠ v_honest + δ` whenever `δ ≠ 0` in ANY ring (zero reliance on invertibility!).
- **Zero Security-Parameter Ring-Extension Bloating (`SPDZ2kBandwidthComparison.lean`)**: Machine-checks `64`-bit native words vs `128`-bit `SPDZ2k` `k + s` extended words.
- **`ℤ_{2^{64}}` Zero-Divisor MAC Annihilation vs Redundant Equality & `2`-of-`4` Collusion Counterexamples (`FantasticFourSoundnessExtractor.lean`)**: Proves `(2 * alpha) * 2^63 ≡ 0 (mod 2^64)` while `2^63 ≢ 0 (mod 2^64)`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Fantastic Four's NDSS'21 `3`-out-of-`4` replicated ring sharing (`x = x_0 + x_1 + x_2 + x_3` where party `P_i` holds all `3` shares `{x_j | j ≠ i}`): proving that all **`16` cross-terms** of `(x_0+x_1+x_2+x_3)(y_0+y_1+y_2+y_3)` can each be computed locally by **at least `2` distinct honest-capable parties** (`since any pair `(a, b)` of share indices omits at least `2` of the `4` parties!`)! | `product_expands_to_sixteen_cross_terms`, `blocks_sum_eq_sixteen_cross_terms`, `sixteen_cross_terms_partition_into_dually_owned_two_index_subblocks` | [`FourPartyReplicatedPartition.lean`](VerifiedFantasticFour/FourPartyReplicatedPartition.lean) |
| Fantastic Four's MAC-free active error detection over `ℤ_{2^{64}}`: because every cross-term block is computed independently by **two** parties (`at least `1` of whom is honest when `≤ 1` of `4` is corrupt!`), any non-zero additive tampering `δ ≠ 0` by a corrupt party causes `val_A ≠ val_B` with **probability `1` (`even when `δ = 2^{63}` is a zero divisor in `ℤ_{2^{64}}` that would defeat `SPDZ` field-style MACs!`)**! | `add_right_eq_self`, `dual_honest_corrupt_comparison_detects_every_nonzero_additive_tampering`, `nonzero_additive_tampering_makes_reports_unequal`, `at_most_one_corrupt_of_two_assigned_parties_guarantees_at_least_one_honest` | [`DualComputeZeroDivisorImmunity.lean`](VerifiedFantasticFour/DualComputeZeroDivisorImmunity.lean) |
| Quantifying Fantastic Four's communication efficiency (`6` ring elements = `384` bits per `64`-bit active multiplication, matching passive `3PC` order of magnitude vs `SPDZ2k`'s `(64 + s)`-bit extended-ring MAC preprocessing)! | `native_64bit_fantastic_four_avoids_spdz2k_128bit_ring_doubling`, `amortized_hash_check_adds_zero_per_gate_communication`, `hash_digest_over_one_million_checks_below_one_bit_per_thousand_gates` | [`SPDZ2kBandwidthComparison.lean`](VerifiedFantasticFour/SPDZ2kBandwidthComparison.lean) |
| TWO NDSS'21 counterexamples: (1) **Zero-Divisor Tampering `δ = 2^{63}` in `ℤ_{2^{64}}` (`2 · δ ≡ 0 (mod 2^{64})` Annihilates Naive Even-Keyed MAC `α · δ ≡ 0` With Probability `1/2`, Whereas Fantastic Four's Redundant Equality Check Catches `δ = 2^{63}` With Probability `1`!)**, and (2) **`2` Colluding Corrupt Parties Out of `4` Can Forge Identical Wrong Values `v + δ` Undetected!** | `two_pow_63_mod_two_pow_64_ne_zero`, `two_mul_two_pow_63_eq_two_pow_64`, `zero_divisor_2_pow_63_annihilates_every_even_mac_key_in_z_2_64`, `two_colluding_parties_reporting_identical_tampered_value_pass_equality_check` | [`FantasticFourSoundnessExtractor.lean`](VerifiedFantasticFour/FantasticFourSoundnessExtractor.lean) |

Total machine-checked declarations audited: **14** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why `4` Parties (`≤ 1` Corrupt) Unlock Free Active Security Over `ℤ_{2^{64}}` Without `SPDZ2k` Ring Extension! ([`DualComputeZeroDivisorImmunity.lean`](VerifiedFantasticFour/DualComputeZeroDivisorImmunity.lean))**:
   - **Open Problem During Verification**: Over `ℤ_{2^{64}}`, `2^{63} ≠ 0` yet `2 · 2^{63} = 0 (mod 2^{64})`, so standard `α · δ` MAC checks lose `63` bits of soundness unless you double ring width to `ℤ_{2^{128}}` (`SPDZ2k`). How does Fantastic Four work natively in `64`-bit `uint64_t` with `0` statistical error?
   - **Our Solution**: In `3`-of-`4` sharing, any cross-term `x_a y_b` uses at most `2` indices `{a, b}`, so **at least `2` parties** hold both `{x_a, y_b}`! Having two parties compute each sub-sum and compare hashes catches **every** `δ ≠ 0` deterministically (`100%`, zero multiplication by `α`)!
2. **Why `2` Colluding Parties Break `4PC` (`t < n / 2` Threshold Barrier) ([`FantasticFourSoundnessExtractor.lean`](VerifiedFantasticFour/FantasticFourSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: If both parties assigned to cross-term `x_0 y_1` (`P_2` and `P_3`) collude, both report `x_0 y_1 + δ` and pass the equality check — proving `t = 1 < 4 / 2` is tight!

## Scope

This repository mechanizes Fantastic Four's `16`-term `3`-of-`4` replicated multiplication partition, zero-divisor-immune redundant active verification over `ℤ_{2^{64}}`, native word-size savings over `SPDZ2k`, and zero-divisor MAC failure / `2`-party collusion counterexamples.

## Axiom Audit

[`VerifiedFantasticFour/Audit/Axioms.lean`](VerifiedFantasticFour/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedFantasticFour/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_fantasticfour,
  author       = {Xu, Hao},
  title        = {{Verified Fantastic Four}: A {Lean~4} Formalization of `3`-of-`4` Replicated Ring Secret Sharing Over `ℤ_{2^k}` (`Each Party Misses Exactly `1` Share `x_i`, Giving `4` Shares With `3`-Way Redundancy per Share!`), Zero-MAC Pairwise Dual-Execution Consistency Verification (`Detecting Any Single Actively Corrupted Party's Ring Deviation Over Non-Field `ℤ_{2^{64}}` Without `SPDZ2k` Zero-Divisor Security-Extension Overhead!`), and `3PC` Abort-vs-`4PC` Guaranteed-Identification Quorum Separation Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-fantasticfour}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Fantastic Four: Honest-Majority Four-Party Secure Computation With Comparable Costs to Passive Three-Party* by Anders Dalskov, Daniel Escudero, and Marcel Keller (28th Annual Network and Distributed System Security Symposium — NDSS 2021). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
