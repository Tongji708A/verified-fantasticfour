import Mathlib.Tactic.Ring

namespace VerifiedFantasticFour.FourPartyReplicatedPartition

/-!
Fantastic Four (Dalskov, Escudero & Keller, NDSS 2021): the `16`-term `3`-of-`4`
replicated multiplication dual-ownership partition.

Each party `Pi` holds every share index except `i`. Cross-terms are grouped into
four blocks so that each block uses at most two index families, and therefore at
least two parties hold every variable appearing in that block:

* `block01` uses `{0, 1}`, held by both `P2` and `P3`.
* `block12` uses `{1, 2}`, held by both `P0` and `P3`.
* `block23` uses `{2, 3}`, held by both `P0` and `P1`.
* `blockCross` splits into `{0, 3}` (held by `P1` and `P2`), `{0, 2}` (held by
  `P1` and `P3`), and `{1, 3}` (held by `P0` and `P2`).
-/

variable {R : Type*} [CommRing R]

/-- Terms on index family `{0, 1}`: `x0*y0 + x0*y1 + x1*y0`. -/
def block01 (x0 x1 y0 y1 : R) : R :=
  x0 * y0 + x0 * y1 + x1 * y0

/-- Terms on index family `{1, 2}`: `x1*y1 + x1*y2 + x2*y1`. -/
def block12 (x1 x2 y1 y2 : R) : R :=
  x1 * y1 + x1 * y2 + x2 * y1

/-- Terms on index family `{2, 3}`: `x2*y2 + x2*y3 + x3*y2`. -/
def block23 (x2 x3 y2 y3 : R) : R :=
  x2 * y2 + x2 * y3 + x3 * y2

/-- Remaining cross-terms, each using a two-index family held by two parties. -/
def blockCross (x0 x1 x2 x3 y0 y1 y2 y3 : R) : R :=
  (x3 * y3 + x0 * y3 + x3 * y0) + (x0 * y2 + x2 * y0) + (x1 * y3 + x3 * y1)

/-- The product of the additive share expansions is the sum of all sixteen
cross terms. -/
theorem product_expands_to_sixteen_cross_terms :
    ∀ x0 x1 x2 x3 y0 y1 y2 y3 : R,
      (x0 + x1 + x2 + x3) * (y0 + y1 + y2 + y3) =
        x0 * y0 + x0 * y1 + x0 * y2 + x0 * y3 +
        x1 * y0 + x1 * y1 + x1 * y2 + x1 * y3 +
        x2 * y0 + x2 * y1 + x2 * y2 + x2 * y3 +
        x3 * y0 + x3 * y1 + x3 * y2 + x3 * y3 := by
  intros
  ring

/-- The four dually owned blocks are exactly the sixteen cross terms. -/
theorem blocks_sum_eq_sixteen_cross_terms :
    ∀ x0 x1 x2 x3 y0 y1 y2 y3 : R,
      block01 x0 x1 y0 y1 +
        block12 x1 x2 y1 y2 +
        block23 x2 x3 y2 y3 +
        blockCross x0 x1 x2 x3 y0 y1 y2 y3 =
        x0 * y0 + x0 * y1 + x0 * y2 + x0 * y3 +
        x1 * y0 + x1 * y1 + x1 * y2 + x1 * y3 +
        x2 * y0 + x2 * y1 + x2 * y2 + x2 * y3 +
        x3 * y0 + x3 * y1 + x3 * y2 + x3 * y3 := by
  intros
  unfold block01 block12 block23 blockCross
  ring

/-- The product of the two additive share expansions equals the sum of the four
dually owned two-index blocks. -/
theorem sixteen_cross_terms_partition_into_dually_owned_two_index_subblocks :
    ∀ x0 x1 x2 x3 y0 y1 y2 y3 : R,
      (x0 + x1 + x2 + x3) * (y0 + y1 + y2 + y3) =
        block01 x0 x1 y0 y1 +
        block12 x1 x2 y1 y2 +
        block23 x2 x3 y2 y3 +
        blockCross x0 x1 x2 x3 y0 y1 y2 y3 := by
  intros
  unfold block01 block12 block23 blockCross
  ring

end VerifiedFantasticFour.FourPartyReplicatedPartition
