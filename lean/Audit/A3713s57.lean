import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s57

open Finset

def dot {F : Type} [CommRing F] {k : ℕ} (a v : Fin k → F) : F :=
  ∑ i, a i * v i

def supp {F : Type} [Field F] [DecidableEq F] {k : ℕ} (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun x => v x ≠ 0)

-- The set of points {c_1, …, c_n} spans the whole space (code has k information symbols)
def fullRank {F : Type} [Field F] {n k : ℕ} (c : Fin n → (Fin k → F)) : Prop :=
  ∀ a : Fin k → F, a ≠ 0 → ∃ i : Fin n, dot a (c i) ≠ 0

-- Distance condition (Fact 1): every hyperplane through the origin misses at least d points
def distProp {F : Type} [Field F] {n k : ℕ} (c : Fin n → (Fin k → F)) (d : ℕ) : Prop :=
  ∀ a : Fin k → F, a ≠ 0 → {i : Fin n | dot a (c i) = 0}.ncard ≤ n - d

-- loc(c_i) ≤ r : c_i is a linear combination of r points of C
def locLE {F : Type} [Field F] {n k : ℕ} (c : Fin n → (Fin k → F)) (i : Fin n) (r : ℕ) : Prop :=
  ∃ (R : Finset (Fin n)) (lam : Fin n → F),
    R.card = r ∧ c i = ∑ j ∈ R, lam j • c j

-- Information locality r : some full-rank subset I of C with loc ≤ r for all of I
def infoLoc {F : Type} [Field F] {n k : ℕ} (c : Fin n → (Fin k → F)) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n),
    (∀ a : Fin k → F, a ≠ 0 → ∃ i, i ∈ I ∧ dot a (c i) ≠ 0) ∧
    ∀ i ∈ I, locLE c i r

-- Systematic : the points include the standard basis e_1, …, e_k
def systematic {F : Type} [Field F] {n k : ℕ} (c : Fin n → (Fin k → F)) : Prop :=
  ∀ j : Fin k, ∃ i : Fin n, c i = Pi.single j 1

-- Canonical code (the strong structural statement of Theorem Canonical):
-- C = I ⊔ C' ⊔ C'' with I = {e_1, …, e_k}, C' consists of k/r vectors of weight r
-- with disjoint supports partitioning [k], and C'' consists of d-2 vectors of weight k
def canonical {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (c : Fin n → (Fin k → F)) (d r : ℕ) : Prop :=
  ∃ (I C1 C2 : Finset (Fin n)),
    I ∪ C1 ∪ C2 = Finset.univ ∧
    (∀ i, i ∈ I → i ∉ C1 ∧ i ∉ C2) ∧
    (∀ i, i ∈ C1 → i ∉ C2) ∧
    I.card = k ∧
    (∀ j : Fin k, ∃ i, i ∈ I ∧ c i = Pi.single j 1) ∧
    C1.card = k / r ∧
    (∀ i, i ∈ C1 → (supp (c i)).card = r) ∧
    (∀ i, i ∈ C1 → ∀ i', i' ∈ C1 → i ≠ i' → Disjoint (supp (c i)) (supp (c i'))) ∧
    (∀ p : Fin k, ∃ i, i ∈ C1 ∧ p ∈ supp (c i)) ∧
    C2.card = d - 2 ∧
    (∀ i, i ∈ C2 → (supp (c i)).card = k)

-- The printed claim (Introduction, Our results): the condition r < d + 3 is in fact
-- necessary for such a strong statement to hold, i.e. if every systematic
-- [n, k, d]_q code with information locality r (with r ∣ k, r < k,
-- n = k + k/r + d - 2) is canonical, then r < d + 3.
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k d r : ℕ),
    0 < k → 0 < r → 2 ≤ d →
    r ∣ k → r < k →
    n = k + k / r + d - 2 →
    (∀ c : Fin n → (Fin k → F),
        fullRank c → distProp c d → systematic c → infoLoc c r →
        canonical c d r) →
    r < d + 3

end Audit.A3713s57
