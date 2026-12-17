import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4197s9

open scoped Classical

noncomputable def polyOfVec {p : ℕ} (c : Fin (3 * p) → ZMod p) : Polynomial (ZMod p) :=
  ∑ i : Fin (3 * p), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

noncomputable def genPoly {p : ℕ} (ω : ZMod p) (r1 r2 r3 : ℕ) : Polynomial (ZMod p) :=
  (Polynomial.X - 1) ^ r1 * (Polynomial.X - Polynomial.C ω) ^ r2 *
    (Polynomial.X - Polynomial.C (ω ^ 2)) ^ r3

def inCode3p {p : ℕ} (ω : ZMod p) (r1 r2 r3 : ℕ) (c : Fin (3 * p) → ZMod p) : Prop :=
  genPoly ω r1 r2 r3 ∣ polyOfVec c

noncomputable def pairWeight {p : ℕ} (hp : 0 < 3 * p) (c : Fin (3 * p) → ZMod p) : ℕ :=
  haveI : NeZero (3 * p) := ⟨Nat.ne_of_gt hp⟩
  (Finset.univ.filter (fun i : Fin (3 * p) => c i ≠ 0 ∨ c (i + 1) ≠ 0)).card

def minPairDistIs (p : ℕ) (hp : 0 < 3 * p) (ω : ZMod p) (r1 r2 r3 d : ℕ) : Prop :=
  (∃ c : Fin (3 * p) → ZMod p, inCode3p ω r1 r2 r3 c ∧ c ≠ 0 ∧ pairWeight hp c = d) ∧
  (∀ c : Fin (3 * p) → ZMod p, inCode3p ω r1 r2 r3 c → c ≠ 0 → d ≤ pairWeight hp c)
def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p) (ω : ZMod p), IsPrimitiveRoot ω 3 →
    have hpos : 0 < 3 * p := Nat.mul_pos (by decide) hp.pos
    (∀ r2 : ℕ, 2 ≤ r2 → r2 ≤ p - 1 → minPairDistIs p hpos ω 0 r2 0 4) ∧
    minPairDistIs p hpos ω 2 1 0 5 ∧
    (∀ r1 r2 : ℕ, 1 ≤ r1 → r1 ≤ p - 1 → 1 ≤ r2 → r2 ≤ p - 1 → 4 ≤ r1 + r2 →
      minPairDistIs p hpos ω r1 r2 0 6) ∧
    (∀ r2 r3 : ℕ, r3 ≤ r2 → r2 ≤ 2 → 2 ≤ r2 + r3 → r2 + r3 ≤ 4 →
      minPairDistIs p hpos ω 2 r2 r3 6)

end Audit.A4197s9
