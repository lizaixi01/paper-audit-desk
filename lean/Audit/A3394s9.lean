import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s9

def betaCount {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (b : K) : Nat :=
  Finset.card (Finset.univ.filter (fun xy : K × K =>
    F xy.1 - F xy.2 = b ∧ F (xy.1 + 1) - F (xy.2 + 1) = b))

def nuCount {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (i : Nat) : Nat :=
  Finset.card (Finset.univ.filter (fun b : K => b ≠ 0 ∧ betaCount F b = i))

def boomerangSpectrum {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : K → K) :
    Finset (Nat × Nat) :=
  ((Finset.range (Fintype.card (K × K) + 1)).filter (fun i => nuCount F i ≠ 0)).image
    (fun i => (i, nuCount F i))

def claim_1 : Prop :=
  ∀ (p m k : Nat) (K : Type*) [Field K] [Fintype K] [DecidableEq K],
    p.Prime →
    p ≠ 2 →
    m > 0 →
    k > 0 →
    Nat.gcd k (p ^ m + 1) = 1 →
    Fintype.card K = p ^ (2 * m) →
    let q := p ^ m
    let F : K → K := fun x => x ^ (k * (q - 1))
    (q % 3 = 2 →
      boomerangSpectrum F =
        {(0, (q ^ 2 - 1) / 2 + 2 * q - 6), (2, (q ^ 2 - 1) / 2 - 2 * q + 6)} ∧
      nuCount F 0 = (q ^ 2 - 1) / 2 + 2 * q - 6 ∧
      nuCount F 2 = (q ^ 2 - 1) / 2 - 2 * q + 6 ∧
      ∀ i : Nat, i ≠ 0 → i ≠ 2 → nuCount F i = 0) ∧
    (q % 3 ≠ 2 →
      boomerangSpectrum F =
        {(0, (q ^ 2 - 1) / 2 + 2 * (q - 1)), (2, (q ^ 2 - 1) / 2 - 2 * (q - 1))} ∧
      nuCount F 0 = (q ^ 2 - 1) / 2 + 2 * (q - 1) ∧
      nuCount F 2 = (q ^ 2 - 1) / 2 - 2 * (q - 1) ∧
      ∀ i : Nat, i ≠ 0 → i ≠ 2 → nuCount F i = 0)

end Audit.A3394s9
