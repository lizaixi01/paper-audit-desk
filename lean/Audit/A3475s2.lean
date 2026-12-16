import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s2

def IsPrimitiveElem (K : Type) [Field K] (q : ℕ) (ω : K) : Prop :=
  orderOf ω = q - 1

def Dsub (K : Type) [Field K] (ω : K) (l : ℕ) : Set K :=
  {y | ∃ j : ℕ, ω ^ (l * j) = y}

def CycloFun (K : Type) [Field K] (q l : ℕ) (u : K) : K → K :=
  fun x => x * ((∑ i ∈ Finset.Icc 1 (l - 1), x ^ (((q - 1) / l) * i)) + u)

def CDeltaFun (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) (c : K) : ℕ :=
  Finset.sup (Finset.univ.product Finset.univ) (fun ab =>
    (Finset.univ.filter (fun x => F (x + ab.1) - c * F x = ab.2)).card)

def claim_1 : Prop :=
  ∀ (p m q : ℕ) (_hp : Nat.Prime p) (_hm : 0 < m) (_hq : q = p ^ m)
    (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
    Nat.card K = q →
    ∀ (l : ℕ), 1 < l → l ∣ q - 1 →
    ∀ (u : K), u ≠ 1 → u ≠ (1 - (l : K)) →
    ∀ (ω : K), IsPrimitiveElem K q ω →
    ∀ (c : K), c ≠ 1 →
    (((1 - (l : K) / ((1 - c) * (u + (l : K) - 1))) ∈ Dsub K ω l ∧
      (1 + (l : K) / ((1 - c) * (u - 1))) ∈ Dsub K ω l) ∨
     ((1 + c * (l : K) / ((1 - c) * (u + (l : K) - 1))) ∈ Dsub K ω l ∧
      (1 - c * (l : K) / ((1 - c) * (u - 1))) ∈ Dsub K ω l)) →
    CDeltaFun K (CycloFun K q l u) c ≤ 2

end Audit.A3475s2
