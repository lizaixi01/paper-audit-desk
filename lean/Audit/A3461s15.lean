import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s15

def cubeVertex (n : ℕ) := Fin n → Bool

def cubeAdj {n : ℕ} (u v : cubeVertex n) : Prop :=
  ∃ i : Fin n, u i ≠ v i ∧ ∀ j : Fin n, j ≠ i → u j = v j

def cubeDominating {n : ℕ} (S : Finset (cubeVertex n)) : Prop :=
  ∀ v : cubeVertex n, v ∈ S ∨ ∃ u ∈ S, cubeAdj u v

noncomputable def cubeDominationNumber (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset (cubeVertex n), S.card = m ∧ cubeDominating S}

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    cubeDominationNumber (2 ^ k - 1) = 2 ^ (2 ^ k - k - 1) ∧
    cubeDominationNumber (2 ^ k) = 2 ^ (2 ^ k - k)

end Audit.A3461s15
