import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2693s2

abbrev cubeVertex (n : ℕ) := Fin n → Fin 4

def templateSet : Finset (cubeVertex 3) :=
  { ![0, 0, 0], ![2, 0, 1], ![1, 2, 0], ![0, 1, 2],
    ![2, 0, 3], ![3, 2, 0], ![0, 3, 2], ![2, 2, 2] }

def blockSubstitution {k : ℕ}
    (B : Fin 4 → Finset (cubeVertex k)) :
    Finset (cubeVertex (3 * k)) :=
  templateSet.biUnion fun m =>
    Finset.univ.biUnion fun i : Fin 3 =>
      (B (m i)).image fun b =>
        fun j : Fin (3 * k) =>
          if h : j.val < k then
            b ⟨j.val, h⟩
          else if h' : j.val < k + k then
            b ⟨j.val - k, by omega⟩
          else
            b ⟨j.val - (k + k), by omega⟩

def claim_1 : Prop :=
  ∀ (k a b c d : ℕ)
    (B : Fin 4 → Finset (cubeVertex k)),
    (B 0).card = a →
    (B 1).card = b →
    (B 2).card = c →
    (B 3).card = d →
    a + c = 2 ^ k →
    b + d = 2 ^ k →
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
    (blockSubstitution B).card = a ^ 3 + 3 * a * b * c + 3 * a * c * d + c ^ 3 ∧
    (blockSubstitution B).card = 2 ^ (3 * k)

end Audit.A2693s2
