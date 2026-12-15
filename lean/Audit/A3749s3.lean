import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3749s3

def addSet {F : Type*} [Add F] (S T : Set F) : Set F :=
  {z | ∃ s ∈ S, ∃ t ∈ T, z = s + t}

def mulSet {F : Type*} [Mul F] (S T : Set F) : Set F :=
  {z | ∃ s ∈ S, ∃ t ∈ T, z = s * t}

def diffSet {F : Type*} [Sub F] (S T : Set F) : Set F :=
  {z | ∃ s ∈ S, ∃ t ∈ T, z = s - t}

def iteratedSet {F : Type*} [Add F] [Mul F] [Sub F] (B : Set F) : Set F :=
  addSet (mulSet B (diffSet B B)) (mulSet B (diffSet B B))

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (B : Set F),
    B.Nonempty →
    ∀ (k : ℕ) (ξ : Fin k → F), 1 < k →
      Function.Surjective (fun x : Fin k → B => ∑ i, (x i : F) * ξ i) →
      Function.Surjective
        (fun x : Fin (k - 1) → iteratedSet B =>
          ∑ i : Fin k, if h : i.val < k - 1 then
            (x ⟨i.val, h⟩ : F) * ξ ⟨i.val, lt_of_lt_of_le h (Nat.sub_le k 1)⟩
          else 0)

end Audit.A3749s3
