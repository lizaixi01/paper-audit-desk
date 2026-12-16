import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2807s1

def wordLT (θ : ℕ) (u v : List (Fin θ)) : Prop :=
  List.Lex (fun a b => a < b) u v

def lyndonSet (θ : ℕ) : Set (List (Fin θ)) :=
  {u | u ≠ [] ∧
    ∀ v w : List (Fin θ), v ≠ [] → w ≠ [] → v ++ w = u → wordLT θ u w}

def claim_1 : Prop :=
  ∀ (θ : ℕ) (u : List (Fin θ)),
    u ∉ Set.range (fun i : Fin θ => [i]) →
    (u ∈ lyndonSet θ ↔
      ∃ u₁ u₂ : List (Fin θ), u₁ ∈ lyndonSet θ ∧ u₂ ∈ lyndonSet θ ∧
        wordLT θ u₁ u₂ ∧ u = u₁ ++ u₂)

end Audit.A2807s1
