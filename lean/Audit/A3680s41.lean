import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s41

def perpSpace (F : Type) [Field F] (n : ℕ) (L : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  Submodule.span F {w | ∀ v ∈ L, ∑ i, v i * w i = 0}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ)
    (L : Submodule F (Fin n → F)) (S : Finset (Fin n)),
    S.card = k →
    ((∀ v ∈ L, ¬ (Function.support v ⊆ (S : Set (Fin n)))) ↔
      (∃ I : Finset (Fin n), S ⊆ I ∧ I.card = n - Module.finrank F L ∧
        Function.Bijective
          (fun v : perpSpace F n L => fun i : I => (v : Fin n → F) (i : Fin n)))) ∧
    ((∀ v ∈ L, ¬ (Function.support v ⊆ (S : Set (Fin n)))) ↔
      (∀ H : Matrix (Fin (n - Module.finrank F L)) (Fin n) F,
        Submodule.span F (Set.range (fun j => H j)) = perpSpace F n L →
        LinearIndependent F (fun i : S => fun j => H j (i : Fin n))))

end Audit.A3680s41
