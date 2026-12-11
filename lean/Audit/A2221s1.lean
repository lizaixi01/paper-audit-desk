import Mathlib

set_option autoImplicit false

namespace Audit.A2221s1

def G1 : SimpleGraph (Fin 3) := ⊤

instance : DecidableRel G1.Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b))

def degG (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (v : Fin 3) : ℕ :=
  ((Finset.univ : Finset (Fin 3)).filter (fun w => G.Adj v w)).card

noncomputable def mu22 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
    (fun p : Fin 3 × Fin 3 => p.1.val < p.2.val ∧ G.Adj p.1 p.2 ∧ degG G p.1 = 2 ∧ degG G p.2 = 2)).card

def claim_1 : Prop := mu22 G1 = 2 ^ (1 - 1)

end Audit.A2221s1
