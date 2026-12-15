import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s2

def IsCapSet (N : ℕ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b ∧ b = c

noncomputable def density (N : ℕ) (A : Finset (Fin N → ZMod 3)) : ℝ :=
  (A.card : ℝ) / (3 : ℝ) ^ N

open Classical in
noncomputable def HasNoStrongIncrements (N : ℕ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    ((N - Module.finrank (ZMod 3) V : ℕ) : ℝ) ≤ (N : ℝ) / 2 →
    ((A.filter (fun x => x ∈ V)).card : ℝ) / (3 : ℝ) ^ (Module.finrank (ZMod 3) V)
      ≤ density N A
        + 20 * ((N - Module.finrank (ZMod 3) V : ℕ) : ℝ) * density N A / (N : ℝ)

def claim_1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ,
    ∀ N : ℕ, 1 ≤ N →
    ∀ A : Finset (Fin N → ZMod 3),
      IsCapSet N A → HasNoStrongIncrements N A →
      (A.card : ℝ) / (3 : ℝ) ^ N ≤ C / ((N : ℝ) ^ (1 + ε))

end Audit.A3490s2
