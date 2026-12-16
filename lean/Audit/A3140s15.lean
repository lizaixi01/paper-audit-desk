import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s15

open Classical

noncomputable def trc {F : Type} [CommRing F] (x : F) : F :=
  ∑ i : Fin 5, x ^ (3 ^ (i : ℕ))

noncomputable def Qg {F : Type} [Field F] (x : F) : F :=
  trc ((2 : F) * x ^ 2 + (2 : F) * x ^ 10 + x ^ 82)

noncomputable def DQset {F : Type} [Field F] : Set F :=
  {x : F | x ≠ 0 ∧ Qg x = 0}

noncomputable def wtq {F : Type} [Field F] [Fintype F] (b : F) : ℕ :=
  ({d : F | d ∈ (DQset : Set F) ∧ trc (b * d) ≠ 0} : Set F).ncard

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 243 →
    (DQset : Set F).ncard = 80 ∧
    (∀ b c : F, b ≠ c → ∃ d : F, d ∈ (DQset : Set F) ∧ trc (b * d) ≠ trc (c * d)) ∧
    (∀ b : F, wtq b ∈ ({0, 48, 54, 60} : Finset ℕ)) ∧
    ({b : F | wtq b = 48} : Set F).ncard = 90 ∧
    ({b : F | wtq b = 54} : Set F).ncard = 80 ∧
    ({b : F | wtq b = 60} : Set F).ncard = 72 ∧
    ({b : F | wtq b = 0} : Set F).ncard = 1

end Audit.A3140s15
