import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3515s8

noncomputable def indepCount (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (M : Finset V) (i : ℕ) : ℕ :=
  Nat.card { S : Finset V // S ⊆ M ∧ S.card = i ∧
    LinearIndependent K (fun x : { v : V // v ∈ S } => x.1) }

abbrev fanoSpace : Type := Fin 3 → ZMod 2

def fanoSet : Finset fanoSpace :=
  Finset.univ.filter (fun v => v ≠ 0)

noncomputable def claim_1 : Prop :=
  indepCount (ZMod 2) fanoSet 0 = 1 ∧
  indepCount (ZMod 2) fanoSet 1 = 7 ∧
  indepCount (ZMod 2) fanoSet 2 = 21 ∧
  indepCount (ZMod 2) fanoSet 3 = 28

end Audit.A3515s8
