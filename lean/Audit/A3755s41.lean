import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s41

def IsKCore (q n k : ℕ) (L : Submodule (ZMod q) (Fin n → ZMod q))
    (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ v ∈ L, ¬ ((Finset.univ.filter (fun i => v i ≠ 0)) ⊆ S)

def claim_1 : Prop :=
  ∀ (q n k : ℕ) (hq : 0 < q) (hn : 0 < n)
    (L : Submodule (ZMod q) (Fin n → ZMod q)) (S : Finset (Fin n)),
    IsKCore q n k L S ↔
      ∃ (T : Finset (Fin n)), S ⊆ T ∧ T.card = k ∧
        LinearIndependent (ZMod q)
          (fun i : T => (Pi.single (i : Fin n) (1 : ZMod q) : Fin n → ZMod q))

end Audit.A3755s41
