import Mathlib
import Audit.A5117
import Audit.A5117s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6169

open Audit

private def relabel {V W : Type} (e : V ≃ W) :
    {G : SimpleGraph V // G.IsTree} ≃ {H : SimpleGraph W // H.IsTree} where
  toFun G := ⟨G.val.comap e.symm,
    (SimpleGraph.Iso.isTree_iff (show G.val.comap e.symm ≃g G.val from
      ⟨e.symm, Iff.rfl⟩)).mpr G.property⟩
  invFun H := ⟨H.val.comap e,
    (SimpleGraph.Iso.isTree_iff (show H.val.comap e ≃g H.val from
      ⟨e, Iff.rfl⟩)).mpr H.property⟩
  left_inv G := by apply Subtype.ext; ext; simp
  right_inv H := by apply Subtype.ext; ext; simp

theorem solution : A5117.claim_14 ↔ A5117s14.claim_1 := by
  classical
  have bridge (k : ℕ) :
      ((Nat.card {G : SimpleGraph (Option (Fin k)) // G.IsTree} : ℂ) =
        ((k : ℂ)+1)^((k : ℤ)-1)) ↔
      Fintype.card {G : SimpleGraph (Fin (k+1)) // G.IsTree} = (k+1)^((k+1)-2) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (relabel (finSuccEquiv k).symm)]
    cases k with
    | zero => norm_num
    | succ k =>
      rw [show ((↑(k+1) : ℤ)-1) = (k : ℤ) by omega, zpow_natCast]
      exact_mod_cast (Iff.rfl : (_ = _) ↔ (_ = _))
  constructor
  · rintro h (_ | k) hk
    · omega
    exact (bridge k).mp (h k)
  · exact fun h k => (bridge k).mpr (h (k+1) (by omega))

end Sub.S6169
