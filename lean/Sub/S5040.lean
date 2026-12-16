import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic
import Audit.A4985
import Audit.A4985s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5040

open Audit.A4985

theorem localLaws {L : Type} [PartialOrder L] (A : Set L) {e : L} {u : Bin L}
    (he : e ∈ A) : Neutral A e u ↔ Audit.A4985s1.laws (fun x => x ∈ A) e u := by
  constructor
  · intro h
    refine ⟨fun x y i j => h.mul x i y j, fun x y i j => h.comm x i y j,
      fun x y z i j k => h.assoc x i y j z k, ?_, ?_⟩
    · intro x y z i j k le
      exact ⟨(h.comm x i z k).trans_le ((h.inc z k x i y j le).trans_eq (h.comm z k y j)),
        h.inc z k x i y j le⟩
    · exact fun x i => ⟨h.unit x i,(h.comm x i e he).trans (h.unit x i)⟩
  · rintro ⟨c,d,a,m,t⟩
    exact ⟨⟨⟨fun x i y j => c x y i j, fun x i y j => d x y i j,
      fun x i y j z k => a x y z i j k⟩, fun x i y j z k l => (m y z x j k i l).2⟩,
      he, fun x i => (t x i).1⟩

theorem solution : Audit.A4985.claim_1 ↔ Audit.A4985s1.claim_1 := by
  constructor
  · intro h L _ _ e u a b t
    have m : middle e := ⟨lt_of_le_of_ne bot_le (Ne.symm a),lt_of_le_of_ne le_top b⟩
    have p := h L e m u ((localLaws Set.univ (e := e) (u := u) trivial).mpr t)
    exact ⟨(localLaws (Low e) le_rfl).mp p.1, (localLaws (High e) le_rfl).mp p.2⟩
  · intro h L _ _ e m u t
    have p := h L e u m.1.ne' m.2.ne ((localLaws Set.univ trivial).mp t)
    exact ⟨(localLaws (Low e) le_rfl).mpr p.1, (localLaws (High e) le_rfl).mpr p.2⟩

end Sub.S5040
