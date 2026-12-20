import Audit.A5108
import Audit.A5108s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8867

open Audit.A5108 Audit.A5108s1 Finset

private theorem singlesEq {n : ℕ} (f : BooleanFn (Fin n)) : sMax f = sens27 f := by
  unfold sMax sens27
  apply sup_congr rfl
  intro w _
  unfold singles single27
  congr 1
  apply filter_congr
  intro i _
  exact ne_comm

private theorem blocksEq {n : ℕ} (f : BooleanFn (Fin n)) : bMax f = bs27 f := by
  classical
  unfold bMax bs27
  apply sup_congr rfl
  intro w _
  have eq (D : Finset (Finset (Fin n))) : packing f w D ↔ allowed27 f w D := by
    apply and_congr _ Iff.rfl
    exact forall_congr' fun B => forall_congr' fun _ => ne_comm
  unfold bAt block27
  apply le_antisymm
  · apply Finset.sup_le
    intro D _
    split
    · next h => exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ D,(eq D).mp h⟩)
    · exact Nat.zero_le _
  · apply Finset.sup_le
    intro D h
    have hp := (eq D).mpr (mem_filter.mp h).2
    exact le_trans (le_of_eq (ite_eq_left hp : (if packing f w D then D.card else 0) = D.card).symm)
      (Finset.le_sup (f := fun F => if packing f w F then F.card else 0) (mem_univ D))

theorem solution : Audit.A5108.claim_1 ↔ Audit.A5108s1.claim_1 := by
  constructor
  · intro h n hn hs
    obtain ⟨k,hk⟩ := hn
    obtain ⟨a,ha⟩ := hs
    obtain ⟨f,u,v⟩ := h n ⟨k, hk.trans (two_mul k)⟩ ⟨a, ha.trans (pow_two a)⟩
    exact ⟨f, by simpa only [blocksEq, singlesEq] using u, by simpa only [singlesEq] using v⟩
  · intro h n hn hs
    obtain ⟨k,hk⟩ := hn
    obtain ⟨a,ha⟩ := hs
    obtain ⟨f,u,v⟩ := h n ⟨k, hk.trans (two_mul k).symm⟩ ⟨a, ha.trans (pow_two a).symm⟩
    exact ⟨f, by simpa only [blocksEq, singlesEq] using u, by simpa only [singlesEq] using v⟩

end Sub.S8867
