import Audit.A4346
import Audit.A4346s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6606

open Audit.A4346

theorem solution : Audit.A4346.claim_3 ↔ Audit.A4346s3.claim_1 := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    intro n hn F hu hs
    by_cases he : F = Finset.univ
    · subst F
      let i : Fin n := ⟨0,hn⟩
      refine ⟨i,?_⟩
      have hb : (Finset.univ.filter fun A : Finset (Fin n) => i ∉ A).card ≤
          (Finset.univ.filter fun A : Finset (Fin n) => i ∈ A).card := by
        apply Finset.card_le_card_of_injOn (fun A => insert i A)
        · intro A _
          simp
        · intro A ha B hb hab
          have ha' : i ∉ A := (Finset.mem_filter.mp ha).2
          have hb' : i ∉ B := (Finset.mem_filter.mp hb).2
          simpa [ha',hb'] using congrArg (fun S : Finset (Fin n) => S.erase i) hab
      have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Fam n)) (fun A => i ∈ A)
      change (Finset.univ : Fam n).card ≤ 2 * (Finset.univ.filter fun A : Finset (Fin n) => i ∈ A).card
      rw [two_mul, ← ht]
      exact Nat.add_le_add_left hb _
    · exact h n hn F (Finset.ssubset_univ_iff.mpr he) hu hs
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun n hn F _ hu hs => h n hn F hu hs⟩

end Sub.S6606
