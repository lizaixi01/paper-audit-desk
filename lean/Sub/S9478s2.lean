import Mathlib
import Audit.A9478
import Audit.A9478s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9478s2

open Audit.A9478 Audit.A9478s2

theorem solution : Audit.A9478.claim_2 ↔ Audit.A9478s2.claim_1 := by
  constructor
  · intro h n hn x y hx hy hdx hdy hw p hp
    have hw' : weakMajor1910 y x := by
      intro k hk
      rcases k with _ | k
      · simp [prefixSum1910]
      · exact hw (k+1) (Nat.succ_pos k) hk
    exact h n p x y hx hy (fun {i j} hij => hdx i j hij)
      (fun {i j} hij => hdy i j hij) hw' hp
  · intro h n p x y hx hy hdx hdy hw hp
    cases n with
    | zero =>
      have hxy : x = y := Subsingleton.elim _ _
      subst y
      exact ⟨le_rfl, Iff.intro (fun _ => rfl) (fun _ => rfl)⟩
    | succ n =>
      exact h (n+1) (Nat.succ_pos n) x y hx hy
        (fun _ _ hij => hdx hij) (fun _ _ hij => hdy hij)
        (fun k _ hk => hw k hk) p hp

end Sub.S9478s2
