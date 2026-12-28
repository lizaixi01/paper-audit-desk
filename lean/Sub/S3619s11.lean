import Mathlib
import Audit.A3619
import Audit.A3619s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s11

open Audit.A3619s11

theorem solution : Audit.A3619.claim_11 ↔ Audit.A3619s11.claim_1 := by
  constructor
  · intro h m n _ _ X hX _ a hn hr hc x _ _ z hz k
    exact h n m X (fun i => (hX i).1) (fun i => (hX i).2.1) (fun i => (hX i).2.2)
      a x (claimWeightedSum a x) (fun _ _ => rfl) hn hr hc z (Set.mem_iInter.mp hz) k
  · intro h n m X ne cl cv a x w defw hn hr hc z hz k
    by_cases hm : m = 0
    · subst m
      simp
    by_cases hd : n = 0
    · subst n
      simp [Subsingleton.elim (w k) (x k)]
    let Y : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun _ => Set.univ
    let b := fun (_ : ℕ) => a k
    let t : ℕ → Fin m → EuclideanSpace ℝ (Fin n) :=
      Nat.rec (x k) (fun _ v i => ∑ j, a k i j • v j)
    have mem : z ∈ ⋂ i, Y i := Set.mem_iInter.mpr fun _ => trivial
    have step (r i) : claimIsNearest (Y i) (claimWeightedSum b t r i) (t (r+1) i) := by
      refine ⟨trivial,fun q _ => ?_⟩
      change ‖t (r+1) i - t (r+1) i‖ ≤ _
      simp
    have eq : w k = claimWeightedSum b t 0 := funext (defw k)
    rw [eq]
    exact h m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hd) Y
      (fun _ => ⟨Set.univ_nonempty,isClosed_univ,convex_univ⟩) ⟨z,mem⟩
      b (fun _ => hn k) (fun _ => hr k) (fun _ => hc k) t (fun _ => trivial) step z mem 0

end Sub.S3619s11
