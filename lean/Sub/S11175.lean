import Audit.A11128
import Audit.A11128s1
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11175

theorem evenBridge161 {n t : ℕ} (A : Finset (Finset (Fin n))) (ht : 1 ≤ t) :
    Audit.A11128.evenAt A t ↔ Audit.A11128s1.evenAt A t :=
  ⟨fun h S hs _ e => h S hs e, fun h S hs e =>
    h S hs (Finset.card_pos.mp (by omega)) e⟩

theorem gap161 {k : ℕ} (hk : 2 ≤ k) : k+2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; omega

theorem clear161 {k : ℕ} (hk : 2 ≤ k) (a n : ℕ) :
    a * 2^(2^k-k-2) ≤ 2^(n/2) ↔ a * 2^(2^k) ≤ 2^(n/2+k+2) := by
  have z : 0 < (2:ℕ)^(k+2) := Nat.pow_pos (by decide)
  rw [← Nat.mul_le_mul_right_iff z, mul_assoc, ← pow_add, ← pow_add]
  have h := gap161 hk
  rw [show 2^k-k-2+(k+2) = 2^k by omega, add_assoc (n/2) k 2]

theorem solution : Audit.A11128.claim_1 ↔ Audit.A11128s1.claim_1 := by
  constructor
  · intro h n k A hk H h'
    exact (clear161 hk A.card n).mp (h n k hk A
      (fun t l u => (evenBridge161 A l).mpr (H t l u))
      (fun a => h' ((evenBridge161 A (by omega : 1 ≤ k+1)).mp a)))
  · intro h n k hk A H h'
    exact (clear161 hk A.card n).mpr (h n k A hk
      (fun t l u => (evenBridge161 A l).mp (H t l u))
      (fun a => h' ((evenBridge161 A (by omega : 1 ≤ k+1)).mpr a)))

end Sub.S11175
