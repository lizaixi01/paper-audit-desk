import Mathlib
import Audit.A2498
import Audit.A2498s6

set_option autoImplicit false

namespace Sub.S2498s6

theorem solution : Audit.A2498.claim_6 ↔ Audit.A2498s6.claim_1 := by
  have keyNat : ∀ q m x k : ℕ, Audit.A2498s6.LloydPsi (q : ℤ) (k : ℤ) (x : ℤ) (m : ℤ) = Audit.A2498.lloyd q k x m := by
    intro q m x k
    unfold Audit.A2498s6.LloydPsi Audit.A2498.lloyd
    simp only [Int.toNat_natCast]
    apply Finset.sum_congr rfl
    intro t ht
    unfold Audit.A2498s6.Krawtchouk Audit.A2498.krawtchouk
    simp only [Int.toNat_natCast]
    apply Finset.sum_congr rfl
    intro j hj
    have hsub : ((m : ℤ) - (x : ℤ)).toNat = m - x := by omega
    unfold Audit.A2498s6.binomZ
    simp [hsub]
  have keyBin : ∀ m k : ℕ, Audit.A2498s6.binomZ ((m : ℤ) - 1) (k : ℤ) = (Nat.choose (m - 1) k : ℤ) := by
    intro m k
    have h1 : ((m : ℤ) - 1).toNat = m - 1 := by omega
    unfold Audit.A2498s6.binomZ
    simp [h1]
  constructor
  · intro h q m x k hq hm hx1 hx2 hk1 hk2
    have eqq : ((q.toNat : ℕ) : ℤ) = q := by omega
    have eqm : ((m.toNat : ℕ) : ℤ) = m := by omega
    have eqx : ((x.toNat : ℕ) : ℤ) = x := by omega
    have eqk : ((k.toNat : ℕ) : ℤ) = k := by omega
    have hnat := h q.toNat m.toNat x.toNat k.toNat (by omega) (by omega) (by omega) (by omega) (by omega)
    have hL := keyNat q.toNat m.toNat x.toNat k.toNat
    rw [eqq, eqm, eqx, eqk] at hL
    have hB := keyBin m.toNat k.toNat
    rw [eqm, eqk] at hB
    rw [eqq] at hnat
    rw [hL, hB]
    exact hnat
  · intro h q m x k hq hx1 hx2 hk1 hk2
    have hI := h (q : ℤ) (m : ℤ) (x : ℤ) (k : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [keyNat q m x k, keyBin m k] at hI
    simp only [Int.toNat_natCast] at hI
    exact hI

end Sub.S2498s6
