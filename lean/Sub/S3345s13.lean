import Mathlib
import Audit.A3345
import Audit.A3345s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3345s13

theorem solution : Audit.A3345.claim_13 ↔ Audit.A3345s13.claim_1 := by
  constructor
  · intro H n hn
    obtain ⟨a,b,c,d,h⟩ := H n.toNat (by omega)
    refine ⟨a,b,c,d,?_⟩
    have e : (n.toNat : ℤ) = n := by omega
    rw [← e]
    exact_mod_cast h
  · intro H n hn
    obtain ⟨a,b,c,d,h⟩ := H n (by omega)
    refine ⟨a.natAbs,b.natAbs,c.natAbs,d.natAbs,?_⟩
    have ha (x : ℤ) : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by
      rw [Int.natCast_natAbs, sq_abs]
    have hh : (a.natAbs : ℤ)^2 + (b.natAbs : ℤ)^2 + (c.natAbs : ℤ)^2 + (d.natAbs : ℤ)^2 = (n : ℤ) := by
      simp only [ha]
      exact h
    exact_mod_cast hh

end Sub.S3345s13
