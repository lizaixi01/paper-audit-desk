import Mathlib
import Audit.A3006
import Audit.A3006s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3006s8

open Audit.A3006
open Audit.A3006s8

theorem balanced (n : ℕ) : turanTwoEdges n = n ^ 2 / 4 := by
  unfold turanTwoEdges
  by_cases he : n % 2 = 0
  · have e : n = 2 * (n / 2) := by omega
    have h : (n+1) / 2 = n / 2 := by omega
    have eq : n ^ 2 = 4 * ((n / 2) * (n / 2)) := by
      calc
        _ = (2 * (n / 2)) ^ 2 := congrArg (fun x : ℕ => x ^ 2) e
        _ = _ := by ring
    rw [h, eq]
    omega
  · have e : n = 2 * (n / 2) + 1 := by omega
    have h : (n+1) / 2 = n / 2 + 1 := by omega
    have eq : n ^ 2 = 4 * ((n / 2) * (n / 2 + 1)) + 1 := by
      calc
        _ = (2 * (n / 2) + 1) ^ 2 := congrArg (fun x : ℕ => x ^ 2) e
        _ = _ := by ring
    rw [h, eq]
    omega

theorem solution : Audit.A3006.claim_8 ↔ Audit.A3006s8.claim_1 := by
  constructor
  · intro h n k _ hk _ hn
    refine ⟨?_, balanced n⟩
    rw [balanced, pow_two]
    obtain ⟨a, b⟩ := h k (by omega)
    rcases hn with rfl | rfl
    · exact a
    · exact b
  · intro h k hk
    have bridge (n : ℕ) (hn : n = 4 * k - 2 ∨ n = 4 * k - 1) :
        gval n k = fl4 n := by
      obtain ⟨a,b⟩ := h n k (by omega) (by omega) (by omega) hn
      rw [pow_two] at b
      exact a.trans b
    exact ⟨bridge _ (.inl rfl), bridge _ (.inr rfl)⟩

end Sub.S3006s8
