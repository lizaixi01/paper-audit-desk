import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s18

def tightBoundValue (c U_min U_max g : ℤ) : ℤ :=
  if -c ≤ U_min then c + U_min
  else if -c ≥ U_max then c + U_max
  else Int.natAbs ((-c - U_min) % g)

def claim_1 : Prop :=
  ∀ (N m k : ℕ), 2 * m ≤ N → k < N →
  ∀ (c_k U_min U_max : ℤ),
  let g_k : ℤ := if k ≤ m then 4 else 2
  U_min ≤ U_max →
  g_k ∣ (U_max - U_min) →
  (let S : Set ℤ := {u | ∃ j : ℕ, u = U_min + j * g_k ∧ U_min + j * g_k ≤ U_max}
   sInf (Set.image (fun u => Int.natAbs (c_k + u)) S) = tightBoundValue c_k U_min U_max g_k)

end Audit.A3489s18
