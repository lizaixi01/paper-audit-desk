import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s67

abbrev pathAdj (m : Nat) (i j : Fin m) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

abbrev isNeg (b : Bool) : Prop :=
  b = true

abbrev pathNeg (m : Nat) (s : Nat → Bool) (i j : Fin m) : Prop :=
  pathAdj m i j ∧ isNeg (s (min i.val j.val))

def pathNegCount (m : Nat) (s : Nat → Bool) : Nat :=
  ((Finset.range (m - 1)).filter (fun k => isNeg (s k))).card

abbrev gridNeg (m n : Nat) (s1 s2 : Nat → Bool) (u v : Fin m × Fin n) : Prop :=
  (u.2 = v.2 ∧ pathNeg m s1 u.1 v.1) ∨
    (u.1 = v.1 ∧ pathNeg n s2 u.2 v.2)

abbrev gridBefore {m n : Nat} (u v : Fin m × Fin n) : Prop :=
  u.1.val < v.1.val ∨ (u.1.val = v.1.val ∧ u.2.val < v.2.val)

def gridNegEdgeCount (m n : Nat) (s1 s2 : Nat → Bool) : Nat :=
  (Finset.univ.filter (fun uv : (Fin m × Fin n) × (Fin m × Fin n) =>
    gridBefore uv.1 uv.2 ∧ gridNeg m n s1 s2 uv.1 uv.2)).card

def claim_1 : Prop :=
  ∀ (m n r1 r2 : Nat) (s1 s2 : Nat → Bool),
    1 ≤ m → 1 ≤ n → r1 ≤ m - 1 → r2 ≤ n - 1 →
    pathNegCount m s1 = r1 → pathNegCount n s2 = r2 →
    gridNegEdgeCount m n s1 s2 = n * r1 + m * r2

end Audit.A3636s67
