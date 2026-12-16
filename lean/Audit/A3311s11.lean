import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3311s11

noncomputable def WalkCount (S : Finset (ℤ × ℤ)) (i j n : ℕ) : ℕ :=
  Nat.card { p : Fin (n + 1) → ℤ × ℤ //
    p 0 = (0, 0) ∧
    (∀ k : Fin n, p k.succ - p k.castSucc ∈ S) ∧
    (∀ k, 0 ≤ (p k).1 ∧ 0 ≤ (p k).2) ∧
    p (Fin.last n) = ((i : ℤ), (j : ℤ)) }

noncomputable def ExcursionCount (S : Finset (ℤ × ℤ)) (n : ℕ) : ℕ :=
  WalkCount S 0 0 n

noncomputable def GcdEq (S : Finset (ℤ × ℤ)) (i j d : ℕ) : Prop :=
  (∀ n, WalkCount S i j n ≠ 0 → d ∣ n) ∧
  (∀ d' : ℕ, (∀ n, WalkCount S i j n ≠ 0 → d' ∣ n) → d' ∣ d)

def SmallStepSet (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S,
    (p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1) ∧
    (p.2 = -1 ∨ p.2 = 0 ∨ p.2 = 1)

def NotContainedInHalfPlane (S : Finset (ℤ × ℤ)) : Prop :=
  ¬ ∃ u v : ℤ, (u, v) ≠ (0, 0) ∧ ∀ p ∈ S, 0 ≤ u * p.1 + v * p.2

noncomputable def Nondegenerate (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ i j : ℕ, ∃ n : ℕ, WalkCount S i j n ≠ 0

noncomputable def Aperiodic (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ i j : ℕ,
    (∃ n : ℕ, WalkCount S i j n ≠ 0) ∧ GcdEq S i j 1

def Periodic (S : Finset (ℤ × ℤ)) : Prop :=
  ¬ Aperiodic S

def claim_1 : Prop :=
  ∀ S : Finset (ℤ × ℤ),
    SmallStepSet S →
    NotContainedInHalfPlane S →
    Nondegenerate S →
    Periodic S →
    (∀ i j : ℕ, GcdEq S i j 2) ∧
    (∀ n : ℕ, ExcursionCount S (2 * n + 1) = 0)

end Audit.A3311s11
