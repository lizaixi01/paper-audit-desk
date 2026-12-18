import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s3

def QScore {X Y : Type} [DecidableEq Y] {n : ℕ}
    (z : Fin n → X × Y) (h : X → Y) : ℝ :=
  -((Finset.univ.filter (fun i : Fin n => (z i).2 ≠ h (z i).1)).card : ℝ)

def Neighbors {X Y : Type} [DecidableEq X] [DecidableEq Y] {n : ℕ}
    (z z' : Fin n → X × Y) : Prop :=
  (Finset.univ.filter (fun i : Fin n => z i ≠ z' i)).card = 1

noncomputable def AProb {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (H : Finset (X → Y)) (ε : ℝ) (z : Fin n → X × Y) (h : X → Y) : ℝ :=
  Real.exp (ε * QScore z h / 2) /
    Finset.sum H (fun g => Real.exp (ε * QScore z g / 2))

noncomputable def AEventProb {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (H : Finset (X → Y)) (ε : ℝ) (z : Fin n → X × Y) (S : Finset (X → Y)) : ℝ :=
  Finset.sum (H.filter (fun h => h ∈ S)) (fun h => AProb H ε z h)

def claim_1 : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (n : ℕ) (H : Finset (X → Y)), H.Nonempty →
    ∀ (ε : ℝ), 0 < ε →
    ∀ (z z' : Fin n → X × Y), Neighbors z z' →
    ∀ (S : Finset (X → Y)),
      AEventProb H ε z S ≤ Real.exp ε * AEventProb H ε z' S

end Audit.A3766s3
