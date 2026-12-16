import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s22

def rootedIn {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) (A : Finset (Fin n)) : Prop :=
  i ∈ A ∧ ∀ B : Finset (Fin n), i ∈ B → B ⊆ A → B ∈ F

def simplyRooted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∃ i ∈ A, rootedIn F i A

def uniquelyRooted {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  ∃ i ∈ A, rootedIn F i A ∧ ∀ j ∈ A, rootedIn F j A → j = i

def zeroFin {n : ℕ} (hn : 1 ≤ n) : Fin n := ⟨0, by omega⟩

def withoutZero {n : ℕ} (hn : 1 ≤ n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun A => zeroFin hn ∉ A)

def claim_1 : Prop := by
  classical
  exact ∀ (n : ℕ) (hn : 1 ≤ n),
    simplyRooted (withoutZero hn) ∧
      ((withoutZero hn).filter (uniquelyRooted (withoutZero hn))).card = 2 ^ (n - 1)

end Audit.A4346s22
