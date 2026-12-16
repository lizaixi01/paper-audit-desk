import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s6

def coverB (n c i : ℕ) : ℕ :=
  match i with
  | 0 => n - 1
  | 1 => c
  | 2 => 1
  | _ => 0

def coverC (n c i : ℕ) : ℕ :=
  match i with
  | 0 => 0
  | 1 => 1
  | 2 => c
  | _ => n - 1

def coverDelta (n c : ℕ) : ℤ :=
  (n : ℤ) - 2 * (c : ℤ) - 2

open Classical in
def IsDistanceRegularCoverKn {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) (n c : ℕ) : Prop :=
  (∃ lab : V → Fin n,
    Function.Surjective lab ∧
    (∀ a : Fin n, (Finset.univ.filter (fun v => lab v = a)).card = 2) ∧
    (∀ u v : V, lab u = lab v → ¬ X.Adj u v) ∧
    (∀ a b : Fin n, a ≠ b → ∀ u : V, lab u = a →
      ∃! v : V, lab v = b ∧ X.Adj u v)) ∧
  X.Connected ∧
  (∃ u v : V, X.dist u v = 3) ∧
  (∀ u v : V, ∀ i : ℕ, X.dist u v = i →
    (Finset.univ.filter (fun w => X.Adj v w ∧ (X.dist u w : ℤ) = (i : ℤ) - 1)).card = coverC n c i ∧
    (Finset.univ.filter (fun w => X.Adj v w ∧ (X.dist u w : ℤ) = (i : ℤ) + 1)).card = coverB n c i)

open Classical in
noncomputable def graphAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) : Matrix V V ℂ :=
  Matrix.of (fun u v => if X.Adj u v then (1 : ℂ) else 0)

open Classical in
noncomputable def quantumWalk {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) (t : ℝ) : Matrix V V ℂ :=
  ∑' k : ℕ, ((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • (graphAdjMatrix X) ^ k

def AdmitsPerfectStateTransfer {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) : Prop :=
  ∃ u v : V, u ≠ v ∧ ∃ τ : ℝ, 0 ≤ τ ∧ ∃ lam : ℂ,
    Matrix.mulVec (quantumWalk X τ) ((Pi.single u (1 : ℂ)) : V → ℂ) =
      lam • ((Pi.single v (1 : ℂ)) : V → ℂ)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (X : SimpleGraph V) (n c : ℕ),
    IsDistanceRegularCoverKn X n c → coverDelta n c = 0 →
    ¬ AdmitsPerfectStateTransfer X

end Audit.A3528s6
