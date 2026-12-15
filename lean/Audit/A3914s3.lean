import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s3

structure Subspace where
  dim : ℕ

structure LinearSubspaceCode where
  code : Set Subspace
  zero : Subspace
  add : Subspace → Subspace → Subspace
  interDim : Subspace → Subspace → ℕ
  zero_mem : zero ∈ code
  add_mem : ∀ X Y : Subspace, X ∈ code → Y ∈ code → add X Y ∈ code
  add_self : ∀ X : Subspace, X ∈ code → add X X = zero
  add_comm : ∀ X Y : Subspace, X ∈ code → Y ∈ code → add X Y = add Y X
  add_zero : ∀ X : Subspace, X ∈ code → add X zero = X
  add_assoc : ∀ X Y Z : Subspace,
    X ∈ code → Y ∈ code → Z ∈ code →
      add (add X Y) Z = add X (add Y Z)

def dist (C : LinearSubspaceCode) (X Y : Subspace) : ℕ :=
  X.dim + Y.dim - 2 * C.interDim X Y

def claim_1 : Prop :=
  ∀ C : LinearSubspaceCode, ∀ X Y : Subspace,
    X ∈ C.code → Y ∈ C.code →
      (C.add X Y).dim = dist C X Y

end Audit.A3914s3
