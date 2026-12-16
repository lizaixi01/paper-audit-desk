import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3508s14

def dotVec {F : Type} [Field F] {n : ℕ} (x y : Fin n → F) : F :=
  ∑ i, x i * y i

def eVec {F : Type} [Field F] {n : ℕ} (k : ℕ) (i : Fin n) : F :=
  if i.val = k then 1 else 0

def uVec {F : Type} [Field F] {n : ℕ} (i : Fin n) : F :=
  if i.val < 4 then 1 else 0

def vVec {F : Type} [Field F] {n : ℕ} (α β : F) (i : Fin n) : F :=
  if i.val = 0 then α - 1 else if i.val = 1 then β else 0

def wVec {F : Type} [Field F] {n : ℕ} (α β : F) (i : Fin n) : F :=
  if i.val = 0 then -β else if i.val = 1 then α - 1 else 0

def permMat {F : Type} [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) F :=
  fun i j => if i = σ j then 1 else 0

def matTu {F : Type} [Field F] {n : ℕ} (θ : F) : Matrix (Fin n) (Fin n) F :=
  fun i j => θ * uVec i * uVec j

def matTab {F : Type} [Field F] {n : ℕ} (α β : F) : Matrix (Fin n) (Fin n) F :=
  fun i j => (if i = j then 1 else 0) + eVec 0 i * vVec α β j + eVec 1 i * wVec α β j

def orthSet (F : Type) [Field F] (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) :=
  {A | (∃ B : Matrix (Fin n) (Fin n) F, A * B = 1 ∧ B * A = 1) ∧ A * Matrix.transpose A = 1}

def genSet (F : Type) [Field F] (n : ℕ) (θ α β : F) : Set (Matrix (Fin n) (Fin n) F) :=
  ↑(Submonoid.closure ({A | ∃ σ : Equiv.Perm (Fin n), A = permMat σ} ∪ {matTu θ, matTab α β}))

def thetaOf {F : Type} [Field F] (p : ℕ) : F :=
  if p = 2 then 1 else (((p - 1) / 2 : ℕ) : F)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (p m n q : ℕ) [CharP F p],
    Nat.Prime p → 0 < m → Fintype.card F = q → q = p ^ m → 5 ≤ n →
    ∀ α β : F, α ≠ 0 → β ≠ 0 → α ^ 2 + β ^ 2 = 1 →
    orthSet F n = genSet F n (thetaOf p) α β

end Audit.A3508s14
