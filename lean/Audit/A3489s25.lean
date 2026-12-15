import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s25

noncomputable def spinSeq (N : ℕ) : Type := Fin N → ℤ

def isBinarySeq {N : ℕ} (s : spinSeq N) : Prop := ∀ i, s i = 1 ∨ s i = -1

def reverseOp {N : ℕ} (s : spinSeq N) : spinSeq N :=
  fun i => s ⟨N - 1 - i.val, by have h := i.isLt; omega⟩

def complementOp {N : ℕ} (s : spinSeq N) : spinSeq N := fun i => - s i

def alternateOp {N : ℕ} (s : spinSeq N) : spinSeq N :=
  fun i => if i.val % 2 = 0 then s i else - s i

def groupOOp {N : ℕ} (g : Fin 8) : spinSeq N → spinSeq N :=
  match g with
  | ⟨0, _⟩ => fun s => s
  | ⟨1, _⟩ => reverseOp
  | ⟨2, _⟩ => complementOp
  | ⟨3, _⟩ => alternateOp
  | ⟨4, _⟩ => fun s => reverseOp (complementOp s)
  | ⟨5, _⟩ => fun s => reverseOp (alternateOp s)
  | ⟨6, _⟩ => fun s => complementOp (alternateOp s)
  | ⟨7, _⟩ => fun s => reverseOp (complementOp (alternateOp s))

def restrictBoundary (N m : ℕ) (h : 2 * m ≤ N) (s : spinSeq N) : Fin (2 * m) → ℤ :=
  fun i => if hlt : i.val < m then s ⟨i.val, by have hi := i.isLt; omega⟩
           else s ⟨N - 2 * m + i.val, by have hi := i.isLt; omega⟩

noncomputable def boundaryClassCount (N m : ℕ) (h : 2 * m ≤ N) : ℕ :=
  Nat.card {b : Fin (2 * m) → ℤ | ∃ s : spinSeq N, isBinarySeq s ∧ restrictBoundary N m h s = b ∧
    ∀ t : spinSeq N, isBinarySeq t → restrictBoundary N m h t = b →
      ∃ g : Fin 8, groupOOp g s = t}

def claim_1 : Prop :=
  ∀ (N m : ℕ), N % 2 = 1 → ∀ h : 2 * m ≤ N,
    boundaryClassCount N m h = 2 ^ (2 * m - 3) + 2 ^ (m - 1)

end Audit.A3489s25
