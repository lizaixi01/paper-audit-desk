import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s27

def rlDecode (runs : List ℕ) : List ℤ :=
  (runs.foldl
    (fun (acc : List ℤ × ℤ) (r : ℕ) => (acc.1 ++ List.replicate r acc.2, -acc.2))
    ([], (1 : ℤ))).1

def seqOfRuns (runs : List ℕ) : Fin 14 → ℤ :=
  fun i => (rlDecode runs).getD i.val 0

def corrK (s : Fin 14 → ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin 14, if h : i.val + k < 14 then s i * s ⟨i.val + k, h⟩ else 0

def energySeq (s : Fin 14 → ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 13, (corrK s k) ^ 2

def revSeq (s : Fin 14 → ℤ) : Fin 14 → ℤ := fun i => s (Fin.rev i)

def compSeq (s : Fin 14 → ℤ) : Fin 14 → ℤ := fun i => - s i

def altSeq (s : Fin 14 → ℤ) : Fin 14 → ℤ := fun i => ((-1 : ℤ) ^ i.val) * s i

def symOps : List ((Fin 14 → ℤ) → (Fin 14 → ℤ)) :=
  [id, revSeq, compSeq, altSeq,
   revSeq ∘ altSeq, altSeq ∘ revSeq, revSeq ∘ compSeq, altSeq ∘ compSeq]

def optimalReps14 : List (Fin 14 → ℤ) :=
  [seqOfRuns [4, 1, 1, 1, 2, 2, 2, 1],
   seqOfRuns [6, 2, 2, 1, 1, 1, 1],
   seqOfRuns [5, 2, 2, 2, 1, 1, 1],
   seqOfRuns [3, 3, 1, 1, 1, 2, 1, 2],
   seqOfRuns [4, 1, 1, 1, 1, 2, 2, 2],
   seqOfRuns [4, 2, 2, 1, 1, 1, 1, 2],
   seqOfRuns [5, 2, 2, 1, 1, 1, 2],
   seqOfRuns [5, 3, 1, 1, 1, 2, 1]]

def claim_1 : Prop :=
  (∀ s : Fin 14 → ℤ, (∀ i, s i = 1 ∨ s i = -1) → 19 ≤ energySeq s) ∧
  (∀ s : Fin 14 → ℤ, (∀ i, s i = 1 ∨ s i = -1) →
    (energySeq s = 19 ↔ ∃ t ∈ optimalReps14, ∃ g ∈ symOps, s = g t))

end Audit.A3489s27
