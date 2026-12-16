import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3381s2

open Classical

structure finiteMatroid (E : Type _) where
  independent : Finset E → Prop
  emptyIndependent : independent ∅
  subsetIndependent :
    ∀ I J : Finset E, I ⊆ J → independent J → independent I
  augmentation :
    ∀ I J : Finset E,
      independent I → independent J → I.card < J.card →
        ∃ x ∈ J, x ∉ I ∧ independent (insert x I)

def matroidComplex {E : Type _} (M : finiteMatroid E) : Set (Finset E) :=
  {I : Finset E | M.independent I}

def isCircuit {E : Type _} (M : finiteMatroid E) (C : Finset E) : Prop :=
  ¬ M.independent C ∧ ∀ x ∈ C, M.independent (C.erase x)

def isBrokenCircuit {E : Type _} [LinearOrder E]
    (M : finiteMatroid E) (B : Finset E) : Prop :=
  ∃ C : Finset E, isCircuit M C ∧ ∃ c ∈ C, IsLeast (↑C : Set E) c ∧ B = C.erase c

def brokenCircuitComplex {E : Type _} [LinearOrder E]
    (M : finiteMatroid E) : Set (Finset E) :=
  {I : Finset E | ∀ B : Finset E, isBrokenCircuit M B → ¬ B ⊆ I}

noncomputable def complexDimension {V : Type _} (Δ : Set (Finset V)) : ℕ :=
  sSup ((fun I : Finset V => I.card - 1) '' Δ)

noncomputable def fVector {V : Type _} [Fintype V]
    (Δ : Set (Finset V)) (i : ℕ) : ℕ :=
  Nat.card {I : Finset V // I ∈ Δ ∧ I.card = i}

def strictlyLogConcaveNat (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i < n → (a (i - 1) : ℤ) * (a (i + 1) : ℤ) < (a i : ℤ) ^ 2

def noInternalZerosNat (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ k ≤ n ∧ a i ≠ 0 ∧ a j = 0 ∧ a k ≠ 0

def representableOverCharZero {E : Type _} (M : finiteMatroid E) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (d : ℕ) (v : E → (Fin d → K)),
    ∀ I : Finset E,
      M.independent I ↔
        LinearIndependent K (fun x : {x // x ∈ I} => v x.val)

def claim_1 : Prop :=
  ∀ (E : Type) (_ : Fintype E) (order : LinearOrder E) (M : finiteMatroid E),
    representableOverCharZero M →
      letI := order
      let ΔIN := matroidComplex M
      let ΔBC := brokenCircuitComplex M
      let rIN := complexDimension ΔIN
      let rBC := complexDimension ΔBC
      strictlyLogConcaveNat (fVector ΔIN) (rIN + 1) ∧
      noInternalZerosNat (fVector ΔIN) (rIN + 1) ∧
      strictlyLogConcaveNat (fVector ΔBC) (rBC + 1) ∧
      noInternalZerosNat (fVector ΔBC) (rBC + 1)

end Audit.A3381s2
